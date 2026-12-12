import Mathlib.Tactic.Lemma

/-!
MathOverflow 455218, https://mathoverflow.net/questions/455218
Proposed replacement for the finite example. Credit: @evch40 (AI-assisted).

We use the prefix-output alternative. To prevent an arbitrary noncomputable
witness, fix a concrete algorithm below and ask for an infinite stream that
it generates at every length. This is a sufficient constructive strengthening.
Each stage enumerates words, removes the three phases of 001, adds one
loop at even widths, and uses a bounded traversal. The largest edge list
for m requested bits has O(m+1) entries of O(log(m+2)) bits. Per extension
there are at most quadratic many list comparisons, and linearly many
extensions. Polynomial cost is a source-level argument, not a Lean cost model.

A concatenation uses cyclic blocks of positive order starting at position
zero, as in the question. Orders may vary arbitrarily. No wraparound
is permitted in the coverage condition.
-/

namespace OMA.S_mo_455218

abbrev W := List Bool

def words : Nat → List W
  | 0 => [[]]
  | n + 1 => let ws := words n; ws.map (List.cons false) ++ ws.map (List.cons true)

def bit (i : Nat) : Bool := decide (i % 3 = 2)

def per : Nat → Nat → W
  | 0, _ => []
  | n + 1, i => bit i :: per n (i + 1)

def holes (n : Nat) : List W := [per n 0, per n 1, per n 2]

abbrev BitWord := List Bool

abbrev Edges := List BitWord

namespace Walk
def parts (u : BitWord) : Edges → Edges × Edges
  | [] => ([],[])
  | e::l => if e.dropLast = u then ([],e::l) else let z := parts u l; (e::z.1,z.2)

def turn (u : BitWord) (p : Edges) := (parts u p).2 ++ (parts u p).1
end Walk

def pick (l : Edges) (f : BitWord → Bool) := (l.find? f).getD []

def finish : Nat → Edges → Edges → BitWord → Edges
  | 0,p,_,_ => p
  | k+1,p,r,t =>
    if t ∈ r.map List.dropLast then
      let e := pick r (fun a => a.dropLast == t)
      finish k (p ++ [e]) (r.erase e) e.tail
    else
      let e := pick r (fun a => decide (a.dropLast ∈ p.map List.dropLast))
      finish k (Walk.turn e.dropLast p ++ [e]) (r.erase e) e.tail

def minusEdges : Edges → Edges → Edges
  | [],g => g
  | a::d,g => minusEdges d (g.erase a)

def emit (p : Edges) : W := p.map (fun e => e.getLastD false)

def route (k i : Nat) (extra : Bool) : W :=
  let r := minusEdges (holes (k+1)) (words (k+1))
  let g := r ++ (if extra then [List.replicate (k+1) true] else [])
  let e := pick g (fun b => b.dropLast == per k i)
  let rest := g.erase e
  emit (Walk.turn (per k i) (finish rest.length [e] rest e.tail))

def seed : W := [true,true,true,false,false,false,true,true,true,true,true,false,true,false]

def phase : Nat → Nat
  | 0 => 1
  | k+1 => if k ≥ 3 ∧ k%2 = 1 then phase k + 3 else phase k

def advance (k : Nat) (y : W) : W :=
  y ++ route k (phase k) (decide (k%2 = 1)) ++
    per (if k%2 = 1 then 4 else 1) (phase k + k)

def initial (B : Nat → Bool) (m : Nat) : W := List.ofFn (fun j : Fin m => B j.val)

def cyclic (k : Nat) (x : W) : Edges :=
  (List.range x.length).map (fun i =>
    (List.range k).map (fun j => x[(i+x.length-k+j)%x.length]?.getD false) ++ [x[i]?.getD false])

def DeBruijn (k : Nat) (x : W) : Prop :=
  x.length = 2^(k+1) ∧ (cyclic k x).Perm (words (k+1))

def level (m : Nat) : Nat := (m+1).log2 - 3

def build : Nat → W
  | 0 => seed
  | j+1 => advance (3+j) (build j)

def output (m : Nat) : W := (build (level m)).take m

def concatenated (B : Nat → Bool) : Prop :=
  ∃ cut order : Nat → Nat, cut 0 = 0 ∧
    ∀ j, cut (j+1) = cut j + 2^(order j + 1) ∧
      DeBruijn (order j) (initial (fun r => B (cut j + r)) (2^(order j + 1)))

theorem main :
    ∃ B : Nat → Bool,
      (∀ m : Nat, output m = initial B m) ∧
      (∀ n : Nat, 0 < n → ∀ w : List Bool, w.length = n →
        List.IsInfix w (initial B (2^(n+1)))) ∧
      ¬ concatenated B := by sorry

end OMA.S_mo_455218
