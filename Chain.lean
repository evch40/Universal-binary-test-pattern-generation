import Tour
namespace Cover

def seed : W := [true,true,true,false,false,false,true,true,true,true,true,false,true,false]
def Covers (k : Nat) (y : W) : Prop := ∀ w : W, w.length = k → List.IsInfix w y

def phase : Nat → Nat
  | 0 => 1
  | k+1 => if k ≥ 3 ∧ k%2 = 1 then phase k + 3 else phase k

def advance (k : Nat) (y : W) : W :=
  y ++ route k (phase k) (decide (k%2 = 1)) ++
    per (if k%2 = 1 then 4 else 1) (phase k + k)

structure Good (k : Nat) (y : W) : Prop where
  size : y.length + (if k % 2 = 1 then 2 else 0) = 2^(k+1)
  ones : 2^k + (if k % 2 = 1 then 1 else 2) ≤ y.count true
  last : List.IsSuffix (per k (phase k)) y
  here : Covers k y
  ahead : k % 2 = 0 → ∀ w ∈ holes (k+1), List.IsInfix w y

theorem base : Good 3 seed := by
  refine ⟨by decide,by decide,⟨seed.take 11,by decide⟩,?_,by decide⟩
  intro w hw
  have hm := words_mem.mpr hw
  simp [words] at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst w <;> decide

theorem grow {k : Nat} (hk : 3 ≤ k) {y : W} (g : Good k y) :
    Good (k+1) (advance k y) := by
  let i := phase k
  obtain ⟨l,hl⟩ := g.last
  let x := route k i (decide (k%2 = 1))
  obtain ⟨lx,ox,⟨a,ha⟩,cx⟩ := tour k i hk (decide (k%2 = 1))
  change x.length + 3 = _ at lx
  change x.count true + 1 = _ at ox
  have ret : y ++ x = (l ++ a) ++ per k i := by
    rw [← hl,List.append_assoc,← ha,List.append_assoc]
  have non (d : W) (w : W) (hw : w.length = k+1) (hn : w ∉ holes (k+1)) :
      List.IsInfix w (y ++ x ++ d) := by
    rw [← hl,List.append_assoc l (per k i) x]
    exact List.infix_append_of_infix_left (List.infix_append_of_infix_right (cx w hw hn))
  have size := g.size
  have ones := g.ones
  by_cases p : k%2 = 1
  · have q : (k+1)%2 ≠ 1 := by omega
    let d := per 4 (i+k)
    have hb : List.IsSuffix (per (k+4) i) (y ++ x ++ d) :=
      ⟨l++a,by simp only [ret,per_add k 4,List.append_assoc,d]⟩
    have he : advance k y = y ++ x ++ d := by simp only [advance,p,↓reduceIte,x,d,i]
    rw [he]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [p,q,d,per_len,Nat.pow_succ] at size lx ⊢; omega
    · have ho := bridge_ones (i+k)
      simp [p,q,d,Nat.pow_succ,List.count_append] at ones ox ⊢; omega
    · rw [phase,ite_eq_left ⟨hk,p⟩]
      exact List.IsSuffix.trans (show List.IsSuffix (per (k+1) (i+3)) (per (k+4) i) from
        ⟨per 3 i,by rw [show k+4 = 3+(k+1) by omega,per_add 3]⟩) hb
    · intro w hw
      by_cases hn : w ∈ holes (k+1)
      · have pre : List.IsPrefix (per (k+1+2) i) (per (k+4) i) :=
          ⟨per 1 (i+(k+1+2)),(per_add (k+1+2) 1 i).symm⟩
        exact (holes_cover _ i w hn).trans (pre.isInfix.trans hb.isInfix)
      exact non d w hw hn
    · intro _ w hw
      exact (holes_cover _ i w hw).trans hb.isInfix
  · have q : (k+1)%2 = 1 := by omega
    let d := per 1 (i+k)
    have he : advance k y = y ++ x ++ d := by simp only [advance,p,↓reduceIte,x,d,i]
    rw [he]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [p,q,d,per_len,Nat.pow_succ] at size lx ⊢; omega
    · simp [p,q,Nat.pow_succ,List.count_append] at ones ox ⊢; omega
    · rw [phase,ite_eq_right (by simp [p])]
      exact ⟨l++a,by simp only [ret,per_add k 1,List.append_assoc,d,i]⟩
    · intro w hw
      by_cases hn : w ∈ holes (k+1)
      · exact List.infix_append_of_infix_left (List.infix_append_of_infix_left (g.ahead (by omega) w hn))
      exact non d w hw hn
    · intro h; omega
end Cover
