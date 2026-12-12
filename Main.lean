import Chain
namespace Cover

def initial (B : Nat → Bool) (m : Nat) : W := List.ofFn (fun j : Fin m => B j.val)

def cyclic (k : Nat) (x : W) : Edges :=
  (List.range x.length).map (fun i =>
    (List.range k).map (fun j => x[(i+x.length-k+j)%x.length]?.getD false) ++ [x[i]?.getD false])

def DeBruijn (k : Nat) (x : W) : Prop :=
  x.length = 2^(k+1) ∧ (cyclic k x).Perm (words (k+1))

theorem balance (k : Nat) (x : W) (h : DeBruijn k x) : x.count true = 2^k := by
  have he : emit (cyclic k x) = x := by
    apply List.ext_getElem
    · simp [emit,cyclic]
    intro i _ hi
    simp [emit,cyclic,List.getElem?_eq_getElem hi]
  rw [← he]
  exact ((h.2.map (fun w => w.getLastD false)).count_eq true).trans (words_ones k)

def stages : (j : Nat) → { y : W // Good (3+j) y }
  | 0 => ⟨seed,base⟩
  | j+1 => ⟨advance (3+j) (stages j).val, grow (Nat.le_add_right 3 j) (stages j).property⟩

theorem nested {a b : Nat} (ab : a ≤ b) : List.IsPrefix (stages a).val (stages b).val := by
  induction ab with
  | refl => exact ⟨[],by simp⟩
  | @step b _ ih =>
    apply ih.trans
    rw [stages]
    simp only [advance,List.append_assoc]
    exact List.prefix_append _ _

def level (m : Nat) : Nat := (m+1).log2 - 3

theorem enough (m : Nat) : m ≤ (stages (level m)).val.length := by
  have len := (stages (level m)).property.size
  have le : (m+1).log2 + 1 ≤ 3 + level m + 1 := by unfold level; omega
  have := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=m+1)) (Nat.pow_le_pow_right (by decide) le)
  split at len <;> omega

def stream (i : Nat) : Bool := (stages (level (i+1))).val[i]?.getD false

def generate (m : Nat) : W := (stages (level m)).val.take m

theorem agree (j m : Nat) (hm : (stages j).val.length ≤ m) :
    List.IsPrefix (stages j).val (initial stream m) := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · simp [initial,Nat.min_eq_left hm]
  intro i hi _
  simp only [initial,List.getElem_take,List.getElem_ofFn]
  let t := level (i+1)
  change _ = (stages t).val[i]?.getD false
  by_cases h : j ≤ t
  · have p := nested h
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi p.length_le)]
    exact p.getElem hi
  · have p := nested (show t ≤ j by omega)
    have hh : i < (stages t).val.length := enough (i+1)
    rw [List.getElem?_eq_getElem hh]
    exact (p.getElem hh).symm

theorem generated (m : Nat) : generate m = initial stream m := by
  let j := level m
  have h := agree j (stages j).val.length (Nat.le_refl _)
  have eq := h.eq_of_length (by simp [initial])
  change (stages j).val.take m = _
  rw [eq]
  apply List.ext_getElem
  · simp [initial,Nat.min_eq_left (show m ≤ (stages j).val.length from enough m)]
  intro i _ _
  simp only [initial,List.getElem_take,List.getElem_ofFn]

theorem seed8 : initial stream 8 = seed.take 8 := by
  have h := agree 0 14 (by rw [stages]; decide)
  have he : seed = initial stream 14 := h.eq_of_length (by simp [stages,seed,initial])
  rw [he]
  apply List.ext_getElem
  · simp [initial]
  intro i _ _
  simp only [initial,List.getElem_take,List.getElem_ofFn]

theorem small (n : Nat) (h : n < 3) (_hn : 0 < n) :
    initial stream (2^(n+1)) = seed.take (2^(n+1)) := by
  have le : 2^(n+1) ≤ 8 := Nat.pow_le_pow_right (n:=2) (by decide) (j:=3) (by omega)
  have he : initial stream (2^(n+1)) = (initial stream 8).take (2^(n+1)) := by
    apply List.ext_getElem
    · simp [initial,Nat.min_eq_left le]
    intro i _ _
    simp only [initial,List.getElem_take,List.getElem_ofFn]
  rw [he,seed8,List.take_take,Nat.min_eq_left le]

theorem coverage (n : Nat) (hn : 0 < n) : Covers n (initial stream (2^(n+1))) := by
  by_cases h : n < 3
  · rw [small n h hn]
    intro w hw
    have hm := words_mem.mpr hw
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · simp [words] at hm; rcases hm with h|h <;> subst w <;> decide
    · simp [words] at hm; rcases hm with h|h|h|h <;> subst w <;> decide
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  have g := (stages j).property
  intro w hw
  exact (g.here w hw).trans (agree j _ (by have := g.size; omega)).isInfix

theorem bias (k : Nat) : 2^k < (initial stream (2^(k+1))).count true := by
  by_cases h : k < 3
  · have hc : initial stream 2 = seed.take 2 := by
      have he : initial stream 2 = (initial stream 8).take 2 := by
        apply List.ext_getElem
        · simp [initial]
        intro i _ _
        simp only [initial,List.getElem_take,List.getElem_ofFn]
      rw [he,seed8]; rfl
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
    · exact show 1 < (initial stream 2).count true by rw [hc]; decide
    · rw [small 1 (by decide) (by decide)]; decide
    · rw [seed8]; decide
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  have g := (stages j).property
  have ht := g.ones
  have hl := (agree j (2^(3+j+1)) (by have := g.size; omega)).count_le true
  split at ht <;> omega

theorem result : ∃ B : Nat → Bool,
    (∀ n : Nat, 0 < n → ∀ w : List Bool, w.length = n →
      List.IsInfix w (initial B (2^(n+1)))) ∧
    (∀ k : Nat, ¬ DeBruijn k (initial B (2^(k+1)))) := by
  exact ⟨stream,coverage,fun k h => Nat.ne_of_gt (bias k) (balance k _ h)⟩
/-- Executable finite prefixes of one stream, with all-width guarantees. -/
theorem certified :
    (∀ m : Nat, generate m = initial stream m) ∧
    (∀ n : Nat, 0 < n → ∀ w : List Bool, w.length = n →
      List.IsInfix w (generate (2^(n+1)))) ∧
    (∀ k : Nat, ¬ DeBruijn k (generate (2^(k+1)))) := by
  refine ⟨generated, ?_, ?_⟩
  · intro n hn w hw
    rw [generated]
    exact coverage n hn w hw
  · intro k
    rw [generated]
    exact fun h => Nat.ne_of_gt (bias k) (balance k _ h)
end Cover
#print axioms Cover.certified
#print axioms Cover.result
