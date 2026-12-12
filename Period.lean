import Words

namespace Cover

def bit (i : Nat) : Bool := decide (i % 3 = 2)

def per : Nat → Nat → W
  | 0, _ => []
  | n + 1, i => bit i :: per n (i + 1)

def holes (n : Nat) : List W := [per n 0, per n 1, per n 2]

theorem per_len (n i : Nat) : (per n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [per, ih]

theorem per_add (n m i : Nat) : per (n + m) i = per n i ++ per m (i + n) := by
  induction n generalizing i with
  | zero => simp [per]
  | succ n ih =>
      rw [show n + 1 + m = n + m + 1 by omega]
      simp only [per, List.cons_append, ih]
      congr 3
      omega

theorem per_drop (n i : Nat) : (per (n + 1) i).dropLast = per n i := by
  rw [per_add]
  simp [per]

private theorem per_of_mod_eq (n i j : Nat) (h : i % 3 = j % 3) :
    per n i = per n j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
      simp only [per]
      rw [show bit i = bit j by simp only [bit, h]]
      rw [ih (i + 1) (j + 1) (by omega)]

theorem holes_nodup (n : Nat) (h : 3 ≤ n) : (holes n).Nodup := by
  have take_period (i : Nat) : (per n i).take 3 = per 3 i := by
    have he : per n i = per 3 i ++ per (n - 3) (i + 3) := by
      rw [← per_add]
      congr 1
      omega
    rw [he]
    rw [List.take_append_of_le_length (by simp [per_len])]
    simpa only [per_len] using (List.take_length (l := per 3 i))
  have ne01 : per n 0 ≠ per n 1 := by
    intro he
    have ht : per 3 0 = per 3 1 := by simpa only [take_period] using congrArg (List.take 3) he
    exact (by decide : _ ≠ _) ht
  have ne02 : per n 0 ≠ per n 2 := by
    intro he
    have ht : per 3 0 = per 3 2 := by simpa only [take_period] using congrArg (List.take 3) he
    exact (by decide : _ ≠ _) ht
  have ne12 : per n 1 ≠ per n 2 := by
    intro he
    have ht : per 3 1 = per 3 2 := by simpa only [take_period] using congrArg (List.take 3) he
    exact (by decide : _ ≠ _) ht
  simp [holes, List.nodup_cons, ne01, ne02, ne12]

theorem holes_bal (n : Nat) (v : W) :
    ((holes (n + 1)).map List.dropLast).count v =
      ((holes (n + 1)).map List.tail).count v := by
  have hp : per n 3 = per n 0 := per_of_mod_eq n 3 0 (by decide)
  simp only [holes, List.map_cons, List.map_nil, per_drop]
  change [per n 0, per n 1, per n 2].count v = [per n 1, per n 2, per n 3].count v
  rw [hp]
  exact (((List.Perm.swap (per n 1) (per n 0) [per n 2])).trans
    ((List.Perm.swap (per n 2) (per n 0) []).cons (per n 1))).count_eq v

private theorem per_last (n i : Nat) : (per (n + 1) i).getLastD false = bit (i + n) := by
  induction n generalizing i with
  | zero => simp [per]
  | succ n ih =>
      change (bit i :: bit (i + 1) :: per n (i + 1 + 1)).getLastD false = _
      change (per (n + 1) (i + 1)).getLastD false = _
      rw [ih]
      congr 1
      omega

theorem holes_ones (n : Nat) :
    ((holes (n + 1)).map (fun w => w.getLastD false)).count true = 1 := by
  simp only [holes, List.map_cons, List.map_nil, per_last]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  all_goals
    have h0 : (0 + n) % 3 = n % 3 := by omega
    have h1 : (1 + n) % 3 = (1 + n % 3) % 3 := by omega
    have h2 : (2 + n) % 3 = (2 + n % 3) % 3 := by omega
    simp only [bit, h0, h1, h2, h]
    decide

theorem bridge_ones (i : Nat) : 1 ≤ (per 4 i).count true := by
  have h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h with h | h | h
  · rw [per_of_mod_eq 4 i 0 h]
    decide
  · rw [per_of_mod_eq 4 i 1 h]
    decide
  · rw [per_of_mod_eq 4 i 2 h]
    decide

private theorem phase_offset (i p : Nat) (h : p < 3) :
    ∃ k, k ≤ 2 ∧ (i + k) % 3 = p := by
  have hk : (p + 3 - i % 3) % 3 ≤ 2 := by omega
  exact ⟨(p + 3 - i % 3) % 3, hk, by omega⟩

theorem holes_cover (n i : Nat) (w : W) (hw : w ∈ holes n) :
    List.IsInfix w (per (n + 2) i) := by
  have cover (p : Nat) (hp : p < 3) : List.IsInfix (per n p) (per (n + 2) i) := by
    obtain ⟨k, hk, he⟩ := phase_offset i p hp
    refine ⟨per k i, per (2 - k) (i + k + n), ?_⟩
    have hs : per n p = per n (i + k) := per_of_mod_eq n p (i + k) (by omega)
    rw [show n + 2 = k + n + (2 - k) by omega, per_add (k + n), per_add k n, hs]
    rw [Nat.add_assoc]
  simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact cover 0 (by decide)
  · exact cover 1 (by decide)
  · exact cover 2 (by decide)

theorem holes_len {n : Nat} {w : W} (h : w ∈ holes n) : w.length = n := by
  simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> apply per_len

end Cover
