import Std

namespace Cover

abbrev W := List Bool

def words : Nat → List W
  | 0 => [[]]
  | n + 1 => let ws := words n; ws.map (List.cons false) ++ ws.map (List.cons true)

theorem words_len (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

theorem words_mem {n : Nat} {w : W} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
      cases w with
      | nil => simp [words, List.mem_map]
      | cons b w => cases b <;> simp [words, List.mem_map, ih]

private theorem perm_exchange {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d |>.append_left a

private theorem words_append_perm (n : Nat) :
    (words (n+1)).Perm
      ((words n).map (· ++ [false]) ++ (words n).map (· ++ [true])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [words.eq_2]
      refine ((ih.map (List.cons false)).append (ih.map (List.cons true))).trans ?_
      rw [words.eq_2]
      simp only [List.map_append, List.map_map]
      apply perm_exchange

theorem words_bal (n : Nat) (v : W) :
    ((words (n+1)).map List.dropLast).count v =
      ((words (n+1)).map List.tail).count v := by
  rw [((words_append_perm n).map List.dropLast).count_eq v, words]
  simp [List.map_append, List.map_map, Function.comp_def]

private theorem count_map_false (ws : List W) :
    (ws.map (fun _ => false)).count true = 0 := by
  induction ws <;> simp_all

private theorem count_map_true (ws : List W) :
    (ws.map (fun _ => true)).count true = ws.length := by
  induction ws <;> simp_all

theorem words_ones (n : Nat) :
    ((words (n+1)).map (fun w => w.getLastD false)).count true = 2^n := by
  rw [((words_append_perm n).map (fun w => w.getLastD false)).count_eq true]
  simp [List.map_append, List.map_map, Function.comp_def, List.count_append,
    count_map_false, count_map_true, words_len]

end Cover
