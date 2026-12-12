import Euler
import Words
namespace Cover
def minusEdges : Edges → Edges → Edges
  | [],g => g
  | a::d,g => minusEdges d (g.erase a)

theorem removeSet {d g : Edges} (hd : d.Nodup) (sub : ∀ e ∈ d, e ∈ g) :
    g.Perm (d ++ minusEdges d g) := by
  induction d generalizing g with
  | nil => exact .refl _
  | cons a d ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hd
    have h := List.perm_cons_erase (sub a (by simp))
    have hr := ih hn (g := g.erase a) (by
      intro e he
      have := h.mem_iff.mp (sub e (by simp [he]))
      exact (List.mem_cons.mp this).resolve_left (by intro h; subst e; contradiction))
    exact h.trans (hr.cons a)

def Safe (e : W) : Prop := ∀ x : W, e ≠ x ++ [false,false,true,false] ∧
    e ≠ x ++ [false,true,false,false] ∧ e ≠ x ++ [true,false,false,true]

theorem clear (x : W) : Safe (x ++ [true,true]) := by
  intro y
  have aux (a b : W) (i j : Bool) (h : a ++ [i] = b ++ [j]) : i = j := by
    have := congrArg List.reverse h
    simpa using (List.cons.inj (by simpa using this : i :: a.reverse = j :: b.reverse)).1
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := aux (x++[true]) (y++[false,false,true]) true false (by simpa using h)
    contradiction
  · have := aux (x++[true]) (y++[false,true,false]) true false (by simpa using h)
    contradiction
  · have hh := List.append_cancel_right (as := x++[true]) (cs := y++[true,false,false]) (bs := [true]) (by simpa using h)
    have := aux x (y++[true,false]) true false (by simpa using hh)
    contradiction

theorem safe4 (x : W) {a b c d : Bool}
    (h : [a,b,c,d] ∉ [[false,false,true,false],[false,true,false,false],[true,false,false,true]]) :
    Safe (x ++ [a,b,c,d]) := by
  intro y
  have aux (z : W) (hz : z.length = 4) (he : x ++ [a,b,c,d] = y ++ z) : [a,b,c,d] = z := by
    have hl := congrArg List.length he
    simp [hz] at hl
    exact List.append_inj_right he hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  exact ⟨fun e => h (.inl (aux _ rfl e)), fun e => h (.inr (.inl (aux _ rfl e))),
    fun e => h (.inr (.inr (aux _ rfl e)))⟩

theorem spread {k : Nat} (hk : 3 ≤ k) (P : W → Prop)
    (step : ∀ v : W, v.length = k → ∀ b : Bool, Safe (v ++ [b]) → (P v ↔ P (v ++ [b]).tail))
    (v : W) (hv : v.length = k) : P v ↔ P (List.replicate k true) := by
  have drain (l : W) (j : Nat) (hj : 0 < j) (hl : l.length + j = k) :
      P (l ++ List.replicate j true) ↔ P (List.replicate k true) := by
    induction l generalizing j with
    | nil => simp at hl; subst j; simp
    | cons b l ih =>
      cases j with
      | zero => omega
      | succ j =>
        have sh := step (b::l ++ List.replicate (j+1) true) (by simp; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl) true (by
          rw [List.replicate_succ',← List.append_assoc]
          simpa using clear (b :: l ++ List.replicate j true))
        rw [List.append_assoc,← List.replicate_succ'] at sh
        simp only [List.cons_append,List.tail_cons] at sh
        exact sh.trans (ih _ (by omega) (by simp at hl; omega))
  have end1 (u : W) (hu : u.length = k) (hs : Safe (u ++ [true])) :
      P u ↔ P (List.replicate k true) := by
    have s := step u hu true hs
    rw [List.tail_append_of_ne_nil (by intro he; simp [he] at hu; omega)] at s
    exact s.trans (drain u.tail 1 (by decide) (by simp; omega))
  by_cases h : Safe (v ++ [true])
  · exact end1 v hv h
  have shape : ∃ x : W, v = x ++ [true,false,false] := by
    apply Classical.byContradiction
    intro hn
    apply h
    intro y
    refine ⟨fun he => ?_,fun he => ?_, fun he => hn ⟨y, List.append_cancel_right (bs := [true]) (by simpa using he)⟩⟩
    all_goals have := congrArg List.reverse he; simp at this
  obtain ⟨x,rfl⟩ := shape
  have s := step _ hv false (by simpa using safe4 x (a:=true) (b:=false) (c:=false) (d:=false) (by decide))
  apply s.trans
  apply end1
  · simp at hv ⊢; omega
  · cases x with
    | nil => exact safe4 [] (a:=false) (b:=false) (c:=false) (d:=true) (by decide)
    | cons b x => simpa using safe4 (x++[true]) (a:=false) (b:=false) (c:=false) (d:=true) (by decide)
end Cover
