import Std
namespace Cover
abbrev BitWord := List Bool
abbrev Edges := List BitWord
inductive Walk : BitWord → Edges → BitWord → Prop
| nil (s) : Walk s [] s
| step {e : BitWord} {p t} : Walk e.tail p t → Walk e.dropLast (e :: p) t

namespace Walk
variable {s t u : BitWord} {p q : Edges}

theorem join (h : Walk s p t) (g : Walk t q u) : Walk s (p ++ q) u := by
  induction h with
  | nil => exact g
  | step _ ih => exact step (ih g)

theorem counts (h : Walk s p t) (v : BitWord) :
    (p.map List.dropLast).count v + (if t = v then 1 else 0) =
    (p.map List.tail).count v + (if s = v then 1 else 0) := by
  induction h with
  | nil => rfl
  | step _ ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    omega

def parts (u : BitWord) : Edges → Edges × Edges
  | [] => ([],[])
  | e::l => if e.dropLast = u then ([],e::l) else let z := parts u l; (e::z.1,z.2)

def turn (u : BitWord) (p : Edges) := (parts u p).2 ++ (parts u p).1

theorem cut (h : Walk s p t) (hv : u ∈ p.map List.dropLast) :
    ∃ l r, p = l ++ r ∧ parts u p = (l,r) ∧ Walk s l u ∧ Walk u r t := by
  induction h with
  | nil => simp at hv
  | @step e l t g ih =>
    simp only [List.map_cons, List.mem_cons] at hv
    by_cases hh : e.dropLast = u
    · subst u
      exact ⟨[], _, rfl, by simp [parts], nil _, step g⟩
    obtain ⟨a,b,rfl,he,ha,hb⟩ := ih (hv.resolve_left (Ne.symm hh))
    refine ⟨e::a,b,rfl,?_,step ha,hb⟩
    simp [parts,hh,he]

theorem rot (h : Walk s p s) (hv : u ∈ p.map List.dropLast) :
    p.Perm (turn u p) ∧ Walk u (turn u p) u := by
  obtain ⟨a,b,rfl,he,ha,hb⟩ := h.cut hv
  rw [turn,he]
  exact ⟨List.perm_append_comm,hb.join ha⟩
end Walk

def Balanced (g : Edges) := ∀ v : BitWord,
    (g.map List.dropLast).count v = (g.map List.tail).count v
def Linked (g : Edges) := ∀ P : BitWord → Prop,
    (∀ e ∈ g, P e.dropLast ↔ P e.tail) → ∀ a ∈ g, ∀ b ∈ g, P a.dropLast → P b.dropLast

def pick (l : Edges) (f : BitWord → Bool) := (l.find? f).getD []
theorem picked {l : Edges} {f : BitWord → Bool} (h : ∃ e ∈ l, f e = true) :
    pick l f ∈ l ∧ f (pick l f) = true := by
  have g := List.find?_isSome.mpr h
  unfold pick
  cases he : l.find? f with
  | none => simp [he] at g
  | some e => exact ⟨List.mem_of_find?_eq_some he,List.find?_some he⟩

def finish : Nat → Edges → Edges → BitWord → Edges
  | 0,p,_,_ => p
  | k+1,p,r,t =>
    if t ∈ r.map List.dropLast then
      let e := pick r (fun a => a.dropLast == t)
      finish k (p ++ [e]) (r.erase e) e.tail
    else
      let e := pick r (fun a => decide (a.dropLast ∈ p.map List.dropLast))
      finish k (Walk.turn e.dropLast p ++ [e]) (r.erase e) e.tail

theorem exhaust {g : Edges} (bal : Balanced g) (conn : Linked g)
    (k : Nat) (p r : Edges) (s t : BitWord) (hk : r.length = k)
    (hp : g.Perm (p ++ r)) (hw : Walk s p t) (ne : p ≠ []) :
    ∃ u, g.Perm (finish k p r t) ∧ Walk u (finish k p r t) u := by
  induction k using Nat.strongRecOn generalizing p r s t with
  | ind k ih =>
    have eqn (v : BitWord) := bal v
    have flow (v : BitWord) :
        (r.map List.dropLast).count v + (if s = v then 1 else 0) =
        (r.map List.tail).count v + (if t = v then 1 else 0) := by
      have h := eqn v
      rw [(hp.map List.dropLast).count_eq, (hp.map List.tail).count_eq] at h
      simp only [List.map_append,List.count_append] at h
      have := hw.counts v
      omega
    by_cases ht : t ∈ r.map List.dropLast
    · let e := pick r (fun a => a.dropLast == t)
      have f : e ∈ r ∧ (e.dropLast == t) = true := picked (f:=fun a => a.dropLast == t) (by
        obtain ⟨b,hb,h⟩ := List.mem_map.mp ht
        exact ⟨b,hb,by simp [h]⟩)
      have he := f.1
      have hs : e.dropLast = t := by simpa using f.2
      have hr := List.perm_cons_erase he
      have hl := hr.length_eq
      simp at hl
      cases k <;> try omega
      rw [finish,ite_eq_left ht]
      apply ih _ (Nat.lt_succ_self _) (p ++ [e]) (r.erase e) s e.tail (by omega)
      · simpa using hp.trans (hr.append_left p)
      · apply hw.join; rw [← hs]; exact .step (.nil _)
      · simp
    have st : s = t := by
      apply Classical.byContradiction
      intro hn
      have h := flow t
      simp [hn,List.count_eq_zero_of_not_mem ht] at h
    subst t
    cases k with
    | zero =>
      have := List.eq_nil_of_length_eq_zero hk
      subst r
      exact ⟨s,by simpa [finish] using hp,hw⟩
    | succ k =>
      have split : ∃ v, v ∈ p.map List.dropLast ∧ v ∈ r.map List.dropLast := by
        apply Classical.byContradiction
        intro hx
        let P := fun v => v ∈ p.map List.dropLast
        have same (v : BitWord) : P v ↔ v ∈ p.map List.tail := by
          have h := hw.counts v
          unfold P
          rw [← List.count_pos_iff, ← List.count_pos_iff]
          omega
        have rest (v : BitWord) : v ∈ r.map List.dropLast ↔ v ∈ r.map List.tail := by
          have := flow v
          rw [← List.count_pos_iff, ← List.count_pos_iff]
          omega
        have link (e : BitWord) (he : e ∈ g) : P e.dropLast ↔ P e.tail := by
          rcases List.mem_append.mp (hp.mem_iff.mp he) with h|h
          · exact iff_of_true (List.mem_map_of_mem h) ((same _).mpr (List.mem_map_of_mem h))
          · exact iff_of_false (fun a => hx ⟨_,a,List.mem_map_of_mem h⟩)
              (fun a => hx ⟨_,a,(rest _).mpr (List.mem_map_of_mem h)⟩)
        obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil p ne
        obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil r (by intro h; simp [h] at hk)
        exact hx ⟨_,conn P link a (hp.mem_iff.mpr (List.mem_append_left _ ha))
          b (hp.mem_iff.mpr (List.mem_append_right _ hb)) (List.mem_map_of_mem ha),
          List.mem_map_of_mem hb⟩
      let e := pick r (fun a => decide (a.dropLast ∈ p.map List.dropLast))
      have f : e ∈ r ∧ decide (e.dropLast ∈ p.map List.dropLast) = true :=
        picked (f:=fun a => decide (a.dropLast ∈ p.map List.dropLast)) (by
          obtain ⟨v,hv,hr⟩ := split
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
          exact ⟨b,hb,decide_eq_true hv⟩)
      have he := f.1
      obtain ⟨hq,w⟩ := hw.rot (of_decide_eq_true f.2)
      have perm := List.perm_cons_erase he
      have hl := perm.length_eq
      simp at hl
      rw [finish,ite_eq_right ht]
      apply ih k (by omega) (Walk.turn e.dropLast p ++ [e]) (r.erase e) e.dropLast e.tail (by omega)
      · simpa using hp.trans (hq.append perm)
      · exact w.join (.step (.nil _))
      · simp
end Cover
