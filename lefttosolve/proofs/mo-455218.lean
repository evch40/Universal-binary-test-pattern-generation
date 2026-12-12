import OMAStatements.S_mo_455218

-- Credit: @evch40
-- Source: https://mathoverflow.net/questions/455218
-- AI-assisted proof. See the statement for conventions and algorithm.

namespace OMA.S_mo_455218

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

end OMA.S_mo_455218

namespace OMA.S_mo_455218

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

end OMA.S_mo_455218

namespace OMA.S_mo_455218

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

theorem picked {l : Edges} {f : BitWord → Bool} (h : ∃ e ∈ l, f e = true) :
    pick l f ∈ l ∧ f (pick l f) = true := by
  have g := List.find?_isSome.mpr h
  unfold pick
  cases he : l.find? f with
  | none => simp [he] at g
  | some e => exact ⟨List.mem_of_find?_eq_some he,List.find?_some he⟩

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
      rw [finish,if_pos ht]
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
      rw [finish,if_neg ht]
      apply ih k (by omega) (Walk.turn e.dropLast p ++ [e]) (r.erase e) e.dropLast e.tail (by omega)
      · simpa using hp.trans (hq.append perm)
      · exact w.join (.step (.nil _))
      · simp
end OMA.S_mo_455218

namespace OMA.S_mo_455218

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
end OMA.S_mo_455218

namespace OMA.S_mo_455218

theorem readWalk {s t : W} {p : Edges} (h : Walk s p t) (good : ∀ e ∈ p, e ≠ []) :
    List.IsSuffix t (s ++ emit p) ∧ ∀ e ∈ p, List.IsInfix e (s ++ emit p) := by
  induction h with
  | nil => simp [emit]
  | @step e p t g ih =>
    have he := good e (by simp)
    have eq : e.dropLast ++ [e.getLastD false] = e := by
      cases e with
      | nil => contradiction
      | cons a l =>
        rw [show (a::l).getLastD false = (a::l).getLast (by simp) by
              rw [← List.getLastD_concat (l := (a::l).dropLast) (b := (a::l).getLast (by simp)) (a := false),
                  List.dropLast_concat_getLast]]
        exact List.dropLast_concat_getLast _
    obtain ⟨hs,hp⟩ := ih (fun x hx => good x (by simp [hx]))
    rw [show emit (e::p) = [e.getLastD false] ++ emit p from rfl,← List.append_assoc,eq]
    obtain ⟨l,hl⟩ := List.tail_suffix e
    have suf : List.IsSuffix (e.tail ++ emit p) (e ++ emit p) :=
      ⟨l,by rw [← List.append_assoc,hl]⟩
    refine ⟨hs.trans suf,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (List.prefix_append _ _).isInfix
    · exact (hp x hx).trans suf.isInfix

theorem safe_not {k : Nat} (hk : k ≥ 3) {w : W} (h : Safe w) : w ∉ holes (k+1) := by
  have aux (i : Nat) : w ≠ per (k+1) i := by
    rw [show k+1 = k-3+4 by omega, per_add]
    have ho := h (per (k-3) i)
    generalize i+(k-3) = j
    have h1 : per 4 j = [false,false,true,false] ∨ per 4 j = [false,true,false,false] ∨
        per 4 j = [true,false,false,true] := by
      simp [per,bit]
      omega
    rcases h1 with e|e|e <;> rw [e] <;> first | exact ho.1 | exact ho.2.1 | exact ho.2.2
  simp [holes,aux]

theorem tour (k i : Nat) (hk : k ≥ 3) (extra : Bool) :
    let x := route k i extra
    x.length + 3 = 2^(k+1) + extra.toNat ∧
      x.count true + 1 = 2^k + extra.toNat ∧
      List.IsSuffix (per k i) (per k i ++ x) ∧
      ∀ w : W, w.length = k+1 → w ∉ holes (k+1) → List.IsInfix w (per k i ++ x) := by
  let r := minusEdges (holes (k+1)) (words (k+1))
  have hr := removeSet (holes_nodup (k+1) (by omega)) (g:=words (k+1))
    (fun e he => words_mem.mpr (holes_len he))
  change (words (k+1)).Perm (holes (k+1) ++ r) at hr
  let loop := List.replicate (k+1) true
  let add : Edges := if extra then [loop] else []
  let g := r ++ add
  have ha : add.length = extra.toNat ∧ (emit add).count true = extra.toNat ∧
      Balanced add ∧ ∀ e ∈ add, e.length = k+1 := by
    have hl : loop.dropLast = List.replicate k true := by
      unfold loop; rw [List.replicate_succ',List.dropLast_concat]
    have ht : loop.tail = List.replicate k true := by simp [loop,List.replicate_succ]
    have hb : loop.getLastD false = true := by unfold loop; rw [List.replicate_succ',List.getLastD_concat]
    have le : loop.length = k+1 := by simp [loop]
    simp at hb
    cases extra <;> simp [add,emit,Balanced,hl,ht,hb,le]
  have len (e : W) (he : e ∈ g) : e.length = k+1 := by
    rcases List.mem_append.mp he with h|h
    · exact words_mem.mp (hr.mem_iff.mpr (List.mem_append_right _ h))
    · exact ha.2.2.2 e h
  have keep (w : W) (hw : w.length = k+1) (hn : w ∉ holes (k+1)) : w ∈ g :=
    List.mem_append_left _ ((List.mem_append.mp (hr.mem_iff.mp (words_mem.mpr hw))).resolve_left hn)
  have bal : Balanced g := by
    intro v
    have b := words_bal k v
    rw [(hr.map List.dropLast).count_eq,(hr.map List.tail).count_eq] at b
    simp only [g,List.map_append,List.count_append] at b ⊢
    have := holes_bal k v
    have := ha.2.2.1 v
    omega
  have conn : Linked g := by
    intro P link a ma b mb
    have aux (v : W) (hv : v.length = k) (d : Bool) (hs : Safe (v ++ [d])) :=
      link _ (keep _ (by simp [hv]) (safe_not hk hs))
    simp only [List.dropLast_concat] at aux
    exact ((spread hk P aux _ (by simp [len _ ma])).trans
      (spread hk P aux _ (by simp [len _ mb])).symm).mp
  have gl : g.length + 3 = 2^(k+1) + extra.toNat := by
    have h := hr.length_eq
    rw [words_len,List.length_append,show (holes (k+1)).length = 3 from rfl] at h
    unfold g; rw [List.length_append,ha.1]; omega
  have go : (emit g).count true + 1 = 2^k + extra.toNat := by
    have b := words_ones k
    rw [(hr.map _).count_eq,List.map_append,List.count_append,holes_ones] at b
    rw [show emit g = emit r ++ emit add by simp [emit,g],List.count_append,ha.2.1]
    change 1 + (emit r).count true = 2^k at b
    omega
  have start : per k i ∈ g.map List.dropLast := by
    have hx : ∃ d : Bool, per k i ++ [d] ∉ holes (k+1) := by
      apply Classical.byContradiction
      intro hn
      have hh (d : Bool) : per k i ++ [d] ∈ holes (k+1) :=
        Classical.byContradiction (fun h => hn ⟨d,h⟩)
      have inj {a b : W} (ha : a ∈ holes (k+1)) (hb : b ∈ holes (k+1))
          (h : a.dropLast = b.dropLast) : a = b := by
        have nod := holes_nodup k hk
        simp [holes] at ha hb nod
        rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
          simp only [per_drop] at h <;> first | rfl | grind
      have := inj (hh true) (hh false) (by simp)
      simp at this
    obtain ⟨d,hd⟩ := hx
    exact List.mem_map.mpr ⟨_,keep _ (by simp [per_len]) hd,List.dropLast_concat⟩
  let e := pick g (fun b => b.dropLast == per k i)
  have he : e ∈ g := (picked (l:=g) (f:=fun b => b.dropLast == per k i) (by
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp start
    exact ⟨b,hb,by simp [eq]⟩)).1
  let p := finish (g.erase e).length [e] (g.erase e) e.tail
  obtain ⟨u,hp,wp⟩ := exhaust bal conn _ [e] (g.erase e) e.dropLast e.tail rfl
    (List.perm_cons_erase he) (.step (.nil _)) (by simp)
  let q := Walk.turn (per k i) p
  obtain ⟨hq,wq⟩ := wp.rot ((hp.map List.dropLast).mem_iff.mp start)
  have h : g.Perm q := hp.trans hq
  obtain ⟨hs,hc⟩ := readWalk wq (by
    intro a m heq
    have := len _ (h.mem_iff.mpr m)
    simp [heq] at this)
  have eq : route k i extra = emit q := rfl
  simp only [eq]
  refine ⟨?_,?_,hs,fun w hw hn => hc _ (h.mem_iff.mp (keep w hw hn))⟩
  · have hl : g.length = q.length := h.length_eq
    simpa [emit,hl] using gl
  · unfold emit at *
    rw [← (h.map _).count_eq]; exact go
end OMA.S_mo_455218

namespace OMA.S_mo_455218

def Covers (k : Nat) (y : W) : Prop := ∀ w : W, w.length = k → List.IsInfix w y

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
    · rw [phase,if_pos ⟨hk,p⟩]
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
    · rw [phase,if_neg (by simp [p])]
      exact ⟨l++a,by simp only [ret,per_add k 1,List.append_assoc,d,i]⟩
    · intro w hw
      by_cases hn : w ∈ holes (k+1)
      · exact List.infix_append_of_infix_left (List.infix_append_of_infix_left (g.ahead (by omega) w hn))
      exact non d w hw hn
    · intro h; omega
end OMA.S_mo_455218

namespace OMA.S_mo_455218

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
end OMA.S_mo_455218

namespace OMA.S_mo_455218

theorem build_eq (j : Nat) : build j = (stages j).val := by
  induction j with
  | zero => rfl
  | succ j ih => rw [build,ih,stages]

theorem avoids : ¬ concatenated stream := by
  rintro ⟨cut,order,h0,h⟩
  have db := (h 0).2
  simp only [h0,Nat.zero_add] at db
  exact Nat.ne_of_gt (bias (order 0)) (balance (order 0) _ db)

end OMA.S_mo_455218

open OMA.S_mo_455218

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  refine ⟨stream, ?_, coverage, avoids⟩
  intro m
  rw [output,build_eq]
  exact generated m
