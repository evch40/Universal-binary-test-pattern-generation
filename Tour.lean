import Graph
import Period
namespace Cover

def emit (p : Edges) : W := p.map (fun e => e.getLastD false)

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

def route (k i : Nat) (extra : Bool) : W :=
  let r := minusEdges (holes (k+1)) (words (k+1))
  let g := r ++ (if extra then [List.replicate (k+1) true] else [])
  let e := pick g (fun b => b.dropLast == per k i)
  let rest := g.erase e
  emit (Walk.turn (per k i) (finish rest.length [e] rest e.tail))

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
end Cover
