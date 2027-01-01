module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitBack

/-!
# The unshaded bigon on records: a face after the visit read back is the old face (Theorem 14.10, `The diagram`)

Read back through `visitBack`, the reading of a face after the visit is its old reading up to the starting point
(`VisitCtx.back_cyc`): both agree with the middle reading `visitMid` (the near side of `κQ` at the start of the entry
of `d`, the far side after the stretch of `q`), the old reading by moving the near side from the end of the entry of
`φ d` to the start of the entry of `d` (`VisitCtx.old_mid`), the reading after the visit by moving the far side from
the end of the entry where the last visit is read to the entry of `q`, across the ghost roots between
(`VisitCtx.back_mid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The middle entry of a dart**: the near side of `κQ` at `d`, the stretch, the far side of `κQ` at `q`, the old
items without `κQ`. -/
def visitMid (t : OState Dt) (r : Record) (e : Dt ≃ Fin r.graph.count) (V : WBVisitKeys) (d q : Dt)
    (f : List ℕ × List (List RItem) × ℕ) (w : Dt) : List RItem :=
  (if w = d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++ r.stretchItems (e (t.S.right w)).val ++
    (if w = q then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
    ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ)

theorem facePerm_apply' (st : OState Dt) (w : Dt) : facePerm st.S w = st.S.left (st.S.right w) := rfl

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem stretchItems_nil {y : Dt} (h : (t.fringes y).length = 0) : r.stretchItems (e y).val = [] := by
  have hsl := c.stretch_len y
  rw [h] at hsl
  have : WBVisitKeys.stretch r (e y).val = [] := List.length_eq_zero_iff.mp hsl
  show (WBVisitKeys.stretch r (e y).val).flatMap _ = []
  rw [this]; rfl

theorem d_ne_q : d ≠ pl.q := ((c.vf.csd_some d).mp c.dvis).2.1

theorem facePerm_d : facePerm t.S d = t.S.left (t.S.left pl.q) := by
  rw [facePerm_apply', c.hq]; simp

/-- **An old entry**: the stretch, the far side of `κQ` at `q`, the old items without `κQ`, the near side of `κQ` at
`φ d`. -/
theorem old_split {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) (hwhite : ∀ w ∈ dartsOf e f.1, t.C.faceColour w = false)
    {w : Dt} (hw : w ∈ dartsOf e f.1) :
    faceOld r e f w = r.stretchItems (e (t.S.right w)).val ++
      ((if w = pl.q then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
        ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ) ++
        (if w = facePerm t.S d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else [])) := by
  obtain ⟨-, ⟨rest, hrest⟩, -⟩ := c.faceOld_spec hf hold hcyc hw
  have hs := c.rest_struct hf hold hcyc hwhite hw
  have hiff : (t.S.left⁻¹ (t.S.left⁻¹ w) = pl.q) ↔ w = facePerm t.S d := by
    rw [c.facePerm_d]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  have hite : (if t.S.left⁻¹ (t.S.left⁻¹ w) = pl.q then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) =
      (if w = facePerm t.S d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) := by
    by_cases h : w = facePerm t.S d
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [← hite, ← hs, ← hrest, List.drop_left]

/-- **The old reading is the middle reading**, the near side of `κQ` moved from the end of the entry of `φ d` to the
start of the entry of `d`. -/
theorem old_mid {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) (hwhite : ∀ w ∈ dartsOf e f.1, t.C.faceColour w = false) :
    CycEq (((dartsOf e f.1).map (faceOld r e f)).reverse.flatten)
      (((dartsOf e f.1).map (visitMid t r e V d pl.q f)).reverse.flatten) := by
  refine move_cyc hcyc (faceOld r e f) (visitMid t r e V d pl.q f) (u := facePerm t.S d) (t := 0)
    (x := ⟨V.kQ, some false, V.PQ⟩) (fun hu => ⟨?_, fun s h₁ h₂ => by omega⟩) ?_
  · rw [c.old_split hf hold hcyc hwhite hu, if_pos rfl]
    simp
  · intro w hw
    have hinv : (facePerm t.S)⁻¹ (facePerm t.S d) = d := by simp
    rw [zero_add, pow_one, hinv]
    unfold visitMid
    by_cases hwF : w = facePerm t.S d
    · rw [if_pos hwF]
      rw [hwF] at hw ⊢
      have hdl : (faceOld r e f (facePerm t.S d)).dropLast = r.stretchItems (e (t.S.right (facePerm t.S d))).val ++
          (if facePerm t.S d = pl.q then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
          ((faceOld r e f (facePerm t.S d)).drop
            (r.stretchItems (e (t.S.right (facePerm t.S d))).val).length).filter (fun it => it.key != V.kQ) := by
        conv_lhs => rw [c.old_split hf hold hcyc hwhite hw, if_pos rfl]
        rw [← List.append_assoc, List.dropLast_concat, List.append_assoc]
      rw [hdl]
      simp only [List.append_assoc]
    · rw [if_neg hwF]
      conv_rhs => rw [c.old_split hf hold hcyc hwhite hw, if_neg hwF]
      simp only [List.append_nil, List.append_assoc]

theorem right_inj {a b : Dt} (h : t.S.right a = t.S.right b) : a = b := by
  have := congrArg t.S.right h
  rwa [t.C.pairInvolutive, t.C.pairInvolutive] at this

theorem val_inj {a b : Dt} (h : (e a).val = (e b).val) : a = b := e.injective (Fin.ext h)

/-- The old items of a ghost root after its stretch are none. -/
theorem old_ghost_nil {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {g : Dt} (hg : g ∈ dartsOf e f.1)
    {v : VRec Dt} (hv : v ∈ t.verts) (hvg : v.root = g) (hvt : v.tree = .copy .nil) :
    (faceOld r e f g).drop (r.stretchItems (e (t.S.right g)).val).length = [] := by
  obtain ⟨-, hseg⟩ := c.ghost_shape hv hvt
  rw [hvg] at hseg
  have hrest := c.rest_legs hf hold hcyc hg
  rw [hseg] at hrest
  exact visit_items_nil_of_legs r.program nm (fun it hit => c.tree_item_word_ne
    ((c.faceOld_spec hf hold hcyc hg).2.2 it (List.mem_of_mem_drop hit))) hrest.symm

open Classical in
/-- **An entry after the visit read back**, with the first visit placed: the near side of `κQ` at `d`, the stretch,
the far side where the last visit leaves a hanging tree, the old items without `κQ`, the far side where the last
visit is of the corner two steps back. -/
theorem back_first {zl : Visit} (hl : V.lastKs r = some (V.leaveOf r zl).ks) (okl : WBVisitKeys.visitOk r zl)
    (hzl : ∀ y ∈ pl.L, ∀ j, zl = .fringe (e y).val j → j + 1 = (t.fringes y).length)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {w : Dt} (hw : w ∈ dartsOf e f.1) :
    (faceNew t r e V f w).filterMap (V.visitBack r) =
      (if w = d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++ r.stretchItems (e (t.S.right w)).val ++
        (if t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          zl = .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1) then
            [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
        ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ) ++
        (if (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true ∧
          zl = .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) := by
  rw [c.back_entry c.first_eq hl (firstVisit_ok (t := t) (e := e) (d := d)) okl hf hold hcyc
    (fun y j h => firstVisit_fringe h) hzl hw]
  obtain ⟨L', hL'⟩ := c.L_cons
  have hdL : t.S.right d ∈ pl.L := by rw [hL']; exact List.mem_cons_self
  have e1 : ((if t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          firstVisit t r e d = .fringe (e (t.S.right w)).val 0 then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++
        r.stretchItems (e (t.S.right w)).val ++
        (if t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          zl = .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1) then
            [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
        (if (pl.csd w).isSome = true ∧ firstVisit t r e d = .corner (e w).val then
          [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else [])) =
      (if w = d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++ r.stretchItems (e (t.S.right w)).val ++
        (if t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          zl = .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1) then
            [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) := by
    by_cases hn : 0 < (t.fringes (t.S.right d)).length
    · have hfv : firstVisit t r e d = .fringe (e (t.S.right d)).val 0 := by unfold firstVisit; rw [if_pos hn]
      have h2 : ¬ ((pl.csd w).isSome = true ∧ firstVisit t r e d = .corner (e w).val) := by
        rw [hfv]; exact fun h => Visit.noConfusion h.2
      rw [if_neg h2, List.append_nil]
      by_cases hwd : w = d
      · subst hwd
        have h1 : t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
            firstVisit t r e w = .fringe (e (t.S.right w)).val 0 := ⟨hdL, hn, hfv⟩
        rw [if_pos h1, if_pos rfl]
      · have h1 : ¬ (t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
            firstVisit t r e d = .fringe (e (t.S.right w)).val 0) := by
          rw [hfv]; exact fun h => hwd (c.right_inj (c.val_inj (Visit.fringe.inj h.2.2).1)).symm
        rw [if_neg h1, if_neg hwd]
    · have hfv : firstVisit t r e d = .corner (e d).val := by unfold firstVisit; rw [if_neg hn]
      have h1 : ¬ (t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          firstVisit t r e d = .fringe (e (t.S.right w)).val 0) := by
        rw [hfv]; exact fun h => Visit.noConfusion h.2.2
      rw [if_neg h1]
      by_cases hwd : w = d
      · subst hwd
        have hn0 : (t.fringes (t.S.right w)).length = 0 := by omega
        have h2 : (pl.csd w).isSome = true ∧ firstVisit t r e w = .corner (e w).val := ⟨c.dvis, hfv⟩
        have h3 : ¬ (t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
            zl = .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1)) := fun h => by omega
        rw [if_pos h2, if_pos rfl, c.stretchItems_nil hn0, if_neg h3]
        rfl
      · have h2 : ¬ ((pl.csd w).isSome = true ∧ firstVisit t r e d = .corner (e w).val) := by
          rw [hfv]; exact fun h => hwd (c.val_inj (Visit.corner.inj h.2)).symm
        rw [if_neg h2, if_neg hwd]
        simp only [List.nil_append, List.append_nil]
  rw [e1]

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
