module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCtxOf
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOutRec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOutState

/-!
# The unshaded bigon on records: the host visit with a stack on the stem of `Q` (Theorem 14.10, `The diagram`)

When the stack of the deleted `Q` after the vacuum step is not empty, the record after the visit (`Record.visitRec`)
describes the cleaned state after the visit with the naming `visitNm` and the same darts, keeps the invariants, the
forms and the counts of `WBVisitSpec`, and has the shapes after the visit that the merge reads, with the root
crossing of the visit (`visitRec_spec_stack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The shapes after the visit that the merge reads**, with a nonempty stack. -/
theorem visit_outShape_stack (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {ds : List Dt} {c d : Dt} {τ : NFTerm}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ])
    (C : VisitCtx Kt K letters decs PM r nm e ((wbVacOut Kt vac st c d τ).1.canon Kt)
      ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt) (wbVisitPlanOut Kt vac st c d τ) (r.wbVisitKeys (e d).val) d)
    (hvsh : VisitShape r (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1)
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) :
    wbVisitOutShape Kt vac st c d τ ((r.wbVisitKeys (e d).val).visitRecord r ops)
      (visitNm r e nm (wbVisitPlanOut Kt vac st c d τ) (r.wbVisitKeys (e d).val)) (e d).val true := by
  obtain ⟨hφ, hz, ⟨xy, hxy, hxy1, hxy2⟩, hdv⟩ := wbVisitPlanOut_corners (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨-, -, -, -, -, hbS, hcS, -⟩ := wbVisitOut_visitFacts (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨-, -, -, -, cnamec, -⟩ := h.wbClear_spec laws hoi
  set s := (wbVacOut Kt vac st c d τ).1 with hsdef
  set V := r.wbVisitKeys (e d).val with hV
  set pl := wbVisitPlanOut Kt vac st c d τ with hpl
  set t := s.canon Kt with htdef
  have hS : s.S = (st.liftAt c).S := OState.S_of_base hbS
  have htS : t.S = s.S := rfl
  have htc : t.cname = s.cname := rfl
  have hgr := V.visitRecord_graph r ops
  -- the corners and darts of the bigon in the record
  set z := (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d) with hzdef
  have hzb : t.black z = true := by
    have hb : t.base = (st.liftAt c).base := hbS
    rw [OState.black_of_base hb]; exact h.black_kz
  have hkz : ((st.liftAt c).wbClear Kt d).cname z = t.cname z := by rw [htc, hcS, cnamec]
  have hmgKz : ((V.visitRecord r ops).mgKzN (e d).val) = t.cname z := by
    unfold Record.mgKzN DartCode.mgKz
    rw [hgr, C.vLinv_enum, C.vLinv_enum, C.den_cname z hzb, htS, hS]
  have hq : pl.q = (st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d) := by rw [C.hq, htS, hS]
  have hmgKb : ((V.visitRecord r ops).mgKbN (e d).val) = t.cname pl.q := by
    unfold Record.mgKbN DartCode.mgKb
    rw [hgr]
    have hR := C.den_R d
    unfold DartCode.R
    rw [← hR, C.vLinv_enum, C.den_cname pl.q C.vf.blackQ, C.hq]
  have hvQ : pl.vQ = facePerm (st.liftAt c).S d := by
    show facePerm s.S d = _; rw [hS]
  have hF : (V.visitRecord r ops).graph.F (e d).val = (e pl.vQ).val := by
    rw [hgr]
    show r.graph.L (r.graph.R (e d).val) = _
    unfold DartCode.L DartCode.R
    rw [← C.den_R d, ← C.den_L (t.S.right d)]
    rfl
  obtain ⟨-, A, hRA, hA⟩ := hvsh
  rw [hkz] at hA
  -- the root crossing
  have hρ := C.visit_mgRoot ops hdv
  have hroot : WBVisitKeys.isRoot r (e d).val = true := by
    obtain ⟨vs, hvs, hFv⟩ := C.den_verts
    obtain ⟨v, hv, hvr⟩ := hdv
    obtain ⟨w, hw, hvw⟩ := SymPlGH.Decision.Even.Open.forall₂_mem_left_exists hFv (hvs.mem_iff.mpr hv)
    unfold WBVisitKeys.isRoot
    exact List.any_eq_true.mpr ⟨w, hw, by rw [← hvw.1, hvr]; simp⟩
  obtain ⟨hn₁, hn₂⟩ := visitNm_root nm pl V hxy hroot
  obtain ⟨hl₁, hl₂⟩ := csd_len C.vf hxy
  have hps : pl.ps = (wbVacOut Kt vac st c d τ).2.1 := rfl
  have hwne : r.program.word V.PQ ≠ [] := C.si.wordsNonempty _ C.hP
  obtain ⟨more, hprog⟩ := (V.shapeKept_visitRecord r ops).program
  have hcw : crossWord (V.visitRecord r ops).program V.PQ false = stackWord (wbVacOut Kt vac st c d τ).2.1 := by
    unfold crossWord
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hprog, WordProgram.word_append (WBVisitKeys.visitBase r V).program _ C.hP, WBVisitKeys.visitBase_program, C.hW, hps,
      stackWord_rec_eq_open]
  have hlen : (stackWord (wbVacOut Kt vac st c d τ).2.1).length = xy.1.length := by
    rw [stackWord_rec_eq_open, hl₁, hps]
  have hlen₂ : (stackWord (wbVacOut Kt vac st c d τ).2.1).length = xy.2.length := by
    rw [stackWord_rec_eq_open, hl₂, hps]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hw1
    obtain ⟨body, Ar, rest, h₁, h₂, h₃⟩ := C.visit_treeX ops hz hzb hA hRA w hw hw1
    refine ⟨body, Ar, rest, ?_, h₂, ?_⟩
    · rw [hρ]; exact h₁
    · rw [hmgKz]; exact h₃
  · intro w hw hw1
    rw [hF] at hw1
    obtain ⟨body, rest, h₁, h₂⟩ := C.visit_treeY ops (by rw [hvQ]; exact hφ) w hw hw1
    exact ⟨body, rest, h₁, by rw [hmgKb]; exact h₂⟩
  · rw [hρ]
    refine ⟨hcw, ?_, ?_, ?_⟩
    · rw [hlen, hn₁, hxy1]
    · rw [hlen₂, hn₂, hxy2]
    · rintro ⟨hW, -, -⟩
      apply hwne
      rw [C.hW, hps, ← stackWord_rec_eq_open, hW]

/-- **The host visit on records with a stack on the stem of `Q`**: the conclusion of `WBVisitSpec` when the stack of
the deleted `Q` after the vacuum step is not empty. -/
theorem visitRec_spec_stack (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hK : K.DetachedLocal) (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {ds : List Dt} {c d : Dt} {τ : NFTerm}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ])
    (hD : DenotesE Kt K r nm e ((wbVacOut Kt vac st c d τ).1.strip.clean₃ Kt)) (hs : StageInv K letters r)
    (hF : r.FormsSound K Kt)
    (hshY : StackShape r nm (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (wbVacOut Kt vac st c d τ).2.1)
    (hvsh : VisitShape r (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1)
    (hps : stackWord (wbVacOut Kt vac st c d τ).2.1 ≠ []) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (Record.visitRec ops r (e d).val).graph.count),
      DenotesE Kt K (Record.visitRec ops r (e d).val) nm' e' ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt) ∧
      (∀ x, (e' x).val = (e x).val) ∧
      StageInv K letters (Record.visitRec ops r (e d).val) ∧
      (Record.visitRec ops r (e d).val).FormsSound K Kt ∧
      wbVisitOutShape Kt vac st c d τ (Record.visitRec ops r (e d).val) nm' (e d).val (r.hasQ (e d).val) ∧
      (Record.visitRec ops r (e d).val).graph = r.graph ∧ (Record.visitRec ops r (e d).val).q = r.q ∧
      (Record.visitRec ops r (e d).val).treeCorners = r.treeCorners ∧
      (Record.visitRec ops r (e d).val).treeReadouts = r.treeReadouts ∧
      (Record.visitRec ops r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (Record.visitRec ops r (e d).val).treeLeaves = r.treeLeaves ∧
      (Record.visitRec ops r (e d).val).programNodes +
          3 * (Record.visitRec ops r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 3 * (r.treeCorners + r.vertexTrees.length + r.hangCount) +
          (r.graph.count + 1) + (2 * r.treeCrossings + r.treeReadouts) ∧
      (Record.visitRec ops r (e d).val).treeCrossings ≤
        r.treeCrossings + r.treeCorners + r.vertexTrees.length + r.hangCount ∧
      (Record.visitRec ops r (e d).val).exprNodes ≤ r.exprNodes + r.graph.count + 2 * r.hangCount +
        5 * (r.graph.count + 1) + 5 * (2 * r.treeCrossings + r.treeReadouts) + 10 := by
  obtain ⟨C, hq⟩ := visitCtx_of (K := K) laws wl hu hcl hp spot hoi h hexp hD hs hshY hvsh hps
  rw [Record.visitRec_of_hasQ ops hq, hq]
  set V := r.wbVisitKeys (e d).val with hV
  have hdim : K.A.dim = Kt.dim := hD.1
  have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
  have hspot := C.visitSpot
  have hgr := V.visitRecord_graph r ops
  let e' : Dt ≃ Fin (V.visitRecord r ops).graph.count := e.trans (finCongr (by rw [hgr]))
  have he' : ∀ x, (e' x).val = (e x).val := fun x => rfl
  obtain ⟨hS', hF'⟩ := WBVisitKeys.visitRecord_stageInv hs hF hspot hK hdim PL hmc hbl ops hrot
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ :=
    WBVisitKeys.visitRecord_counts hs hF hspot hK hdim PL hmc hbl ops hrot
  exact ⟨visitNm r e nm (wbVisitPlanOut Kt vac st c d τ) V, e', C.visit_denotesE hF hK PL hmc hbl ops hrot he', he',
    hS', hF', visit_outShape_stack laws wl hu hcl hp spot hoi h hexp C hvsh ops, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩

end SymPlGH.Paper.Section14Record
