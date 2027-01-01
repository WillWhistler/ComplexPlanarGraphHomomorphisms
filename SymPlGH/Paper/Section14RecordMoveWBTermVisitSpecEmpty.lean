module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitEmpty
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOutState
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOutRec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitKeysOf

/-!
# The unshaded bigon on records: the host visit with the empty stack (Theorem 14.10, `The diagram`)

When the stack of the deleted `Q` after the vacuum step is empty, no stack stands on its stem (`Record.hasQ` is false),
the visit on records keeps the record, and the record describes the cleaned state after the visit with the same naming
and darts; the trees of the bigon are as the merge reads them, with no root crossing (`visitRec_spec_empty`).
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

/-- **The host visit on records with the empty stack**: the conclusion of `WBVisitSpec` when the stack of the deleted
`Q` after the vacuum step is empty. -/
theorem visitRec_spec_empty (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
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
    (hvsh : VisitShape r (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1)
    (hps : stackWord (wbVacOut Kt vac st c d τ).2.1 = []) :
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
  obtain ⟨vf, hsim, huc, -, -, hbS, hcS, -⟩ := wbVisitOut_visitFacts (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨-, -, ⟨xy, hxy, -, hxy2⟩, -⟩ := wbVisitPlanOut_corners (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨-, -, -, -, cnamec, -⟩ := h.wbClear_spec laws hoi
  set s := (wbVacOut Kt vac st c d τ).1 with hsdef
  set t := s.canon Kt with htdef
  have hS : s.S = (st.liftAt c).S := OState.S_of_base hbS
  have hden : DenotesE Kt K r nm e t := hD.of_similar hsim
  have htS : t.S = (st.liftAt c).S := hS
  have htc : t.cname = (st.liftAt c).cname := hcS
  have hb : t.base = (st.liftAt c).base := hbS
  have hL : ∀ x, (e (t.S.left x)).val = r.graph.left.getD (e x) 0 := hden.2.1.1
  have hR : ∀ x, (e (t.S.right x)).val = r.graph.right.getD (e x) 0 := hden.2.1.2.1
  have hN : ∀ x, t.black x = true → t.cname x = r.graph.cornerNames.getD (e x) 0 := hden.2.1.2.2.2.2.1
  rw [htS] at hL hR
  have hrnd : (r.vertexTrees.map Prod.fst).Nodup := by
    obtain ⟨vs, hp', hf⟩ := hden.2.1.2.2.2.2.2.1
    have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
        (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
        m.map Prod.fst = l.map fun v => (e v.root).val := by
      intro l m h
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, ih, h.1]
    rw [key vs r.vertexTrees hf]
    have h1 : (vs.map VRec.root).Nodup :=
      (hp'.map VRec.root).nodup_iff.mpr (roots_nodup_of _ huc.records.vertNodup)
    have : (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val := by simp
    rw [this]
    exact h1.map fun a b hab => e.injective (Fin.ext hab)
  -- the names of the corners of the bigon
  have hkb : r.graph.cornerNames.getD (r.graph.mgKb (e d).val) 0 =
      ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) := by
    unfold DartCode.mgKb
    unfold DartCode.R
    rw [← hR d, DartCode.Linv_enum e hL, cnamec, ← htc]
    exact (hN _ (by rw [OState.black_of_base hb]; exact h.black_kb)).symm
  have hkz : r.graph.cornerNames.getD (r.graph.mgKz (e d).val) 0 =
      ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)) := by
    unfold DartCode.mgKz
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL, cnamec, ← htc]
    exact (hN _ (by rw [OState.black_of_base hb]; exact h.black_kz)).symm
  have hF' : r.graph.F (e d).val = (e (facePerm (st.liftAt c).S d)).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    unfold DartCode.L DartCode.R
    rw [← hR d, ← hL ((st.liftAt c).S.right d)]
    rfl
  have hpsO : SymPlGH.Decision.Even.Open.stackWord (wbVisitPlanOut Kt vac st c d τ).ps = [] := by
    rw [← stackWord_rec_eq_open]; exact hps
  obtain ⟨⟨T, hRT, hST⟩, A, hRA, hA⟩ := hvsh
  have hT := hST.1 hps
  subst hT
  -- no stack on the stem
  have hq : r.hasQ (e d).val = false := by
    rw [Record.hasQ_eq]
    unfold Record.stemQ
    rw [hF']
    rcases hRT with h' | ⟨rest, h'⟩ <;> rw [h']
  rw [Record.visitRec_of_not_hasQ ops hq, hq]
  refine ⟨nm, e, DenotesE.of_emptyVisit vf hpsO huc hden, fun _ => rfl, hs, hF, ?_, rfl, rfl, rfl,
    rfl, rfl, rfl, by omega, by omega, by omega⟩
  -- the shapes the merge reads
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hw1
    have htw : r.wbTreeAt (e d).val = w.2 := by rw [← hw1]; exact Record.wbTreeAt_eq hrnd hw
    have hch : A.chainTo (r.mgKzN (e d).val) = true := by
      unfold Record.mgKzN
      rw [hkz]
      rcases hA with rfl | ⟨κ, p, b, rfl⟩ <;> simp [RTree.chainTo]
    rcases hRA with h' | ⟨rest, h'⟩ <;> rw [htw] at h'
    · exact ⟨w.2, A, .nil, rfl, Or.inr h', hch⟩
    · exact ⟨w.2, A, rest, rfl, Or.inl h', hch⟩
  · intro w hw hw1
    rw [hF'] at hw1
    have htw : r.wbTreeAt (e (facePerm (st.liftAt c).S d)).val = w.2 := by
      rw [← hw1]; exact Record.wbTreeAt_eq hrnd hw
    have hkbN : r.mgKbN (e d).val =
        ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) := hkb
    rw [hkbN]
    rcases hRT with h' | ⟨rest, h'⟩ <;> rw [htw] at h'
    · exact ⟨w.2, .nil, rfl, Or.inr h'⟩
    · exact ⟨w.2, rest, rfl, Or.inl h'⟩
  · show stackWord (wbVacOut Kt vac st c d τ).2.1 = [] ∧ stackFirst (wbVacOut Kt vac st c d τ).2.1 = [] ∧
      ((st.liftAt c).wbVisitDesc Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1
        ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ
        ((st.liftAt c).wbRecX d).1).1 = []
    rw [← hxy2]
    refine ⟨hps, (emptyVisit_ends vf hpsO).1, ?_⟩
    have hl := (csd_len vf hxy).2
    rw [hpsO] at hl
    exact List.length_eq_zero_iff.mp hl

end SymPlGH.Paper.Section14Record
