module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitNewKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitFormsRun
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCtxOf
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpecEmpty
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMoveCover
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge

/-!
# The host visit keeps the invariant of the expansion and the cover of the faces (Theorem 14.10, Lemma 14.23)

The host visit on records (`Record.visitRec`) keeps the invariant of the expansion and the cover of the faces
(`wbVisitPlusCover_visitRec`). When the stack of the deleted `Q` after the vacuum step is empty, no stack stands on
its stem and the visit keeps the record. Otherwise the record is in the context of the visit (`VisitCtx`): the facts
of the faces of the visit hold (`VisitCtx.visitGeom`), the record after the visit is covered
(`WBVisitKeys.visitRecord_covered`), the row of the visit keeps the runs of the diagram and the cover of the faces
(`visitRecord_runsCover`, with the facts of the crossings after the visit of `VisitCtx.runs_cross` and its companions),
and the stored forms keep their runs (`WBVisitKeys.visitRecord_formsRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked
open WBVisitKeys

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The host visit keeps the invariant of the expansion and the cover of the faces** (Theorem 14.10, Lemma 14.23),
when the operations of the kit rotate inverses, the catalogue covers the rotations, carries the currents past words
letter by letter, lists and spells the words of every program and lists the letters spelled. -/
theorem wbVisitPlusCover_visitRec
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) (hrc : Cat.RotCovered K ops₀) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    WBVisitPlusCover Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (Record.visitRec ops₀) := by
  intro hF hCat hNew laws wl _ _ hmc hK hbl Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hs hFs _ _ hshY
    hvsh hTs hrs hP
  by_cases hps : stackWord (wbVacOut Kt vac st c d τ).2.1 = []
  · -- the empty stack: the visit keeps the record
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
    have hF' : r.graph.F (e d).val = (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val := by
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
    rw [Record.visitRec_of_not_hasQ ops₀ hq]
    exact hP
  · -- the context of the visit
    obtain ⟨C, hq⟩ := visitCtx_of laws wl hu hcl hp spot hoi h hexp hD hs hshY hvsh hps
    set V := r.wbVisitKeys (e d).val with hV
    have hvr : Record.visitRec ops₀ r (e d).val = V.visitRecord r ops₀ := by
      unfold Record.visitRec; rw [if_pos hq]
    have hdim : K.A.dim = Kt.dim := C.den.1
    have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
    obtain ⟨hSR, -⟩ := visitRecord_stageInv (V := V) hs hFs C.visitSpot hK hdim PL hmc hbl ops₀ hrot₀
    obtain ⟨hFd, hpn, hlen, hpP, hRx⟩ := visitPipe_facts Cat hs hFs C.visitSpot hK hdim PL hmc hbl ops₀ hrot₀
    have hne : r.faces ≠ [] := by
      obtain ⟨outer, inner, hfaces, -⟩ := C.den.2.1.2.2.2.2.2.2.2
      rw [hfaces]; simp
    have hcovR := visitRecord_covered ops₀ hCat hK hrc C.visitSpot hs hP.1.covered
    have G := C.visitGeom
    have hkR : ((V.visitRecord r ops₀).trees.flatMap RTree.keys).Nodup := hSR.keysNodup
    obtain ⟨hrun, hcov⟩ := visitRecord_runsCover (Cat := Cat) ops₀ G C.baseFacts hs hSR hcovR hCat hNew hK htr hF
      hWL hOW hP.1 hP.2 hne hFd hpn hlen hpP hRx (visitKeyPerm_invol r V) (C.runs_slots ops₀ G Cat)
      (C.runs_cross ops₀ G) (C.runs_read ops₀) (C.runs_look ops₀ G hkR) (C.runs_nodes ops₀ G) (C.runs_node ops₀)
      (C.runs_inv ops₀ hkR)
    have hrsR : (V.visitRecord r ops₀).RotSides := hvr ▸ Record.visitRec_rotSides ops₀ hrot₀ hs hrs (e d).val
    have hFR := visitRecord_formsRun ops₀ htr hCat hNew hK hWL hOW hSp hnil happ hs hTs hFs hP.1 hSR hcovR hrun hrsR
    rw [hvr]
    exact ⟨⟨hrun, hcovR, hFR⟩, hcov⟩

end SymPlGH.Paper.Section14Record
