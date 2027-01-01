module

public import SymPlGH.Paper.Section14RecordWiringSeriesWLPEmitOcc

/-!
# The emission keeps the old occurrences (Lemma 14.39 (b))

The record with the emitted vector before its last rotation (`Record.wlpTrackEmit`) has the content of the bigon
swapped for the emitted vector, the readout leaf on the dual `pD` of the exposed wire read beside it
(`Record.SwapContent`). On each side of the hub, with or without another wire, an old node occurs in the emitted
vector only inside the aligned map, so only where it occurs in the aligned content; and no old node occurs in a port
of `pD`. So every occurrence of a letter of an old node after the emission has one before it
(`Record.wlpTrackEmit_oldOccs_someL`, `_someR`, `_noneL`, `_noneR`); without an exposed wire the diagram stays
(`Record.wlpTrackEmit_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Emit

variable {Kt' : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

theorem Record.wlpTrackEmit_oldOccs_someL (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record} {d m a : ℕ}
    (hside : r.hubSide d = false)
    (hm : (r.leafAligned ops d).2.sideWire false = some m) (ha : (r.leafAligned ops d).2.sideWire true = some a)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (W : Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F))
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hFA : ∃ R, R.program = F.program ∧ R.exprs = F.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hrex : r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length)
    (hJ1 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      e.2.1 = e'.2.1 → e = e')
    (hJ2 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)),
      e.2.1 ≠ e'.2.1)
    (hJ4 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      (legOfCode e.2.1).1 < (r.leafAligned ops d).1.exprs.length)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node)
    (hpre : r.wlpPre d ≠ [] → ∃ k, (r.wlpTrackPre ops cT dT d F).exprs[r.wlpPreNode ops cT dT d]? =
      some (.rotate (Record.faceContent r (r.wlpBeyondIdx d)) k) ∧
        (r.leafAligned ops d).1.exprs.length + 7 < r.wlpPreNode ops cT dT d) :
    ∀ {N : ℕ}, N ≤ (r.leafAligned ops d).1.program.length →
      Record.OldOccs Cat K N (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, hw0, hw1, hpD, hpM⟩ := emitL_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitL_program_nodes ops cT hm ha hEF
  have hpMl := hpM
  have hpDl := hpD
  have hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F) := ⟨hWL _, hOW _, W.typed, W.covered⟩
  have hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward := by
    have h := hS'.exprBackward
    unfold Record.ExprsBackward at h ⊢
    simp only [he]; exact h
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hCl : (runTgt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d))) 0).length =
      (Record.readingSlots Cat (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d)).length := by
    obtain ⟨t, ht, hw⟩ := W.words _ hfi
    exact length_runTgt_of_words (hWL _) (hOW _) W.typed W.covered ht hw
  have hocc := fun kH kG back fwd bBack bFwd NewM NewC X =>
    Record.wlpTrackEmit_occ_someL (back := back) (fwd := fwd) (bBack := bBack) (bFwd := bFwd) (NewM := NewM)
      (NewC := NewC) ops cT dT hCat hNew hK hFC hFR hside hm ha hS hS' hFS hF hEF hx hcov hPread hPc hmA kH kG X
  have hcodes := fun (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F)) kH kG hkH hkG =>
    Record.wlpTrackEmit_codes_someL (kH := kH) (kG := kG) ops cT dT htr hside hm ha hF hS hbb hbl hEF hmA hE hB hr
      hrex hkH hkG hJ1 hJ2 hJ3 hJ4 hfree hpre
  have noM := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (le_refl _) hpMl).1
  have noD := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (Nat.le_succ _) hpDl).1
  have hJM : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
      (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program (r.leafAligned ops d).1.program.length) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  set s := r.wlpTrackPre ops cT dT d F with hs
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f := (r.leafAligned ops d).2 with hf
  rw [← he] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [← hp] at hw0 hw1 hpD hpM hocc hnM hnD
  have hBw : Backward s.program := by rw [hp]; exact hS'.backward
  have hwD : s.program.word (s₁.program.length + 1) = WordNode.dualWord (s.program.word s₁.program.length) := by
    rw [hw0, hw1]
  have hj : f.map < s₁.exprs.length + 4 := by omega
  obtain ⟨sJ, tJ, hlJ⟩ := exprLegs_of_typed (K := K) hE.typed (show f.map < s.exprs.length from
    (List.getElem?_eq_some_iff.mp e4).1 |> fun h => by omega)
  obtain ⟨R, hRp, hRe, hRsh, ⟨-, back, fwd, bB, bF, NM, NC, XR⟩, hFS'⟩ := hFA
  have hRp' : R.program = s.program := hRp.trans hp.symm
  have hRe' : R.exprs = s.exprs := hRe.trans he.symm
  have X := XR.toS hRp' hRe' hRsh
  rw [nodeTagged_congr hRp' hRe'] at X
  obtain ⟨hfc, hfr, hff⟩ := Record.wlpTrackPre_fresh ops cT dT r F d
  have hhub' : ∃ T, (r.graph.leafR₂ d, T) ∈ s.vertexTrees ∧ hubSplit T ≠ none := by rw [hvt]; exact hhub
  have X' : FormRunsS Cat K s (Record.nodeTagged Cat K s f.map)
      (Record.nodeTagged Cat K s (Record.faceContent s (r.wlpBigonIdx d))) back fwd bB bF NM NC := by
    rw [hPc]; exact X
  obtain ⟨G, H, oH, oG, HS, M, hTE, O, kH, kG, hkH, hkG, rfl, rfl⟩ := emitSomeL_parts (K := K) hE e0 e1 e2 e3 e4 hj e5 e6 e7 e8 hwD hpM hpD hlJ
    (κ₀ := r.freshKey) (h := r.graph.leafR₂ d)
    (tf := hubAddReadout (some (r.freshKey, dT false m, s₁.program.length + 1)))
    (Q := fun T => hubSplit T ≠ none) hfi (emitHub_crossingsKN _) (emitHub_crossingsKI _)
    (fun T x => emitHub_readouts _ _ _ T x) hhub' hfc hfr hff hCl X'
  have hEm : r.wlpTrackEmit ops cT dT d F = s.swapRec (r.wlpBigonIdx d)
      (Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)) ++ [⟨r.freshKey, none, s₁.program.length + 1⟩])
      (s₁.exprs.length + 8) (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT false m, s₁.program.length + 1))) := by
    rw [Record.wlpTrackEmit_eq, Record.leafReadout_someL ops cT dT hside hm, Record.wlpEmitNode_someL ops cT hside hm ha]
    congr 1
    unfold Record.wlpEmitReading
    rw [hside, Record.leafReadout_someL ops cT dT hside hm, hPread]
    rfl
  obtain ⟨hfl, hJs, hc, -⟩ := emitSomeL_typing (K := K) hE e0 e1 e2 e3 e4 hj e5 hwD hpM hpD hlJ
  have hl' : R.exprLegs K f.map = some (sJ, tJ) := by rw [exprLegs_congr_sw' hRp' hRe']; exact hlJ
  have S := emitSrcEnds_of hFS' hRp' hRe' hl' (by rw [hJs, hfl, List.length_append])
  obtain ⟨oSh, oOld, oNew, oRead, oNLO, oNLS⟩ := hocc kH kG back fwd bB bF NM NC X
  rw [hEm] at oSh oNLS hcodes
  have hG₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program (s₁.exprs.length + 7) 0) kG []
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))) (Cat.flatAddr s.program q) B :=
    fun q hq => wrapOcc_noOccAt hBw hFR hq _ kG [] _ (by simp) (vac_flatW_listed _)
  have hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program s₁.exprs.length 0) kH
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))) (Cat.flatAddr s.program q) B :=
    fun q hq => wrapOcc_noOccAt hBw hFR hq _ kH _ _ (vac_flatW_listed _) (vac_flatW_listed _)
  intro N hN
  rw [hEm]
  exact HS.oldOccs
    (fun q hq p x hx => emitLE_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD X' hG₀ hH₀ q (by omega) (by omega) (by omega) p x hx)
    (fun q hq b => (emit_noReach_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD (by omega) (by omega) (by omega) b).2)

theorem Record.wlpTrackEmit_oldOccs_someR (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record} {d m a : ℕ}
    (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = some a)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (W : Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F))
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hFA : ∃ R, R.program = F.program ∧ R.exprs = F.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hrex : r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length)
    (hJ1 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      e.2.1 = e'.2.1 → e = e')
    (hJ2 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)),
      e.2.1 ≠ e'.2.1)
    (hJ4 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      (legOfCode e.2.1).1 < (r.leafAligned ops d).1.exprs.length)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node)
    (hpre : r.wlpPre d ≠ [] → ∃ k, (r.wlpTrackPre ops cT dT d F).exprs[r.wlpPreNode ops cT dT d]? =
      some (.rotate (Record.faceContent r (r.wlpBeyondIdx d)) k) ∧
        (r.leafAligned ops d).1.exprs.length + 7 < r.wlpPreNode ops cT dT d) :
    ∀ {N : ℕ}, N ≤ (r.leafAligned ops d).1.program.length →
      Record.OldOccs Cat K N (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, hw0, hw1, hpD, hpM⟩ := emitR_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitR_program_nodes ops cT hm ha hEF
  have hpMl := hpM
  have hpDl := hpD
  have hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F) := ⟨hWL _, hOW _, W.typed, W.covered⟩
  have hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward := by
    have h := hS'.exprBackward
    unfold Record.ExprsBackward at h ⊢
    simp only [he]; exact h
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hCl : (runTgt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d))) 0).length =
      (Record.readingSlots Cat (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d)).length := by
    obtain ⟨t, ht, hw⟩ := W.words _ hfi
    exact length_runTgt_of_words (hWL _) (hOW _) W.typed W.covered ht hw
  have hocc := fun kH kG back fwd bBack bFwd NewM NewC X =>
    Record.wlpTrackEmit_occ_someR (back := back) (fwd := fwd) (bBack := bBack) (bFwd := bFwd) (NewM := NewM)
      (NewC := NewC) ops cT dT hCat hNew hK hFC hFR hside hm ha hS hS' hFS hF hEF hx hcov hPread hPc hmA kH kG X
  have hcodes := fun (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F)) kH kG hkH hkG =>
    Record.wlpTrackEmit_codes_someR (kH := kH) (kG := kG) ops cT dT htr hside hm ha hF hS hbb hbl hEF hmA hE hB hr
      hrex hkH hkG hJ1 hJ2 hJ3 hJ4 hfree hpre
  have noM := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (le_refl _) hpMl).1
  have noD := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (Nat.le_succ _) hpDl).1
  have hJM : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
      (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program (r.leafAligned ops d).1.program.length) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  set s := r.wlpTrackPre ops cT dT d F with hs
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f := (r.leafAligned ops d).2 with hf
  rw [← he] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [← hp] at hw0 hw1 hpD hpM hocc hnM hnD
  have hBw : Backward s.program := by rw [hp]; exact hS'.backward
  have hwD : s.program.word (s₁.program.length + 1) = WordNode.dualWord (s.program.word s₁.program.length) := by
    rw [hw0, hw1]
  have hj : f.map < s₁.exprs.length + 4 := by omega
  obtain ⟨sJ, tJ, hlJ⟩ := exprLegs_of_typed (K := K) hE.typed (show f.map < s.exprs.length from
    (List.getElem?_eq_some_iff.mp e4).1 |> fun h => by omega)
  obtain ⟨R, hRp, hRe, hRsh, ⟨-, back, fwd, bB, bF, NM, NC, XR⟩, hFS'⟩ := hFA
  have hRp' : R.program = s.program := hRp.trans hp.symm
  have hRe' : R.exprs = s.exprs := hRe.trans he.symm
  have X := XR.toS hRp' hRe' hRsh
  rw [nodeTagged_congr hRp' hRe'] at X
  obtain ⟨hfc, hfr, hff⟩ := Record.wlpTrackPre_fresh ops cT dT r F d
  have hhub' : ∃ T, (r.graph.leafR₂ d, T) ∈ s.vertexTrees ∧ hubSplit T ≠ none := by rw [hvt]; exact hhub
  have X' : FormRunsS Cat K s (Record.nodeTagged Cat K s f.map)
      (Record.nodeTagged Cat K s (Record.faceContent s (r.wlpBigonIdx d))) back fwd bB bF NM NC := by
    rw [hPc]; exact X
  obtain ⟨G, H, oH, oG, HS, M, hTE, O, kH, kG, hkH, hkG, rfl, rfl⟩ := emitSomeR_parts (K := K) hE e0 e1 e2 e3 e4 hj e5 e6 e7 e8 hwD hpD hlJ
    (κ₀ := r.freshKey) (h := r.graph.leafR₂ d)
    (tf := hubAddReadout (some (r.freshKey, dT true m, s₁.program.length + 1)))
    (Q := fun T => hubSplit T ≠ none) hfi (emitHub_crossingsKN _) (emitHub_crossingsKI _)
    (fun T x => emitHub_readouts _ _ _ T x) hhub' hfc hfr hff hCl X'
  have hEm : r.wlpTrackEmit ops cT dT d F = s.swapRec (r.wlpBigonIdx d)
      (⟨r.freshKey, none, s₁.program.length + 1⟩ :: Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)))
      (s₁.exprs.length + 8) (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT true m, s₁.program.length + 1))) := by
    rw [Record.wlpTrackEmit_eq, Record.leafReadout_someR ops cT dT hside hm, Record.wlpEmitNode_someR ops cT hside hm ha]
    congr 1
    unfold Record.wlpEmitReading
    rw [hside, Record.leafReadout_someR ops cT dT hside hm, hPread]
    rfl
  obtain ⟨hfl, hJs, -⟩ := emitSomeR_typing (K := K) hE e0 e1 e2 e3 e4 hj e5 hwD hpD hlJ
  have hl' : R.exprLegs K f.map = some (sJ, tJ) := by rw [exprLegs_congr_sw' hRp' hRe']; exact hlJ
  have S := emitSrcEnds_of hFS' hRp' hRe' hl' (by rw [hJs, hfl, List.length_append])
  obtain ⟨oSh, oOld, oNew, oRead, oNLO, oNLS⟩ := hocc kH kG back fwd bB bF NM NC X
  rw [hEm] at oSh oNLS hcodes
  have hG₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program (s₁.exprs.length + 7) 0) kG []
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))) (Cat.flatAddr s.program q) B :=
    fun q hq => wrapOcc_noOccAt hBw hFR hq _ kG [] _ (by simp) (vac_flatW_listed _)
  have hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program s₁.exprs.length 0) kH
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))) (Cat.flatAddr s.program q) B :=
    fun q hq => wrapOcc_noOccAt hBw hFR hq _ kH _ _ (vac_flatW_listed _) (vac_flatW_listed _)
  intro N hN
  rw [hEm]
  exact HS.oldOccs
    (fun q hq p x hx => emitRE_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD X' hG₀ hH₀ q (by omega) (by omega) (by omega) p x hx)
    (fun q hq b => (emit_noReach_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD (by omega) (by omega) (by omega) b).2)

theorem Record.wlpTrackEmit_oldOccs_noneL (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record} {d m : ℕ}
    (hside : r.hubSide d = false)
    (hm : (r.leafAligned ops d).2.sideWire false = some m) (ha : (r.leafAligned ops d).2.sideWire true = none)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (W : Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F))
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hFA : ∃ R, R.program = F.program ∧ R.exprs = F.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hJ1 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      e.2.1 = e'.2.1 → e = e')
    (hJ2 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)),
      e.2.1 ≠ e'.2.1)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node) :
    ∀ {N : ℕ}, N ≤ (r.leafAligned ops d).1.program.length →
      Record.OldOccs Cat K N (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hw0, hw1, hpD, hpM⟩ := emitNL_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitN_program_nodes ops cT false hm ha hEF
  have hpMl := hpM
  have hpDl := hpD
  have hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F) := ⟨hWL _, hOW _, W.typed, W.covered⟩
  have hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward := by
    have h := hS'.exprBackward
    unfold Record.ExprsBackward at h ⊢
    simp only [he]; exact h
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hCl : (runTgt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d))) 0).length =
      (Record.readingSlots Cat (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d)).length := by
    obtain ⟨t, ht, hw⟩ := W.words _ hfi
    exact length_runTgt_of_words (hWL _) (hOW _) W.typed W.covered ht hw
  have hocc := fun kU back fwd bBack bFwd NewM NewC X =>
    Record.wlpTrackEmit_occ_noneL (back := back) (fwd := fwd) (bBack := bBack) (bFwd := bFwd) (NewM := NewM)
      (NewC := NewC) ops cT dT hCat hNew hK hFC hFR hside hm ha hS hS' hFS hF hEF hx hcov hPread hPc hmA kU X
  have hcodes := fun (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F)) =>
    Record.wlpTrackEmit_codes_noneL ops cT dT hside hm ha hF hbb hbl hEF hmA hE hr hJ1 hJ2 hJ3 hfree
  have noM := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (le_refl _) hpMl).1
  have noD := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (Nat.le_succ _) hpDl).1
  have hJM : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
      (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program (r.leafAligned ops d).1.program.length) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  set s := r.wlpTrackPre ops cT dT d F with hs
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f := (r.leafAligned ops d).2 with hf
  rw [← he] at e0 e1 e2 e3 e4 e5 e6
  rw [← hp] at hw0 hw1 hpD hpM hocc hnM hnD
  have hBw : Backward s.program := by rw [hp]; exact hS'.backward
  have hwD : s.program.word (s₁.program.length + 1) = WordNode.dualWord (s.program.word s₁.program.length) := by
    rw [hw0, hw1]
  have hj : f.map < s₁.exprs.length + 2 := by omega
  obtain ⟨sJ, tJ, hlJ⟩ := exprLegs_of_typed (K := K) hE.typed (show f.map < s.exprs.length from
    (List.getElem?_eq_some_iff.mp e2).1 |> fun h => by omega)
  obtain ⟨R, hRp, hRe, hRsh, ⟨-, back, fwd, bB, bF, NM, NC, XR⟩, hFS'⟩ := hFA
  have hRp' : R.program = s.program := hRp.trans hp.symm
  have hRe' : R.exprs = s.exprs := hRe.trans he.symm
  have X := XR.toS hRp' hRe' hRsh
  rw [nodeTagged_congr hRp' hRe'] at X
  obtain ⟨hfc, hfr, hff⟩ := Record.wlpTrackPre_fresh ops cT dT r F d
  have hhub' : ∃ T, (r.graph.leafR₂ d, T) ∈ s.vertexTrees ∧ hubSplit T ≠ none := by rw [hvt]; exact hhub
  have X' : FormRunsS Cat K s (Record.nodeTagged Cat K s f.map)
      (Record.nodeTagged Cat K s (Record.faceContent s (r.wlpBigonIdx d))) back fwd bB bF NM NC := by
    rw [hPc]; exact X
  obtain ⟨Ue, HS, M, hTE, O, kU, hkU, rfl⟩ := emitNoneL_parts (K := K) hE e0 e1 e2 hj e3 e4 e5 e6 hwD hpM hpD hlJ
    (κ₀ := r.freshKey) (h := r.graph.leafR₂ d)
    (tf := hubAddReadout (some (r.freshKey, dT false m, s₁.program.length + 1)))
    (Q := fun T => hubSplit T ≠ none) hfi (emitHub_crossingsKN _) (emitHub_crossingsKI _)
    (fun T x => emitHub_readouts _ _ _ T x) hhub' hfc hfr hff hCl X' (fun _ => .side r.freshKey 0 0)
  have hEm : r.wlpTrackEmit ops cT dT d F = s.swapRec (r.wlpBigonIdx d)
      (Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)) ++ [⟨r.freshKey, none, s₁.program.length + 1⟩])
      (s₁.exprs.length + 6) (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT false m, s₁.program.length + 1))) := by
    rw [Record.wlpTrackEmit_eq, Record.leafReadout_noneL ops cT dT hside hm, Record.wlpEmitNode_noneL ops cT hside hm ha]
    congr 1
    unfold Record.wlpEmitReading
    rw [hside, Record.leafReadout_noneL ops cT dT hside hm, hPread]
    rfl
  obtain ⟨hfl, hJs, -, -⟩ := emitNoneL_typing (K := K) hE e0 e1 e2 hj e3 hwD hpM hpD hlJ
  have hl' : R.exprLegs K f.map = some (sJ, tJ) := by rw [exprLegs_congr_emit hRp' hRe']; exact hlJ
  have S := emitSrcEnds_of hFS' hRp' hRe' hl' (by rw [hJs, hfl])
  obtain ⟨oSh, oOld, oNew, oRead, oNLO, oNLS⟩ := hocc kU back fwd bB bF NM NC X
  rw [hEm] at oSh oNLS hcodes
  have hU : ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program (s₁.exprs.length + 5) 0) kU [] [])
      (Cat.flatAddr s.program s₁.program.length) B :=
    wrapOcc_noOccAt hBw hFR hpM _ kU [] [] (by simp) (by simp)
  intro N hN
  rw [hEm]
  exact HS.oldOccs
    (fun q hq p x hx => emitNLE_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD X' (fun q hq => wrapOcc_noOccAt hBw hFR hq _ kU [] [] (by simp) (by simp)) q (by omega) (by omega) (by omega) p x hx)
    (fun q hq b => (emit_noReach_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD (by omega) (by omega) (by omega) b).2)

theorem Record.wlpTrackEmit_oldOccs_noneR (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record} {d m : ℕ}
    (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = none)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (W : Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F))
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hFA : ∃ R, R.program = F.program ∧ R.exprs = F.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hJ1 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      e.2.1 = e'.2.1 → e = e')
    (hJ2 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)),
      e.2.1 ≠ e'.2.1)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node) :
    ∀ {N : ℕ}, N ≤ (r.leafAligned ops d).1.program.length →
      Record.OldOccs Cat K N (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hw0, hw1, hpD, hpM⟩ := emitNR_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitN_program_nodes ops cT true hm ha hEF
  have hpMl := hpM
  have hpDl := hpD
  have hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F) := ⟨hWL _, hOW _, W.typed, W.covered⟩
  have hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward := by
    have h := hS'.exprBackward
    unfold Record.ExprsBackward at h ⊢
    simp only [he]; exact h
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hCl : (runTgt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d))) 0).length =
      (Record.readingSlots Cat (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d)).length := by
    obtain ⟨t, ht, hw⟩ := W.words _ hfi
    exact length_runTgt_of_words (hWL _) (hOW _) W.typed W.covered ht hw
  have hocc := fun kU back fwd bBack bFwd NewM NewC X =>
    Record.wlpTrackEmit_occ_noneR (back := back) (fwd := fwd) (bBack := bBack) (bFwd := bFwd) (NewM := NewM)
      (NewC := NewC) ops cT dT hCat hNew hK hFC hFR hside hm ha hS hS' hFS hF hEF hx hcov hPread hPc hmA kU X
  have hcodes := fun (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F)) =>
    Record.wlpTrackEmit_codes_noneR ops cT dT hside hm ha hF hbb hbl hEF hmA hE hr hJ1 hJ2 hJ3 hfree
  have noM := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (le_refl _) hpMl).1
  have noD := (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc
    (Nat.le_succ _) hpDl).1
  have hJM : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
      (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program (r.leafAligned ops d).1.program.length) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  set s := r.wlpTrackPre ops cT dT d F with hs
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f := (r.leafAligned ops d).2 with hf
  rw [← he] at e0 e1 e2 e3 e4 e5 e6
  rw [← hp] at hw0 hw1 hpD hpM hocc hnM hnD
  have hBw : Backward s.program := by rw [hp]; exact hS'.backward
  have hwD : s.program.word (s₁.program.length + 1) = WordNode.dualWord (s.program.word s₁.program.length) := by
    rw [hw0, hw1]
  have hj : f.map < s₁.exprs.length + 2 := by omega
  obtain ⟨sJ, tJ, hlJ⟩ := exprLegs_of_typed (K := K) hE.typed (show f.map < s.exprs.length from
    (List.getElem?_eq_some_iff.mp e2).1 |> fun h => by omega)
  obtain ⟨R, hRp, hRe, hRsh, ⟨-, back, fwd, bB, bF, NM, NC, XR⟩, hFS'⟩ := hFA
  have hRp' : R.program = s.program := hRp.trans hp.symm
  have hRe' : R.exprs = s.exprs := hRe.trans he.symm
  have X := XR.toS hRp' hRe' hRsh
  rw [nodeTagged_congr hRp' hRe'] at X
  obtain ⟨hfc, hfr, hff⟩ := Record.wlpTrackPre_fresh ops cT dT r F d
  have hhub' : ∃ T, (r.graph.leafR₂ d, T) ∈ s.vertexTrees ∧ hubSplit T ≠ none := by rw [hvt]; exact hhub
  have X' : FormRunsS Cat K s (Record.nodeTagged Cat K s f.map)
      (Record.nodeTagged Cat K s (Record.faceContent s (r.wlpBigonIdx d))) back fwd bB bF NM NC := by
    rw [hPc]; exact X
  obtain ⟨Ue, HS, M, hTE, O, kU, hkU, rfl⟩ := emitNoneR_parts (K := K) hE e0 e1 e2 hj e3 e4 e5 e6 hwD hpD hlJ
    (κ₀ := r.freshKey) (h := r.graph.leafR₂ d)
    (tf := hubAddReadout (some (r.freshKey, dT true m, s₁.program.length + 1)))
    (Q := fun T => hubSplit T ≠ none) hfi (emitHub_crossingsKN _) (emitHub_crossingsKI _)
    (fun T x => emitHub_readouts _ _ _ T x) hhub' hfc hfr hff hCl X' (fun _ => .side r.freshKey 0 0)
  have hEm : r.wlpTrackEmit ops cT dT d F = s.swapRec (r.wlpBigonIdx d)
      (⟨r.freshKey, none, s₁.program.length + 1⟩ :: Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)))
      (s₁.exprs.length + 6) (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT true m, s₁.program.length + 1))) := by
    rw [Record.wlpTrackEmit_eq, Record.leafReadout_noneR ops cT dT hside hm, Record.wlpEmitNode_noneR ops cT hside hm ha]
    congr 1
    unfold Record.wlpEmitReading
    rw [hside, Record.leafReadout_noneR ops cT dT hside hm, hPread]
    rfl
  obtain ⟨hfl, hJs, -⟩ := emitNoneR_typing (K := K) hE e0 e1 e2 hj e3 hwD hpD hlJ
  have hl' : R.exprLegs K f.map = some (sJ, tJ) := by rw [exprLegs_congr_emit hRp' hRe']; exact hlJ
  have S := emitSrcEnds_of hFS' hRp' hRe' hl' (by rw [hJs, hfl])
  obtain ⟨oSh, oOld, oNew, oRead, oNLO, oNLS⟩ := hocc kU back fwd bB bF NM NC X
  rw [hEm] at oSh oNLS hcodes
  have hU : ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program (s₁.exprs.length + 5) 0) kU [] [])
      (Cat.flatAddr s.program s₁.program.length) B :=
    wrapOcc_noOccAt hBw hFR hpM _ kU [] [] (by simp) (by simp)
  intro N hN
  rw [hEm]
  exact HS.oldOccs
    (fun q hq p x hx => emitNRE_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD X' (fun q hq => wrapOcc_noOccAt hBw hFR hq _ kU [] [] (by simp) (by simp)) q (by omega) (by omega) (by omega) p x hx)
    (fun q hq b => (emit_noReach_occ_any hFR hBw ⟨_, _, hnM⟩ hnD hpD (by omega) (by omega) (by omega) b).2)

end Emit

section Dispatch

variable {Kt : OpenKit} {letters : List ℕ}

theorem Record.wlpTrackEmit_oldOccs
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFl : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) (hFR : Cat.FlatReach)
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r') :
    ∀ {N : ℕ}, N ≤ (r.leafAligned ops d).1.program.length →
      Record.OldOccs Cat K N (r.wlpTrackPre ops cT dT d r') (r.wlpTrackEmit ops cT dT d r') := by
  intro N hN
  obtain ⟨-, WP, -, hPr, hPc, -, hmA, hhub, -, hFA, hxR, -, -, -⟩ :=
    Record.wlpTrackEmit_facts ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ H hP hFC hcov'
  obtain ⟨hp, he, -, -, -⟩ := Record.wlpTrackPre_basics ops cT dT r r' d
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  have hx2 : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' :=
    (leafRun_wlpExt ops cT r d).trans hxR
  have hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 r' :=
    wlpStepDead_wlpExt_pre ops (leafEmission ops cT dT) H.step
  have hFA' : ∃ R, R.program = r'.program ∧ R.exprs = r'.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map := by
    obtain ⟨R, h1, h2, h3, h4, h5⟩ := hFA
    exact ⟨R, h1.trans hp, h2.trans he, h3, h4, h5⟩
  obtain ⟨hJ1, hJ2, hJ3, hJ4⟩ := Record.leafAligned_codes ops cT dT htr hCat hNew hK hinj hWL hOW hSp hrot hnil happ
    H hP hcov' hp he
  have hfree := Record.wlp_contents_free H.stage.contentsFree hF
  have hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d := hF.bigon_ne_beyond.symm
  have hbl' : r.wlpBeyondIdx d < r.faces.length := hF.beyond_lt
  have hrex : r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length := (leafAligned_wlpExt ops r d).exprs_length_le
  have hbe : (r.wlpFormBeyond d).node = Record.faceContent r (r.wlpBeyondIdx d) := by
    rw [Record.wlpFormBeyond_node]; unfold Record.faceContent; rw [hF.beyond_eq]
  have hlr := (leafRun_wlpExt_r ops cT r d).exprs_length_le
  have hpre : ∀ side, r.hubSide d = side → ∀ k, (emitStep ops cT side (r.leafAligned ops d).1
      (r.leafAligned ops d).2).1.exprs.length = (r.leafAligned ops d).1.exprs.length + k →
      r.wlpPre d ≠ [] → ∃ c, (r.wlpTrackPre ops cT dT d r').exprs[r.wlpPreNode ops cT dT d]? =
        some (.rotate (Record.faceContent r (r.wlpBeyondIdx d)) c) ∧
        (r.leafAligned ops d).1.exprs.length + k + 3 < r.wlpPreNode ops cT dT d := by
    intro side hsd k hk hne
    have hA := leafRun_wlpExt ops cT r d
    rw [hsd] at hA
    obtain ⟨c, hc, hle⟩ := Record.wlpPreNode_facts ops cT dT hx hne hbe hA hlr
    rw [hk] at hle
    exact ⟨c, by rw [he]; exact hc, by omega⟩
  cases hsd : r.hubSide d with
  | false =>
    have hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' := by
      rw [hsd] at hx2; exact hx2
    cases hmw : (r.leafAligned ops d).2.sideWire false with
    | none => exact Record.SameDiagram.oldOccs (Record.wlpTrackEmit_same_none ops cT dT (by rw [hsd]; exact hmw) hF hPr hPc)
    | some m =>
      cases haw : (r.leafAligned ops d).2.sideWire true with
      | some a =>
        have hpre' := hpre false hsd 9 (emitStep_exprs_length_some ops cT hmw haw)
        apply Record.wlpTrackEmit_oldOccs_someL ops cT dT htr hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hrex hJ1 hJ2 hJ3 hJ4 hfree
          (fun hne => let ⟨c, h1, h2⟩ := hpre' hne; ⟨c, h1, by omega⟩)
        exact hN
      | none =>
        apply Record.wlpTrackEmit_oldOccs_noneL ops cT dT hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hJ1 hJ2 hJ3 hfree
        exact hN
  | true =>
    have hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' := by
      rw [hsd] at hx2; exact hx2
    cases hmw : (r.leafAligned ops d).2.sideWire true with
    | none => exact Record.SameDiagram.oldOccs (Record.wlpTrackEmit_same_none ops cT dT (by rw [hsd]; exact hmw) hF hPr hPc)
    | some m =>
      cases haw : (r.leafAligned ops d).2.sideWire false with
      | some a =>
        have hpre' := hpre true hsd 9 (emitStep_exprs_length_some ops cT hmw haw)
        apply Record.wlpTrackEmit_oldOccs_someR ops cT dT htr hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hrex hJ1 hJ2 hJ3 hJ4 hfree
          (fun hne => let ⟨c, h1, h2⟩ := hpre' hne; ⟨c, h1, by omega⟩)
        exact hN
      | none =>
        apply Record.wlpTrackEmit_oldOccs_noneR ops cT dT hCat hNew hK hFl hFR hWL hOW hsd hmw haw H.stage
          H.stage' H.sound hF hEF hx hcov' WP hPr hPc hhub hFA' hmA hbb hbl' hJ1 hJ2 hJ3 hfree

        exact hN
end Dispatch

end SymPlGH.Paper.Section14Record
