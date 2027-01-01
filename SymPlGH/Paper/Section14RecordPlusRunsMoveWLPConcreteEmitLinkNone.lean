module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccLinks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChainsNone
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkNoneL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink

/-!
# The emission links without another wire (Lemma 14.11, Lemma 14.40)

With the exposed wire `m` on the side of the hub and no wire on the other side of the aligned form, the record
`Record.wlpTrackEmit` transfers the runs of `Record.wlpTrackPre` (`Record.wlpTrackEmit_link_noneL`,
`Record.wlpTrackEmit_link_noneR`): the content of the bigon is replaced through the aligned map behind the unit, and
the readout of (B2) is read beside the aligned reading and attached to the tree of the hub. The created runs have
distinct codes (`Record.wlpTrackEmit_codes_noneL`, `Record.wlpTrackEmit_codes_noneR`), their chains
(`Record.SwapContent.chains_emitNL`, `Record.SwapContent.chains_emitNR`), the occurrences of the old letter nodes
going back to the aligned content and those of the letter of `m` on created letters only
(`Record.wlpTrackEmit_occ_noneL`, `Record.wlpTrackEmit_occ_noneR`), two of which on one run stand at one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section LinkNone

variable {Kt' : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The emission link on the left side of the hub without another wire** (see the head of the file). -/
theorem Record.wlpTrackEmit_link_noneL (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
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
    Record.RunLink Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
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
  have hpM' : ∃ c o, s.program.getD s₁.program.length .empty = .letter c o := ⟨_, _, hnM⟩
  have hmw : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program s₁.program.length)).length =
      (Cat.flatW (s.program.word s₁.program.length)).length := by
    rw [Cat.word_flatAddr _ _ hpM]; rfl
  rw [hEm]
  refine Record.RunLink.transferN (fun hr => ⟨_, _, _, _, _, _,
    HS.runTransferN_rest (NewLeaf := fun q => q = s₁.program.length) M X' O S hTE
      ⟨hcodes hr, ?_, oSh, ?_, oNew, oRead, oNLO, oNLS⟩
      (HS.emitNL_newLeafWires M O S hTE hFC hBw hnD hpD hU hJM noM hmw hJs)⟩)
  · exact HS.chains_emitNL X' hr.chains oSh hFC hFR hBw hpM' hnD (Nat.lt_succ_self _) hpD ⟨_, kU, rfl⟩ noM noD
      (by rw [hJs]; simp only [portWordAt, Bool.false_eq_true, ite_false]; exact hmw.symm)
  · rw [hPc]; exact oOld

/-- **The emission link on the right side of the hub without another wire** (see the head of the file). -/
theorem Record.wlpTrackEmit_link_noneR (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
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
    Record.RunLink Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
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
  have hpM' : ∃ c o, s.program.getD s₁.program.length .empty = .letter c o := ⟨_, _, hnM⟩
  have hmw : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program s₁.program.length)).length =
      (Cat.flatW (s.program.word s₁.program.length)).length := by
    rw [Cat.word_flatAddr _ _ hpM]; rfl
  rw [hEm]
  refine Record.RunLink.transferN (fun hr => ⟨_, _, _, _, _, _,
    HS.runTransferN_rest (NewLeaf := fun q => q = s₁.program.length) M X' O S hTE
      ⟨hcodes hr, ?_, oSh, ?_, oNew, oRead, oNLO, oNLS⟩
      (HS.emitNR_newLeafWires M O S hTE hFC hBw hnD hpD hU hJM noM hmw hJs)⟩)
  · exact HS.chains_emitNR X' hr.chains oSh hFC hFR hBw hpM' hnD (Nat.lt_succ_self _) hpD ⟨_, kU, rfl⟩ noM noD
  · rw [hPc]; exact oOld

end LinkNone

end SymPlGH.Paper.Section14Record
