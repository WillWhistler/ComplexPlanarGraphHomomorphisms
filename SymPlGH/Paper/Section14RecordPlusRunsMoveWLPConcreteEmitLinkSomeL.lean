module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChainsEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodesL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTree

/-!
# The emission link on the left side of the hub with another wire (Lemma 14.11, Lemma 14.40)

On the left side of the hub, with the exposed wire `m` on the left of the aligned form and the other wire `a` on its
right, the record `Record.wlpTrackEmit` transfers the runs of `Record.wlpTrackPre`
(`Record.wlpTrackEmit_runLink_someL`): the content of the bigon is replaced through the aligned map, the readout of
(B2) is read after the aligned reading and attached to the tree of the hub. The created runs have distinct codes
(`Record.wlpTrackEmit_codes_someL`), their chains (`Record.SwapContent.chains_emit`), the occurrences of the old
letter nodes going back to the aligned content and those of the letter of `m` on created letters only
(`Record.wlpTrackEmit_occ_someL`), two of which on one run stand at one letter
(`Record.SwapContent.emitL_newLeafWires`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section LinkSomeL

variable {Kt' : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The emission link on the left side of the hub with another wire** (see the head of the file). -/
theorem Record.wlpTrackEmit_runLink_someL (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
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
    Record.RunLink Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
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
  have hpM' : ∃ c o, s.program.getD s₁.program.length .empty = .letter c o := ⟨_, _, hnM⟩
  have hmw : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program s₁.program.length)).length =
      (Cat.flatW (s.program.word s₁.program.length)).length := by
    have h := hc
    simp only [portWordAt, Bool.false_eq_true, ite_false] at h
    exact h
  have hHt := (wrapOcc_lengths (Cat := Cat) (ws := s.program) s₁.exprs.length 0 kH
    (Cat.flatW (legWord s.program [s₁.program.length + 2])) (Cat.flatW (legWord s.program [s₁.program.length + 2]))
    (vac_flatW_listed _) (vac_flatW_listed _) 0).2
  rw [hEm]
  refine Record.RunLink.transferN (fun hr => ⟨_, _, _, _, _, _,
    HS.runTransferN_rest (NewLeaf := fun q => q = s₁.program.length) M X' O S hTE
      ⟨hcodes hr kH kG (by rw [← hp]; exact hkH) (by rw [← hp]; exact hkG), ?_, oSh, ?_, oNew, oRead, oNLO, oNLS⟩
      (HS.emitL_newLeafWires M O S hTE hFC hBw hnD hpD (hG₀ _ hpM) (hH₀ _ hpM) hJM noM hmw hJs)⟩)
  · exact HS.chains_emit X' (B₀ := Cat.wrapOcc s.program (Cat.legTag s.program (s₁.exprs.length + 7) 0) kG []
        (Cat.flatW (legWord s.program [s₁.program.length + 2])))
      (H₀ := Cat.wrapOcc s.program (Cat.legTag s.program s₁.exprs.length 0) kH
        (Cat.flatW (legWord s.program [s₁.program.length + 2]))
        (Cat.flatW (legWord s.program [s₁.program.length + 2])))
      (pM := s₁.program.length) (by simp only [emitE, emitLE, Bool.false_eq_true, ite_false])
      (by simp only [emitOJ, Bool.false_eq_true, ite_false]; omega) hr.chains oSh hFC hFR hBw hpM' hnD
      (Nat.lt_succ_self _) hpD hG₀ hH₀ noM noD (fun _ => by rw [hJs, hHt, hc])
  · rw [hPc]; exact oOld

end LinkSomeL

end SymPlGH.Paper.Section14Record
