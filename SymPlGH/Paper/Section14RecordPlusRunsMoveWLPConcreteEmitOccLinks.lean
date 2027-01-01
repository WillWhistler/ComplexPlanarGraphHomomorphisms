module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccShapes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkNoneR

/-!
# The occurrences of the emitted vector in the other three shapes (Lemma 14.11, Lemma 14.40)

On the right side of the hub with another wire (`emitRE`), and on either side without another wire (`emitNLE`,
`emitNRE`), the record with the emitted vector before its last rotation (`Record.wlpTrackEmit`) has, against the
record before the emission (`Record.wlpTrackPre`), the shared leaves of the record before, the occurrences of the old
letter nodes inside the aligned map going back to the aligned content, the occurrences of the letter `pM` of the
exposed wire on created letters only, no old letter node in the port of its dual `pD`, no occurrence of `pM` before,
and `pM` no shared leaf (`Record.wlpTrackEmit_occ_someR`, `Record.wlpTrackEmit_occ_noneL`,
`Record.wlpTrackEmit_occ_noneR`), as on the left side with another wire (`Record.wlpTrackEmit_occ_someL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Links

variable {Kt' : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The program nodes of the emission on the right side with another wire**: the letter of the exposed wire and
its dual. -/
theorem emitR_program_nodes {s : Record} {f : BVForm} {m a : ℕ} {F : Record}
    (hm : f.sideWire true = some m) (ha : f.sideWire false = some a)
    (hEF : WlpExt (emitStep ops cT true s f).1 F) :
    F.program.getD s.program.length .empty = .letter (K.wire m).1 (K.wire m).2 ∧
      F.program.getD (s.program.length + 1) .empty = .dual s.program.length := by
  obtain ⟨⟨mp, hmp⟩, -⟩ := hEF
  have hst : (emitStep ops cT true s f).1.program = s.program ++ emitWords K s.program.length m (some a) := by
    unfold emitStep; rw [hm, show f.sideWire (!true) = some a from ha]
    exact Record.pushExprs_program' _ _
  rw [hst] at hmp
  have hl := emitWords_length K s.program.length m (some a)
  rw [hmp, List.append_assoc]
  constructor
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; simp [emitWords]
  · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]; simp [emitWords]

/-- **The occurrence facts of the emission on the right side of the hub with another wire**: the shared leaves, the occurrences of the old letter
nodes and of `pM`, the port of `pD`, and `pM` occurring nowhere before and no shared leaf. -/
theorem Record.wlpTrackEmit_occ_someR (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record}
    {d m a : ℕ} (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = some a)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) = r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (kH kG : Fin P.R.signature.coupons) {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop} (X : FormRunsS Cat K (r.wlpTrackPre ops cT dT d F) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) back fwd bBack bFwd NewM NewC) :
    (∀ q, Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q ↔ Record.SharedLeaf K (r.wlpTrackPre ops cT dT d F) q) ∧
    (∀ q p x, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitRE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x →
      ¬ embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 2) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p y ∧
        ExprLinked (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) y (back (unshiftL (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 2) x))) ∧
    (∀ q p x, q = (r.leafAligned ops d).1.program.length → OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitRE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x → embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 2) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x) ∧
    (∀ q, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program ((r.leafAligned ops d).1.program.length + 1), false)) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ∀ p x, ¬ Record.WOcc Cat K (r.wlpTrackPre ops cT dT d F) q p x) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ¬ Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, hw0, hw1, hpDl, hpMl⟩ := emitR_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitR_program_nodes ops cT hm ha hEF
  set s := (r.wlpTrackPre ops cT dT d F) with hs
  set L := (r.leafAligned ops d).1.program.length with hL
  set n := (r.leafAligned ops d).1.exprs.length with hn
  have hB : Backward s.program := by rw [hp]; exact hS'.backward
  have hpM : ∃ c o, s.program.getD L .empty = .letter c o := ⟨_, _, by rw [hp]; exact hnM⟩
  have hpD : s.program.getD (L + 1) .empty = .dual L := by rw [hp]; exact hnD
  have hDl : L + 1 < s.program.length := by rw [hp]; exact hpDl
  have hG : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.flatAddr s.program q) B := by
    intro q hq
    rw [hp] at hq ⊢
    exact wrapOcc_noOccAt (by rw [← hp]; exact hB) hFR hq _ kG [] _ (by simp) (vac_flatW_listed _)
  have hH : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.flatAddr s.program q) B := by
    intro q hq
    rw [hp] at hq ⊢
    exact wrapOcc_noOccAt (by rw [← hp]; exact hB) hFR hq _ kH _ _ (vac_flatW_listed _) (vac_flatW_listed _)
  have hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program L) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  have M0 := ((exprEmbed_self (W := (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)) (J := (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map))).tensorR
    (CExpr.identity (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false))).compR (CExpr.tensor (CExpr.cup (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])))) |>.compR (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])))
  have hoJ' : leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + (leafCount (CExpr.tensor (CExpr.cup (S := P.R.signature) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])))) + (leafCount (CExpr.identity (S := P.R.signature) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) + 0)) = (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 2) := by simp only [leafCount]; omega
  rw [hoJ'] at M0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the shared leaves
    have hro := Record.leafReadout_someR ops cT dT hside hm
    have hfi : r.wlpBigonIdx d < s.faces.length := by
      rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
    have hR : r.wlpEmitReading ops cT dT d = ⟨r.freshKey, none, L + 1⟩ :: r.wlpAlignedReading d := by
      unfold Record.wlpEmitReading; rw [hside, hro]; rfl
    have hEm : (r.wlpTrackEmit ops cT dT d F) = s.swapRec (r.wlpBigonIdx d) (r.wlpEmitReading ops cT dT d) (r.wlpEmitNode ops cT d)
        (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT true m, L + 1))) := by
      rw [Record.wlpTrackEmit_eq, hro]
    rw [hEm]
    refine Record.swapRec_shared (κ₀ := r.freshKey) (pD := L + 1) (Q := fun T => hubSplit T ≠ none) hfi
      (fun it hit => ?_) (fun it hit => ?_) (emitHub_crossingsKN _) (fun T x => emitHub_readouts _ _ _ T x)
      ⟨.ident (L + 1), ?_, by simp [ENode.portRoots]⟩
    · rw [hR] at hit
      rw [List.mem_cons] at hit
      rcases hit with rfl | h1
      · exact .inr rfl
      · exact .inl (by rw [hPread]; exact h1)
    · rw [hR]; rw [hPread] at hit; exact List.mem_cons_of_mem _ hit
    · rw [he]; exact List.mem_of_getElem? e3
  · -- the old letter nodes
    intro q p x hq hqM hx
    have hfa : Cat.flatAddr F.program = Cat.flatAddr s.program := by rw [hp]
    rw [hfa] at hx
    exact emitOcc_old (pM := L) (emitRE_occCases (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program (L + 1))) (.inr rfl) X hFR hB hpM hpD hDl hG hH q p x hq hqM hx
  · -- the new leaf
    exact emit_occNew M0 hJ
  · -- the port of the dual
    exact emit_readOcc hFR hB hpM hpD hDl
  · -- no occurrence of `pM` before
    rintro q rfl
    exact (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc (le_refl _)
      hpMl).1
  · -- `pM` is no shared leaf
    rintro q rfl
    refine not_sharedLeaf_of_portRoot (r := (r.wlpTrackEmit ops cT dT d F)) (p := L + 1) ⟨.ident (L + 1), ?_, by simp [ENode.portRoots]⟩
      (.dual (by show s.program.getD (L + 1) .empty = _; exact hpD) (.refl _))
    show _ ∈ s.exprs
    rw [he]; exact List.mem_of_getElem? e3

/-- **The occurrence facts of the emission on the left side of the hub without another wire**: the shared leaves, the occurrences of the old letter
nodes and of `pM`, the port of `pD`, and `pM` occurring nowhere before and no shared leaf. -/
theorem Record.wlpTrackEmit_occ_noneL (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record}
    {d m : ℕ} (hside : r.hubSide d = false)
    (hm : (r.leafAligned ops d).2.sideWire false = some m) (ha : (r.leafAligned ops d).2.sideWire true = none)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) = r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (kU : Fin P.R.signature.coupons) {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop} (X : FormRunsS Cat K (r.wlpTrackPre ops cT dT d F) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) back fwd bBack bFwd NewM NewC) :
    (∀ q, Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q ↔ Record.SharedLeaf K (r.wlpTrackPre ops cT dT d F) q) ∧
    (∀ q p x, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitNLE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length, false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x →
      ¬ embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 1) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p y ∧
        ExprLinked (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) y (back (unshiftL (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 1) x))) ∧
    (∀ q p x, q = (r.leafAligned ops d).1.program.length → OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitNLE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length, false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x → embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 1) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x) ∧
    (∀ q, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program ((r.leafAligned ops d).1.program.length + 1), false)) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ∀ p x, ¬ Record.WOcc Cat K (r.wlpTrackPre ops cT dT d F) q p x) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ¬ Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hw0, hw1, hpDl, hpMl⟩ := emitNL_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitN_program_nodes ops cT false hm ha hEF
  set s := (r.wlpTrackPre ops cT dT d F) with hs
  set L := (r.leafAligned ops d).1.program.length with hL
  set n := (r.leafAligned ops d).1.exprs.length with hn
  have hB : Backward s.program := by rw [hp]; exact hS'.backward
  have hpM : ∃ c o, s.program.getD L .empty = .letter c o := ⟨_, _, by rw [hp]; exact hnM⟩
  have hpD : s.program.getD (L + 1) .empty = .dual L := by rw [hp]; exact hnD
  have hDl : L + 1 < s.program.length := by rw [hp]; exact hpDl
  have hU : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Cat.flatAddr s.program q) B := by
    intro q hq
    rw [hp] at hq ⊢
    exact wrapOcc_noOccAt (by rw [← hp]; exact hB) hFR hq _ kU [] [] (by simp) (by simp)
  have hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program L) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  have M0 := ((exprEmbed_self (W := (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)) (J := (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map))).tensorL
    (CExpr.identity (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false))).compR (CExpr.cup (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length, false)) |>.compR (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] [])
  have hoJ' : leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + (leafCount (CExpr.cup (S := P.R.signature) (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length, false)) + 0) = (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 1) := by simp only [leafCount]
  rw [hoJ'] at M0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the shared leaves
    have hro := Record.leafReadout_noneL ops cT dT hside hm
    have hfi : r.wlpBigonIdx d < s.faces.length := by
      rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
    have hR : r.wlpEmitReading ops cT dT d = r.wlpAlignedReading d ++ [⟨r.freshKey, none, L + 1⟩] := by
      unfold Record.wlpEmitReading; rw [hside, hro]; rfl
    have hEm : (r.wlpTrackEmit ops cT dT d F) = s.swapRec (r.wlpBigonIdx d) (r.wlpEmitReading ops cT dT d) (r.wlpEmitNode ops cT d)
        (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT false m, L + 1))) := by
      rw [Record.wlpTrackEmit_eq, hro]
    rw [hEm]
    refine Record.swapRec_shared (κ₀ := r.freshKey) (pD := L + 1) (Q := fun T => hubSplit T ≠ none) hfi
      (fun it hit => ?_) (fun it hit => ?_) (emitHub_crossingsKN _) (fun T x => emitHub_readouts _ _ _ T x)
      ⟨.ident (L + 1), ?_, by simp [ENode.portRoots]⟩
    · rw [hR] at hit
      rw [List.mem_append, List.mem_singleton] at hit
      rcases hit with h1 | rfl
      · exact .inl (by rw [hPread]; exact h1)
      · exact .inr rfl
    · rw [hR]; rw [hPread] at hit; exact List.mem_append_left _ hit
    · rw [he]; exact List.mem_of_getElem? e1
  · -- the old letter nodes
    intro q p x hq hqM hx
    have hfa : Cat.flatAddr F.program = Cat.flatAddr s.program := by rw [hp]
    rw [hfa] at hx
    exact emitOcc_old (pM := L) (emitNLE_occCases (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program L, false) (Cat.flatAddr s.program (L + 1), false)) (.inl rfl) X hFR hB hpM hpD hDl hU hU q p x hq hqM hx
  · -- the new leaf
    exact emit_occNew M0 hJ
  · -- the port of the dual
    exact emit_readOcc hFR hB hpM hpD hDl
  · -- no occurrence of `pM` before
    rintro q rfl
    exact (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc (le_refl _)
      hpMl).1
  · -- `pM` is no shared leaf
    rintro q rfl
    refine not_sharedLeaf_of_portRoot (r := (r.wlpTrackEmit ops cT dT d F)) (p := L + 1) ⟨.ident (L + 1), ?_, by simp [ENode.portRoots]⟩
      (.dual (by show s.program.getD (L + 1) .empty = _; exact hpD) (.refl _))
    show _ ∈ s.exprs
    rw [he]; exact List.mem_of_getElem? e1

/-- **The occurrence facts of the emission on the right side of the hub without another wire**: the shared leaves, the occurrences of the old letter
nodes and of `pM`, the port of `pD`, and `pM` occurring nowhere before and no shared leaf. -/
theorem Record.wlpTrackEmit_occ_noneR (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record}
    {d m : ℕ} (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = none)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) = r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (kU : Fin P.R.signature.coupons) {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop} (X : FormRunsS Cat K (r.wlpTrackPre ops cT dT d F) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) back fwd bBack bFwd NewM NewC) :
    (∀ q, Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q ↔ Record.SharedLeaf K (r.wlpTrackPre ops cT dT d F) q) ∧
    (∀ q p x, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitNRE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x →
      ¬ embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 2) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p y ∧
        ExprLinked (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) y (back (unshiftL (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 2) x))) ∧
    (∀ q p x, q = (r.leafAligned ops d).1.program.length → OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitNRE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x → embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 2) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x) ∧
    (∀ q, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program ((r.leafAligned ops d).1.program.length + 1), false)) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ∀ p x, ¬ Record.WOcc Cat K (r.wlpTrackPre ops cT dT d F) q p x) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ¬ Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hw0, hw1, hpDl, hpMl⟩ := emitNR_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitN_program_nodes ops cT true hm ha hEF
  set s := (r.wlpTrackPre ops cT dT d F) with hs
  set L := (r.leafAligned ops d).1.program.length with hL
  set n := (r.leafAligned ops d).1.exprs.length with hn
  have hB : Backward s.program := by rw [hp]; exact hS'.backward
  have hpM : ∃ c o, s.program.getD L .empty = .letter c o := ⟨_, _, by rw [hp]; exact hnM⟩
  have hpD : s.program.getD (L + 1) .empty = .dual L := by rw [hp]; exact hnD
  have hDl : L + 1 < s.program.length := by rw [hp]; exact hpDl
  have hU : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Cat.flatAddr s.program q) B := by
    intro q hq
    rw [hp] at hq ⊢
    exact wrapOcc_noOccAt (by rw [← hp]; exact hB) hFR hq _ kU [] [] (by simp) (by simp)
  have hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program L) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  have M0 := ((exprEmbed_self (W := (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)) (J := (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map))).tensorR
    (CExpr.identity (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false))).compR (CExpr.cup (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) |>.compR (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] [])
  have hoJ' : leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + (leafCount (CExpr.cup (S := P.R.signature) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) + (leafCount (CExpr.identity (S := P.R.signature) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) + 0)) = (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) + 2) := by simp only [leafCount]
  rw [hoJ'] at M0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the shared leaves
    have hro := Record.leafReadout_noneR ops cT dT hside hm
    have hfi : r.wlpBigonIdx d < s.faces.length := by
      rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
    have hR : r.wlpEmitReading ops cT dT d = ⟨r.freshKey, none, L + 1⟩ :: r.wlpAlignedReading d := by
      unfold Record.wlpEmitReading; rw [hside, hro]; rfl
    have hEm : (r.wlpTrackEmit ops cT dT d F) = s.swapRec (r.wlpBigonIdx d) (r.wlpEmitReading ops cT dT d) (r.wlpEmitNode ops cT d)
        (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT true m, L + 1))) := by
      rw [Record.wlpTrackEmit_eq, hro]
    rw [hEm]
    refine Record.swapRec_shared (κ₀ := r.freshKey) (pD := L + 1) (Q := fun T => hubSplit T ≠ none) hfi
      (fun it hit => ?_) (fun it hit => ?_) (emitHub_crossingsKN _) (fun T x => emitHub_readouts _ _ _ T x)
      ⟨.ident (L + 1), ?_, by simp [ENode.portRoots]⟩
    · rw [hR] at hit
      rw [List.mem_cons] at hit
      rcases hit with rfl | h1
      · exact .inr rfl
      · exact .inl (by rw [hPread]; exact h1)
    · rw [hR]; rw [hPread] at hit; exact List.mem_cons_of_mem _ hit
    · rw [he]; exact List.mem_of_getElem? e1
  · -- the old letter nodes
    intro q p x hq hqM hx
    have hfa : Cat.flatAddr F.program = Cat.flatAddr s.program := by rw [hp]
    rw [hfa] at hx
    exact emitOcc_old (pM := L) (emitNRE_occCases (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program (L + 1), false) (Cat.flatAddr s.program (L + 1), false)) (.inr rfl) X hFR hB hpM hpD hDl hU hU q p x hq hqM hx
  · -- the new leaf
    exact emit_occNew M0 hJ
  · -- the port of the dual
    exact emit_readOcc hFR hB hpM hpD hDl
  · -- no occurrence of `pM` before
    rintro q rfl
    exact (Record.wlpTrackPre_absent ops cT dT hCat hNew hK hFC hFR hS hS' hFS hF hEF hx hcov hPc (le_refl _)
      hpMl).1
  · -- `pM` is no shared leaf
    rintro q rfl
    refine not_sharedLeaf_of_portRoot (r := (r.wlpTrackEmit ops cT dT d F)) (p := L + 1) ⟨.ident (L + 1), ?_, by simp [ENode.portRoots]⟩
      (.dual (by show s.program.getD (L + 1) .empty = _; exact hpD) (.refl _))
    show _ ∈ s.exprs
    rw [he]; exact List.mem_of_getElem? e1

end Links

end SymPlGH.Paper.Section14Record
