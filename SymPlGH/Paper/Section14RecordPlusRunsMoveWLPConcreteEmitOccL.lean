module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccAbsent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkL

/-!
# The occurrences of the emitted vector on the left side of the hub (Lemma 14.11, Lemma 14.40)

On the left side of the hub, with the exposed wire `m` on the left of the aligned form and the other wire `a` on its
right, the record with the emitted vector before its last rotation (`Record.wlpTrackEmit`) has, against the record
before the emission (`Record.wlpTrackPre`), the shared leaves of the record before, the occurrences of the old letter
nodes inside the aligned map going back to the aligned content, the occurrences of the letter `pM` of the exposed
wire on created letters only, no old letter node in the port of its dual `pD`, no occurrence of `pM` before, and
`pM` no shared leaf (`Record.wlpTrackEmit_occ_someL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Left

variable {Kt' : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The program nodes of the emission on the left side**: the letter of the exposed wire and its dual. -/
theorem emitL_program_nodes {s : Record} {f : BVForm} {m a : ℕ} {F : Record}
    (hm : f.sideWire false = some m) (ha : f.sideWire true = some a)
    (hEF : WlpExt (emitStep ops cT false s f).1 F) :
    F.program.getD s.program.length .empty = .letter (K.wire m).1 (K.wire m).2 ∧
      F.program.getD (s.program.length + 1) .empty = .dual s.program.length := by
  obtain ⟨⟨mp, hmp⟩, -⟩ := hEF
  have hst : (emitStep ops cT false s f).1.program = s.program ++ emitWords K s.program.length m (some a) := by
    unfold emitStep; rw [hm, show f.sideWire (!false) = some a from ha]
    exact Record.pushExprs_program' _ _
  rw [hst] at hmp
  have hl := emitWords_length K s.program.length m (some a)
  rw [hmp, List.append_assoc]
  constructor
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; simp [emitWords]
  · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]; simp [emitWords]

/-- **The occurrence facts of the emission on the left side of the hub with another wire** (see the head of the
file). -/
theorem Record.wlpTrackEmit_occ_someL (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record}
    {d m a : ℕ} (hside : r.hubSide d = false)
    (hm : (r.leafAligned ops d).2.sideWire false = some m) (ha : (r.leafAligned ops d).2.sideWire true = some a)
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d))
    (hEF : WlpExt (emitStep ops cT false (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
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
      OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitLE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length, false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x →
      ¬ embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 1) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p y ∧
        ExprLinked (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node) y (back (unshiftL (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 1) x))) ∧
    (∀ q p x, q = (r.leafAligned ops d).1.program.length → OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (emitLE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length, false) (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) p x → embNew (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 1) (leafCount (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)) NewM x) ∧
    (∀ q, (∃ c o, (r.wlpTrackPre ops cT dT d F).program.getD q .empty = .letter c o) → ¬ q = (r.leafAligned ops d).1.program.length →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program ((r.leafAligned ops d).1.program.length + 1), false)) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ∀ p x, ¬ Record.WOcc Cat K (r.wlpTrackPre ops cT dT d F) q p x) ∧
    (∀ q, q = (r.leafAligned ops d).1.program.length → ¬ Record.SharedLeaf K (r.wlpTrackEmit ops cT dT d F) q) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, hw0, hw1, hpDl, hpMl⟩ := emitL_nodes ops cT hm ha hEF
  obtain ⟨hnM, hnD⟩ := emitL_program_nodes ops cT hm ha hEF
  set s := (r.wlpTrackPre ops cT dT d F) with hs
  set L := (r.leafAligned ops d).1.program.length with hL
  set n := (r.leafAligned ops d).1.exprs.length with hn
  have hB : Backward s.program := by rw [hp]; exact hS'.backward
  have hpM : ∃ c o, s.program.getD L .empty = .letter c o := ⟨_, _, by rw [hp]; exact hnM⟩
  have hpD : s.program.getD (L + 1) .empty = .dual L := by rw [hp]; exact hnD
  have hDl : L + 1 < s.program.length := by rw [hp]; exact hpDl
  have hoJ : emitOJ false (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) = (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 1) := by unfold emitOJ; simp only [Bool.false_eq_true, ite_false]; omega
  -- no node of the program occurs in the hold or the base
  have hG : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.flatAddr s.program q) B := by
    intro q hq
    rw [hp] at hq ⊢
    exact wrapOcc_noOccAt (by rw [← hp]; exact hB) hFR hq _ kG [] _ (by simp) (vac_flatW_listed _)
  have hH : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (Cat.flatAddr s.program q) B := by
    intro q hq
    rw [hp] at hq ⊢
    exact wrapOcc_noOccAt (by rw [← hp]; exact hB) hFR hq _ kH _ _ (vac_flatW_listed _) (vac_flatW_listed _)
  -- the absence of `pM` in the aligned map
  have hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map) (Cat.flatAddr s.program L) p y := by
    intro p y hy
    obtain ⟨-, B, hB', -⟩ := (occLetter_iff _ _ _ _ _).mp hy
    exact Record.wlpTrackPre_absent_node ops cT dT hCat hNew hK hS hS' hFS hF hEF hcov hmA (le_refl _)
      hpMl B hB'
  -- the embedding of the aligned map
  have M0 := ((exprEmbed_self (W := (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)) (J := (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map))).tensorL
    (CExpr.identity (Cat.flatAddr F.program (L + 1), false))).compR
    (CExpr.tensor (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (CExpr.cup (Cat.flatAddr F.program L, false))) |>.compR (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])))
  have hoJ' : leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + (leafCount (CExpr.tensor (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) (CExpr.cup (S := P.R.signature)
      (Cat.flatAddr F.program L, false))) + 0) = (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + leafCount (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2]))) + 1) := by simp only [leafCount]; omega
  rw [hoJ'] at M0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the shared leaves
    have hro := Record.leafReadout_someL ops cT dT hside hm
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
    · rw [hR, List.mem_append, List.mem_singleton] at hit
      rcases hit with h1 | rfl
      · exact .inl (by rw [hPread]; exact h1)
      · exact .inr rfl
    · rw [hR]; rw [hPread] at hit; exact List.mem_append_left _ hit
    · rw [he]; exact List.mem_of_getElem? e3
  · -- the old letter nodes
    intro q p x hq hqM hx
    have hfa : Cat.flatAddr F.program = Cat.flatAddr s.program := by rw [hp]
    rw [hfa] at hx
    have h := emitE_occOld (side := false) (B₀ := (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 7) 0) kG [] (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])))) (H₀ := (Cat.wrapOcc F.program (Cat.legTag F.program (r.leafAligned ops d).1.exprs.length 0) kH (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])) (Cat.flatW (legWord F.program [(r.leafAligned ops d).1.program.length + 2])))) X hFR hB hpM hpD hDl hG hH q p x hq hqM hx
    rw [hoJ] at h
    exact h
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

end Left

/-! ## The labels of the occurrences of the new leaf -/

section Labels

variable {s s' : Record} {fi κ₀ pM pD ma m : ℕ} {G H J C : CExpr P.R.signature}
  {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE OE : List ((ℕ × ℕ) × Bool)}

/-- **The occurrences of `pM` on the left side are outer letters labelled by the places of `M` in the source of
`J`**: the cup at the letter `p`, the identity on `pD` and the readout leaf at the reflected letter. -/
theorem Record.SwapContent.emitL_pM_label
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD false
      (emitLE G H J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false)) C NewE GoneC bE fE TE OE)
    (hFC : Cat.FlatCat) (hB : Backward s.program)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hG : ∀ B, ¬ OccAt (Cat.plusProgram s.program) G (Cat.flatAddr s.program pM) B)
    (hH : ∀ B, ¬ OccAt (Cat.plusProgram s.program) H (Cat.flatAddr s.program pM) B)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x)
    (hm : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length = m) :
    ∀ p x, Record.WOcc Cat K s' pM p x →
      emitOut fi κ₀ (leafCount G + leafCount H + 1) (leafCount J) x ∧
        emitLlab (Cat.plusProgram s.program) G H ma m x = .inl (ma + p) ∧ p < m := by
  intro p x hx
  have hMD := lt_of_dual_occ hB hpD hDl
  have hMl : pM < s.program.length := hMD.trans hDl
  have occMM : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pM)
      (Cat.flatAddr s.program pM, false) = [(0, false)] := portOccs_self_node _ _
  have occMD : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pM)
      (Cat.flatAddr s.program pD, false) = [(0, true)] := by
    rw [(hFC s.program hB pD hDl pM hMl).2.1 pM hpD]
    simp only [show ¬ pD = pM from Nat.ne_of_gt hMD, ite_false, List.nil_append]
    rw [portOccs_true_eq, portOccs_self_node]
    simp
  have hIm : Record.itemLen Cat s pM = m := by rw [itemLen_eq_qLen hMl, hm]
  cases x with
  | content f y =>
    by_cases hf : f = fi
    · subst hf
      obtain ⟨-, ho⟩ := hx
      rw [HS.plusProgram, HS.content_fi, HS.program] at ho
      obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp ho
      have hpm : p < m := by rw [← hm]; exact hp
      have hBe : OccAt (Cat.plusProgram s.program)
          (emitE false G H J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD))
          (Cat.flatAddr s.program pM) B := hB'
      rcases emitE_occ_cases hBe with ⟨B', h⟩ | ⟨B', h⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨-, h⟩
      · exact absurd h (hG B')
      · exact absurd h (hH B')
      · simp only [emitCup, emitCL, Bool.false_eq_true, ite_false] at h1 h3
        rw [occMM, List.mem_singleton, Prod.mk.injEq] at h3
        obtain ⟨h4, h5⟩ := h3
        have hy : blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) B p =
            (leafCount G + leafCount H, p) := by
          simp only [blockLetter, h1, h2, h4, h5, Bool.false_eq_true, ite_false]; simp
        rw [hy]
        refine ⟨⟨rfl, fun h6 => by have := h6.1; simp only at this; omega⟩, ?_, hpm⟩
        simp [emitLlab]
      · simp only [emitIL, Bool.false_eq_true, ite_false] at h1
        rw [occMD, List.mem_singleton, Prod.mk.injEq] at h3
        obtain ⟨h4, h5⟩ := h3
        have hy : blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) B p =
            (leafCount G + (leafCount H + 1) + leafCount J, m - 1 - p) := by
          simp only [blockLetter, h1, h2, h4, h5, ite_true, hm]; simp
        rw [hy]
        refine ⟨⟨rfl, fun h6 => by have := h6.2; simp only at this; omega⟩, ?_, hpm⟩
        simp only [emitLlab]
        split_ifs <;> first | (exfalso; omega) | (congr 2; omega)
      · exact absurd ((occLetter_iff _ _ _ _ _).mpr ⟨hp, _, h, rfl⟩) (hJ p _)
    · exact absurd (HS.wocc_old hx (fun f' y' he => by cases he; exact hf) (fun _ _ _ he => by cases he))
        (noM p _)
  | side κ c k =>
    by_cases hκ : κ = κ₀
    · subst hκ
      obtain ⟨hpl, h1, p', h2, kd, hkd, hk⟩ := hx
      have hc : c = 2 := by
        rcases h1 with ⟨p'', hp'', -⟩ | ⟨p'', d, -, hc'⟩
        · exact absurd ((HS.cross κ p'').mp hp'') (HS.freshCross p'')
        · exact hc'
      have hp' : p' = pD := by
        rcases h2 with h2 | ⟨d, h2⟩
        · exact absurd ((HS.cross κ p').mp h2) (HS.freshCross p')
        · rcases (HS.readouts κ p' d).mp h2 with h3 | h3
          · exact absurd h3 (HS.freshRead p' d)
          · exact h3.2.1
      subst hc hp'
      have hd : Record.sideDual s' κ 2 = false := by
        unfold Record.sideDual; cases (Record.crossingInvs s').lookup κ <;> rfl
      rw [hd, HS.program, occMD, List.mem_singleton] at hkd
      subst hkd
      rw [HS.itemLen, hIm] at hpl hk
      simp only [ite_true] at hk
      refine ⟨rfl, ?_, hpl⟩
      simp only [emitLlab]
      congr 2; omega
    · exact absurd (HS.wocc_old hx (fun _ _ he => by cases he) (fun κ' _ _ he => by cases he; exact hκ))
        (noM p _)

end Labels

/-- **Two occurrences of `pM` on one run stand at one letter, on the left side** (the clause `newLeafWires` of the
transfer). -/
theorem Record.SwapContent.emitL_newLeafWires {s s' : Record} {fi κ₀ pM pD ma m : ℕ}
    {G H J C : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ} {NewM NewC : ℕ × ℕ → Prop}
    {TE : List ((ℕ × ℕ) × Bool)} {srcL : ℕ → Letter} {oEnd : ℕ → WPos} {iEnd₁ iEnd₂ : ℕ → WPos}
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD false
      (emitLE G H J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false)) C
      (embNew (leafCount G + leafCount H + 1) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount G + leafCount H + 1) x))
      (fun y => shiftL (leafCount G + leafCount H + 1) (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount G + leafCount H + 1))))
    (M : ExprEmbed (Cat.plusProgram s.program)
      (emitLE G H J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false)) J
      (leafCount G + leafCount H + 1))
    (O : Record.EmitOuter Cat K s' fi κ₀ (leafCount G + leafCount H + 1) (Cat.plusProgram s.program) J srcL oEnd
      (emitLlab (Cat.plusProgram s.program) G H ma m) iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn (leafCount G + leafCount H + 1) (leafCount J) vb.1)
    (hFC : Cat.FlatCat) (hB : Backward s.program)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hG : ∀ B, ¬ OccAt (Cat.plusProgram s.program) G (Cat.flatAddr s.program pM) B)
    (hH : ∀ B, ¬ OccAt (Cat.plusProgram s.program) H (Cat.flatAddr s.program pM) B)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x)
    (hm : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length = m)
    (hJs : (runSrc (Cat.plusProgram s.program) J 0).length = ma + m) :
    ∀ q q', q = pM → q' = pM → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p' :=
  HS.emit_newLeafWires M O S hTE (kM := fun p => ma + p) (fun p p' h => by omega) (fun p x hx => by
    obtain ⟨a1, a2, a3⟩ := HS.emitL_pM_label hFC hB hpD hDl hG hH hJ noM hm p x hx
    exact ⟨a1, a2, by omega⟩)

end SymPlGH.Paper.Section14Record
