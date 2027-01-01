module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly
public import SymPlGH.Problem.WeightedBoundarySeam

/-!
# Exact tensor of an ordered marked seam

The reading contracts over the shared colours. Concatenating
the literal mark words multiplies the two weights at each
shared vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private def markWeight (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length)) :
    Fin (l+r) → P.field.K :=
  Sum.elim (gradedProductTable P.leftFields left) (gradedProductTable P.rightFields right) ∘
    finSumFinEquiv.symm

private def seamPieceMarkWeight {u : Fin (a+b) → Bool} (G : ResidueBoundaryGadget R u)
    (v : G.SeamPieceVertex) : Fin (l+r) → P.field.K :=
  sideSupportedWeight (G.seamPieceSide v) (markWeight (G.seamPieceLeftRows v) (G.seamPieceRightRows v))

set_option backward.isDefEq.respectTransparency false in
private theorem splitMarkWeight_read {u : Fin (a+b) → Bool} (G : ResidueBoundaryGadget R u)
    (pins : Fin (a+b) → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue G.seamPiece (symmetricBlock P.block)
      G.seamPieceMarkWeight splitSeamPorts (finSumFinEquiv ∘ pins) = G.tensor pins := by
  rw [weightedPinnedGraphValue_reindex G.seamPieceIncidence]
  have ports : G.seamPieceIncidence.vertex ∘ splitSeamPorts = G.ports := by
    funext i
    change G.seamPieceNumber (splitSeamPorts i) = G.ports i
    simp only [seamPieceNumber,splitSeamPorts,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  have weight : (G.seamPieceMarkWeight ∘ G.seamPieceIncidence.vertex.symm) =
      fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
        (fun i => gradedProductTable P.leftFields (G.input.leftMarks i))
        (fun j => gradedProductTable P.rightFields (G.input.rightMarks j)) v) := by
    funext v x
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
    change sideSupportedWeight (shoreSide (G.seamPieceNumber (G.seamPieceNumber.symm v)))
      (markWeight (P := P) (Sum.elim G.input.leftMarks (fun _ => []) (G.seamPieceNumber (G.seamPieceNumber.symm v)))
        (Sum.elim (fun _ => []) G.input.rightMarks (G.seamPieceNumber (G.seamPieceNumber.symm v))))
        (finSumFinEquiv x) = _
    rw [Equiv.apply_symm_apply]
    cases v <;> cases x <;>
      simp [markWeight,sideSupportedWeight,shoreSide,boolShoreTag,mergeShoreWeights]
  rw [ports,weight]
  exact G.occurrenceSum_eq_tensor pins

variable {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

private def markedSeamMarkWeight (p : G.MarkedSeamVertex H) : Fin (l+r) → P.field.K :=
  markWeight (G.markedSeamLeftRows H p) (G.markedSeamRightRows H p)

private theorem markedSeamMarkWeight_eq
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j)) :
    (fun p => sideSupportedWeight (G.markedSeamSide H p) (G.markedSeamMarkWeight H p)) =
      boundarySeamWeight G.seamPieceMarkWeight H.seamPieceMarkWeight := by
  funext p x
  rcases p with i | (j | (p | q))
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨left,right⟩ := Prod.mk.inj (G.markedSeamRows_kept_left H i)
      simp only [markedSeamSide,boundarySeamSort,boundarySeamWeight,Fin.addCases_left,
        seamPieceMarkWeight,markedSeamMarkWeight,left,right]
    | right i =>
      obtain ⟨left,right⟩ := Prod.mk.inj (G.markedSeamRows_kept_right H i)
      simp only [markedSeamSide,boundarySeamSort,boundarySeamWeight,Fin.addCases_right,
        seamPieceMarkWeight,markedSeamMarkWeight,left,right]
  · change sideSupportedWeight (G.seamPieceSide (.inr (.inl j)))
      (G.markedSeamMarkWeight H (.inr (.inl j))) x =
        G.seamPieceMarkWeight (.inr (.inl j)) x * H.seamPieceMarkWeight (.inr (.inl j)) x
    simp only [seamPieceMarkWeight,markedSeamMarkWeight,markedSeamLeftRows_shared,markedSeamRightRows_shared,
      sideSupportedWeight,← G.markedSeam_match H matched j]
    split
    · simp only [markWeight,Function.comp_apply,gradedProductTable_append]
      cases finSumFinEquiv.symm x <;> rfl
    · simp only [zero_mul]
  · rfl
  · rfl

set_option backward.isDefEq.respectTransparency false in
private theorem markedSeam_read (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H) (pins : Fin (a+c) → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue (G.markedSeamGraph H) (symmetricBlock P.block)
      (fun p => sideSupportedWeight (G.markedSeamSide H p) (G.markedSeamMarkWeight H p))
      (G.markedSeamPorts H) (finSumFinEquiv ∘ pins) = (G.joinMarkedSeam H matched law).tensor pins := by
  let O := G.markedSeamOccurrence H matched
  let J := G.joinMarkedSeam H matched law
  have left : O.leftWeight O.numbering (G.markedSeamMarkWeight H) =
      fun v => gradedProductTable P.leftFields (J.input.leftMarks v) := by
    funext v x
    change G.markedSeamMarkWeight H (O.vertexNumber.symm (.inl v)) (finSumFinEquiv (.inl x)) = _
    simp only [markedSeamMarkWeight,markWeight,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : O.rightWeight O.numbering (G.markedSeamMarkWeight H) =
      fun v => gradedProductTable P.rightFields (J.input.rightMarks v) := by
    funext v y
    change G.markedSeamMarkWeight H (O.vertexNumber.symm (.inr v)) (finSumFinEquiv (.inr y)) = _
    simp only [markedSeamMarkWeight,markWeight,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have read := O.weightedPinnedGraphValue_eq_numbered O.numbering O.vertexNumber_side P.block
    (G.markedSeamMarkWeight H) (G.markedSeamPorts H) (boundarySeamWord u v) (G.markedSeamPorts_typed H) pins
  rw [left,right] at read
  change _ = J.tensor pins
  rw [J.tensor_eq_weightedRead]
  exact read

/-- The actual marked join realizes the exact interval contraction
at every exterior pinning. -/
theorem joinMarkedSeam_tensor
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H) :
    (G.joinMarkedSeam H matched law).tensor = boundarySeamContraction G.tensor H.tensor := by
  funext pins
  let x : Fin a → Fin l ⊕ Fin r := pins ∘ Fin.castAdd c
  let y : Fin c → Fin l ⊕ Fin r := fun j => pins (Fin.natAdd a j.rev)
  have pinsRead : Fin.append (finSumFinEquiv ∘ x) ((finSumFinEquiv ∘ y) ∘ Fin.rev) =
      finSumFinEquiv ∘ pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      rfl
    · simp only [Fin.append_right,Function.comp_apply,y,Fin.rev_rev]
  rw [← G.markedSeam_read H matched law, G.markedSeamMarkWeight_eq H matched, ← pinsRead]
  change weightedPinnedGraphValue (boundarySeamGraph G.seamPiece H.seamPiece) (symmetricBlock P.block)
    (boundarySeamWeight G.seamPieceMarkWeight H.seamPieceMarkWeight) Sum.inl _ = _
  rw [weightedPinnedGraphValue_boundarySeam]
  unfold boundarySeamContraction
  let e := (Equiv.refl (Fin b)).arrowCongr (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r))
  apply Fintype.sum_equiv e.symm
  intro z
  change _ = G.tensor (Fin.append x (e.symm z)) * H.tensor (Fin.append y (e.symm z))
  have appendRead (n : ℕ) (p : Fin n → Fin l ⊕ Fin r) :
      Fin.append (finSumFinEquiv ∘ p) z = finSumFinEquiv ∘ Fin.append p (e.symm z) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left,Function.comp_apply]
    · simp only [Fin.append_right,Function.comp_apply,e,Equiv.arrowCongr_symm,
        Equiv.arrowCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Equiv.apply_symm_apply]
  rw [appendRead a x, appendRead c y, G.splitMarkWeight_read, H.splitMarkWeight_read]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
