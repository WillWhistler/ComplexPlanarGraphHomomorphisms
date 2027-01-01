module

public import SymPlGH.Problem.Masked.MaskedAnnulusLayerRead
public import SymPlGH.Problem.Masked.MaskedAnnulusCharge
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead
public import SymPlGH.Problem.TwoSorted.TwoSortedBundledOccurrence

/-!
# Exact value of the numbered charged annulus

The numbered graph has the old and new site weights of the
occurrence construction. Its tensor is the contraction over
the four ordered colours on the inner rim.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 4 => false))

private abbrev hostWeight (v : OldSite H) :=
  sideSupportedWeight (shoreSide v) (mergeShoreWeights
    (fun i => gradedProductTable P.leftFields (H.input.leftMarks i))
    (fun i => gradedProductTable P.rightFields (H.input.rightMarks i)) v)

private def numberedIncidence (period : ℕ) (mask : Fin P.rightFields.length) :
    IncidenceEquiv (augmentBundled (original H) H.ports period)
      (toPlanarHomGraph ((bundledInput H period mask).graph.val.toGraph
        (Classical.choose (bundledInput H period mask).graph.property))) :=
  (occurrenceGraph H).bundleNumbering (bundleCount H period)

private theorem weight_at_number (period : ℕ) (mask : Fin P.rightFields.length) (v : Site H) :
    let i := (occurrenceGraph H).vertexNumber v
    Sum.elim (hostWeight H) (annulusSiteWeight (l := l) (P.rightFields.get mask)) v =
      sideSupportedWeight (shoreSide i) (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields ((bundledInput H period mask).leftMarks a))
        (fun b => gradedProductTable P.rightFields ((bundledInput H period mask).rightMarks b)) i) := by
  intro i
  let G := occurrenceGraph H
  have sideRead : shoreSide i = side H v := G.vertexNumber_side v
  funext x
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  cases read : i with
  | inl a =>
    have cameFrom : G.vertexNumber.symm (Sum.inl a) = v := by
      rw [← read]
      exact G.vertexNumber.symm_apply_apply v
    have fit : side H v = false := by rw [read] at sideRead; exact sideRead.symm
    have weights : (bundledInput H period mask).leftMarks a = leftWord H v := by
      change leftWord H (G.vertexNumber.symm (.inl a)) = _
      rw [cameFrom]
    rcases v with (a | b) | (j | j | j) <;> rcases x with (x | x)
    all_goals try cases fit
    all_goals simp [hostWeight,nativeColourTag,sideSupportedWeight,annulusSiteWeight,mergeShoreWeights,
      weights,leftWord,shoreSide,boolShoreTag,gradedProductTable]
  | inr b =>
    have cameFrom : G.vertexNumber.symm (Sum.inr b) = v := by
      rw [← read]
      exact G.vertexNumber.symm_apply_apply v
    have fit : side H v = true := by rw [read] at sideRead; exact sideRead.symm
    have weights : (bundledInput H period mask).rightMarks b = rightWord H mask v := by
      change rightWord H mask (G.vertexNumber.symm (.inr b)) = _
      rw [cameFrom]
    rcases v with (a | b) | (j | j | j) <;> rcases x with (x | x)
    all_goals try cases fit
    all_goals simp [hostWeight,nativeColourTag,sideSupportedWeight,annulusSiteWeight,mergeShoreWeights,
      weights,rightWord,shoreSide,boolShoreTag,gradedProductTable]

set_option backward.isDefEq.respectTransparency false in
private theorem bundled_tensor (mask : Fin P.rightFields.length)
    (common : R.rightOrder = R.leftOrder) (neutralMask : R.right_grade mask = 0)
    (current : AlternatingCurrent H) (pins : Fin 4 → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue (augmentBundled (original H) H.ports R.leftOrder)
      (symmetricBlock P.block) (Sum.elim (hostWeight H) (annulusSiteWeight (P.rightFields.get mask)))
      (outerPorts (OldSite H)) (finSumFinEquiv ∘ pins) =
        (attach H mask common neutralMask current).tensor pins := by
  let T := attach H mask common neutralMask current
  let e := numberedIncidence H R.leftOrder mask
  rw [weightedPinnedGraphValue_reindex e,← T.occurrenceSum_eq_tensor]
  have weights : (Sum.elim (hostWeight H) (annulusSiteWeight (P.rightFields.get mask))) ∘ e.vertex.symm =
      fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields (T.input.leftMarks a))
        (fun b => gradedProductTable P.rightFields (T.input.rightMarks b)) v) := by
    funext v
    obtain ⟨u,rfl⟩ := e.vertex.surjective v
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact weight_at_number H R.leftOrder mask u
  rw [weights]
  rfl

/-- The charged annulus reconstructs the original palette's exact
numbered tensor, with the sum taken over the four host colours. -/
theorem attach_tensor (mask : Fin P.rightFields.length)
    (common : R.rightOrder = R.leftOrder) (neutralMask : R.right_grade mask = 0)
    (current : AlternatingCurrent H) (pins : Fin 4 → Fin l ⊕ Fin r) :
    (attach H mask common neutralMask current).tensor pins =
      ∑ z : Fin 4 → Fin l ⊕ Fin r,
        layerValue R.leftOrder (symmetricBlock P.block) (annulusSiteWeight (P.rightFields.get mask))
          (finSumFinEquiv ∘ pins) (finSumFinEquiv ∘ z) * H.tensor z := by
  rw [← bundled_tensor H mask common neutralMask current, weightedValue_withBundles]
  apply Fintype.sum_equiv ((Equiv.refl (Fin 4)).arrowCongr finSumFinEquiv).symm
  intro z
  have roundTrip : finSumFinEquiv ∘ ((Equiv.refl (Fin 4)).arrowCongr finSumFinEquiv).symm z = z := by
    funext j
    exact finSumFinEquiv.apply_symm_apply (z j)
  rw [roundTrip,← H.occurrenceSum_eq_tensor,roundTrip]

end SymPlGH.TwoSorted.MaskedAnnulusLayer
