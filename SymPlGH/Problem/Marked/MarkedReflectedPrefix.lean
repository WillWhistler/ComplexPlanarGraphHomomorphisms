module

public import SymPlGH.Problem.Marked.MarkedExactClosedPair
public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions

/-!
# Exact marked partial pairings at a fixed prefix

Any initial interval may be paired with the corresponding
interval of the genuine reflected record. The remaining ports
stay on the boundary as the first tail and the reversed second
tail. Both retained words stay neutral.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {head : Fin a → Bool} {tail : Fin b → Bool} {K : Type} [Field K]
  (coefficients : D.presentation.field.K →+* K) (embed : K →+* ℂ) (conjugate : K →+* K)
  (reads : ∀ z, embed (coefficients z) = D.presentation.field.complexEmbedding z)
  (compatible : ∀ z, embed (conjugate z) = star (embed z))

include embed reads compatible in
/-- Contract the chosen prefix of the two exact native states.
The remaining contour has the original matching endpoints at its
ends and can be cut again without changing any labels. -/
theorem exists_exactMarkedReflectedPrefix
    (F G : ResidueBoundaryGadget D.residuePalette (Fin.append head tail))
    (first : F.HasNeutralPorts) (second : G.HasNeutralPorts)
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    ∃ J : ResidueBoundaryGadget D.residuePalette (Fin.append tail (tail ∘ Fin.rev)),
      J.HasNeutralPorts ∧ ∀ x y : Fin b → Fin l ⊕ Fin r,
      coefficients (J.tensor (Fin.append x (y ∘ Fin.rev))) =
        ∑ z : Fin a → Fin l ⊕ Fin r, conjugate (coefficients (F.tensor (Fin.append z x))) *
          coefficients (G.tensor (Fin.append z y)) := by
  obtain ⟨mirror,edges,left,right⟩ := D.exists_markedConjugatePlacement period positive periodic
  let F' := F.conjugateMarked mirror
  have mirrorNeutral : F'.HasNeutralPorts := by
    intro i
    change D.residuePalette.CurrentNeutral (Fin.append head tail i) ((F.conjugateMarked mirror).portCurrent i)
    rw [F.conjugateMarked_current mirror]
    exact D.residuePalette.currentNeutral_neg _ (first i)
  have mirrorRead (pins : Fin (a+b) → Fin l ⊕ Fin r) :
      coefficients (F'.tensor pins) = conjugate (coefficients (F.tensor pins)) := by
    apply F.conjugateMarked_tensor mirror coefficients (conjugate.comp coefficients)
    · intro x y
      apply embed.injective
      rw [RingHom.comp_apply,reads,compatible,reads]
      exact edges x y
    · intro m x
      apply embed.injective
      rw [RingHom.comp_apply,reads,compatible,reads]
      exact left m x
    · intro m y
      apply embed.injective
      rw [RingHom.comp_apply,reads,compatible,reads]
      exact right m y
  obtain ⟨U,U_neutral,U_read⟩ := F'.exists_neutralMarkedRotateBlocks mirrorNeutral
  obtain ⟨V,V_neutral,V_read⟩ := G.exists_neutralMarkedRotateBlocks second
  obtain ⟨C,C_neutral,C_read⟩ := U.exists_neutralMarkedSeam V (fun _ => rfl) U_neutral V_neutral
  have word : boundarySeamWord (a := b) (b := a) (c := b) (Fin.append tail head) (Fin.append tail head) =
      Fin.append tail (tail ∘ Fin.rev) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [boundarySeamWord,Fin.append_left,Fin.append_right,Function.comp_apply]
  refine ⟨word ▸ C,?_,?_⟩
  · intro i
    rw [ResidueBoundaryGadget.castMarkedWord_current,← congrFun word i]
    exact C_neutral i
  · intro x y
    rw [ResidueBoundaryGadget.castMarkedWord_tensor,C_read,boundarySeamContraction,map_sum]
    apply Finset.sum_congr rfl
    intro z _
    have firstPins : (fun i : Fin b => Fin.append x (y ∘ Fin.rev) (Fin.castAdd b i)) = x :=
      funext (Fin.append_left _ _)
    have secondPins : (fun i : Fin b => Fin.append x (y ∘ Fin.rev) (Fin.natAdd b i.rev)) = y := by
      funext i
      simp only [Fin.append_right,Function.comp_apply,Fin.rev_rev]
    rw [firstPins,secondPins,map_mul,U_read,V_read,mirrorRead]

end SymPlGH.TwoSorted.FramedProductData
