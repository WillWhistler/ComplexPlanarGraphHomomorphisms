module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewLift
public import SymPlGH.Evaluation.Odd.Codes.FrobWordSwapRegroup

/-!
# The lift of a map of the old openings commutes with the actions of the new places (Theorem 13.16,
Lemma 13.19 and Section 15)

Theorem 13.16 and Lemma 13.19 (`I ⊗ f` a bimodule map exactly when `c_V (I ⊗ f) = (f ⊗ I) c_Y`),
Section 15 (the structural maps lift naturally for the passages through `W` and `Wᵛ`).

The full right action of an element of the new places beside the unit of the old word, through the cable of a carrier
over the new places followed by the old word (`newCable`), is the right action of the element through the cable over
the new places of the tensor of the old word, as a carrier, and the carrier, regrouped
(`FrobCodeFamily.cableAct_unitRight_regroup`; the old word is its own identity). So the lift of a map of the old
openings (`liftNew`) commutes with these actions as soon as the decompressed map is natural, for the letters of the new
places, for the passages through the old word and then the carrier (`newCable_liftNew_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

namespace FrameChain

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  (b : List (σ ⊕ τ)) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The lift of a map of the old openings commutes with the full right actions of the new places** as soon as the
decompressed map is natural, for the letters of the new places, for the passages through the old word and then the
carrier. -/
theorem newCable_liftNew_comm (WY : (F.toFrob.sum G M).Carrier Y) (WZ : (F.toFrob.sum G M).Carrier Z)
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ)
    (hf : ∀ s ∈ b, ∀ a c,
      passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ O.sort)).tensor WZ).pass s) a c *
          ((tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * f * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) =
        ((tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * f * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
          passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ O.sort)).tensor WY).pass s) a c) :
    newCable F G M O WZ n * liftNew F G M O b f = liftNew F G M O b f * newCable F G M O WY n :=
  cableAct_unitRight_comm WY WZ b (oldWord τ O.sort) (wordProj_oldWord F G M O.sort) (fun p => n p ()) _ hf

/-- **The hypothesis of the action of the new places through the lift** (`comm_newPlaceAct_of_lift`), from the
naturality of the decompressed map for the letters of the new places. -/
theorem newCable_liftNew_head (WY : (F.toFrob.sum G M).Carrier Y) (WZ : (F.toFrob.sum G M).Carrier Z)
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ)
    (hf : ∀ s ∈ b, ∀ a c,
      passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ O.sort)).tensor WZ).pass s) a c *
          ((tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * f * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) =
        ((tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * f * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
          passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ O.sort)).tensor WY).pass s) a c) :
    newCable F G M O WZ n * liftNew F G M O b f * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      liftNew F G M O b f * newCable F G M O WY n * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [newCable_liftNew_comm F G M O b WY WZ n f hf]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
