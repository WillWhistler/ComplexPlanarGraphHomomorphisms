module

public import SymPlGH.Evaluation.Odd.Record.CompJCoordGram
public import SymPlGH.Evaluation.Odd.Codes.FrobPlaceDagger

/-!
# The action by places of a code with its standard norm from the Gram law of its point actions (Lemma 15.17)

Lemma 15.17 (the product (2)), Lemma 15.17 (`v v^* = n I`; the squared norm of the whole
unit is the dimension and the form is standard), Lemma 15.17 (S being a *-representation).

On an opening of a code on its whole space whose unit has squared norm its dimension, an action carrying the product
(2) and the half square of the passage through the first letter, with the unit law of its passed partitions, is an
action by places as soon as the point actions satisfy the Gram law `Σ_y Q_y Q_yᴴ = 1`: the passage through the first
letter is coisometric, so the squared norms of the slices add up to those of the point actions, and the dagger law
follows from `FrobCode.dagger_of_trace` (`coordMidSlice_dagger_of_unitNorm`,
`CodeOpening.pointAction_placeAction_of_gram_smul_unitNorm`). No copy basis of the code is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

section Slices

variable {W Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The dagger law of the slices of a code with its standard norm, from their norms** (Lemma 15.17): the product and
unit laws, coisometric passage blocks, and the norms of the point actions adding up to the trace of the identity. -/
theorem coordMidSlice_dagger_of_unitNorm (K : FrobCode) (hP : K.P = 1)
    (hη : (K.ηᴴ * K.η) () () = Fintype.card K.H) (p : Matrix (Y₁ × K.H) (K.H × Y₁) ℂ)
    (i : Matrix W K.H ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hmul : ∀ h h', coordMidSlice p i A h * coordMidSlice p i A h' = ∑ g, K.m g (h, h') • coordMidSlice p i A g)
    (hunit : ∑ h, K.η h () • coordMidSlice p i A h = 1)
    (hco : ∀ y y', ∑ h, passageBlock p y' h * (passageBlock p y h)ᴴ = if y' = y then 1 else 0)
    (hnorm : ∑ y, ((coordPointAct i A y)ᴴ * coordPointAct i A y).trace = (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ).trace)
    (h : K.H) : (coordMidSlice p i A h)ᴴ = ∑ c, K.cup h c • coordMidSlice p i A c := by
  have hK : ∀ y y', ∑ k, (passageBlock p y' k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) *
      (passageBlock p y k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))ᴴ = if y' = y then 1 else 0 := fun y y' => by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    rw [← sum_kronecker_coordMid, hco]
    split_ifs <;> simp
  have hg := sum_trace_gram_of_coiso (coordPointAct i A)
    (fun y k => passageBlock p y k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) hK
  have htr : ∑ h, ((coordMidSlice p i A h)ᴴ * coordMidSlice p i A h).trace =
      (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ).trace := by
    simp only [coordMidSlice_eq_pointAct]
    rw [hg]
    exact hnorm
  exact K.dagger_of_trace hP hη (coordMidSlice p i A) hmul hunit htr h

end Slices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The action of a code with its standard norm on the pair from a scaled action of coordinates is an action by
places** (Lemma 15.17): the product, the half square and the unit law of the scaled action `s A₀`, with the
Gram law `Σ_y Q_y Q_yᴴ = κ 1` of `A₀` and `s s̄ κ = 1`, for a code on its whole space whose unit has squared norm its
dimension. -/
theorem CodeOpening.pointAction_placeAction_of_gram_smul_unitNorm (O : CodeOpening N J X) (j : Fin 2) (s : ℂ)
    (A₀ : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (qJ : Matrix (X × (N.family.code (Sum.inr J)).H) ((N.family.code (Sum.inr J)).H × X) ℂ)
    (hP : (N.family.code (Sum.inr J)).P = 1)
    (hη : ((N.family.code (Sum.inr J)).ηᴴ * (N.family.code (Sum.inr J)).η) () () =
      Fintype.card (N.family.code (Sum.inr J)).H)
    (hAM : ∀ y₁ y₂, ∑ y, ∑ v, ∑ w, ∑ w₁, (O.emb v y * O.emb w y₂ * qJ (w₁, y) (y₁, w)) •
        ((s • A₀ v) * (s • A₀ w₁)) =
      ∑ w', (∑ g, (N.family.code (Sum.inr J)).m g (y₁, y₂) * O.emb w' g) • (s • A₀ w'))
    (hsq : ∀ y h w, (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) y h ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * (s • A₀ w) =
      ∑ y₂, ∑ w₁, qJ (w₁, y) (y₂, w) • ((s • A₀ w₁) *
        (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) y₂ h ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (unit : ∑ h, (N.family.code (Sum.inr J)).η h () • O.pointTheta j (fun w => s • A₀ w) h = 1) (κ : ℂ)
    (hM : ∑ y, coordPointAct O.emb A₀ y * (coordPointAct O.emb A₀ y)ᴴ =
      κ • (1 : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)) (hκ : s * star s * κ = 1) :
    (N.family.code (Sum.inr J)).PlaceAction (O.pointAction j (fun w => s • A₀ w)) := by
  have hmul := O.pointTheta_mul_of_act j (fun w => s • A₀ w) qJ hAM hsq
  have hM' := coordPointAct_smul_gram O.emb s A₀ κ hM
  rw [hκ, one_smul] at hM'
  have hnorm : ∑ y, ((coordPointAct O.emb (fun w => s • A₀ w) y)ᴴ *
      coordPointAct O.emb (fun w => s • A₀ w) y).trace =
      (1 : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ).trace := by
    rw [← hM', Matrix.trace_sum]
    exact Finset.sum_congr rfl fun y _ => Matrix.trace_mul_comm _ _
  exact O.pointAction_placeAction_of j (fun w => s • A₀ w) hmul unit fun h =>
    coordMidSlice_dagger_of_unitNorm _ hP hη _ O.emb (fun w => s • A₀ w) hmul unit
      (fun y y' => passageBlock_rowRes _ ((pairFirstCarrier period N.V' N.W' j).laws (Sum.inr J)).coiso y' y)
      hnorm h

end SymPlGH.Evaluation.Odd.Record
