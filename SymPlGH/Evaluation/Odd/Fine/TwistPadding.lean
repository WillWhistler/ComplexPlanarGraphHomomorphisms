module

public import SymPlGH.Evaluation.Odd.Fine.TwistPresent
public import SymPlGH.Evaluation.Odd.Detectors.BentReduction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ordinary passages of two paddings related by twisted unitaries (Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16 (the ordinary passage
of the probe through the padded words).

* `reduce_of_twists`: a matrix `R M Lᴴ` read through three twisted equalities `L₂ U_L = (1 ⊗ U) L₁`,
  `M₂ U_L = U_R M₁`, `R₂ U_R = (U ⊗ 1) R₁` with unitaries satisfies `R₁ M₁ L₁ᴴ (1 ⊗ U*) = (U* ⊗ 1) R₂ M₂ L₂ᴴ`;
* `wordPadding_ordinaryPassage_reduces`: **two paddings of probe letters in the coordinates of words whose pads,
  probes, cuts, Morita factors and mates are related by twisted unitaries have ordinary passages of passages related
  by the twisted unitaries that reduce to each other along the twisted unitary of the padded words**;
* `whisker_twist`: the padded maps `M f H` of maps related by twisted unitaries are related by the twisted unitaries
  of the padded objects.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Matrices

variable {Y ι₁ ι₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype Y] [DecidableEq Y] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype μ₁] [DecidableEq μ₁] [Fintype μ₂] [DecidableEq μ₂]
  [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]

/-- **A matrix read through three twisted equalities reduces along the twisted unitary.** -/
theorem reduce_of_twists (PL₁ : Matrix (Y × ι₁) μ₁ ℂ) (PL₂ : Matrix (Y × ι₂) μ₂ ℂ) (PM₁ : Matrix ν₁ μ₁ ℂ)
    (PM₂ : Matrix ν₂ μ₂ ℂ) (PR₁ : Matrix (ι₁ × Y) ν₁ ℂ) (PR₂ : Matrix (ι₂ × Y) ν₂ ℂ) (U : Matrix ι₂ ι₁ ℂ)
    (UL : Matrix μ₂ μ₁ ℂ) (UR : Matrix ν₂ ν₁ ℂ) (hU : Uᴴ * U = 1) (hUL : UL * ULᴴ = 1) (hUR : URᴴ * UR = 1)
    (hUR' : UR * URᴴ = 1) (hL : PL₂ * UL = ((1 : Matrix Y Y ℂ) ⊗ₖ U) * PL₁) (hM : PM₂ * UL = UR * PM₁)
    (hR : PR₂ * UR = (U ⊗ₖ (1 : Matrix Y Y ℂ)) * PR₁) :
    PR₁ * PM₁ * PL₁ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Uᴴ) = (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (PR₂ * PM₂ * PL₂ᴴ) := by
  have hL' : PL₁ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Uᴴ) = ULᴴ * PL₂ᴴ := by
    have h := congrArg conjTranspose hL
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
    exact h.symm
  have hM' : PM₁ * ULᴴ = URᴴ * PM₂ := by
    calc PM₁ * ULᴴ = URᴴ * (UR * PM₁) * ULᴴ := by rw [← Matrix.mul_assoc URᴴ, hUR, Matrix.one_mul]
      _ = URᴴ * PM₂ * (UL * ULᴴ) := by rw [← hM]; simp only [Matrix.mul_assoc]
      _ = URᴴ * PM₂ := by rw [hUL, Matrix.mul_one]
  have hR' : PR₁ * URᴴ = (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * PR₂ := by
    have e : (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (U ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
      rw [← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one]
    calc PR₁ * URᴴ = (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((U ⊗ₖ (1 : Matrix Y Y ℂ)) * PR₁) * URᴴ := by
          rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)), e, Matrix.one_mul]
      _ = (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * PR₂ * (UR * URᴴ) := by rw [← hR]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * PR₂ := by rw [hUR', Matrix.mul_one]
  calc PR₁ * PM₁ * PL₁ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Uᴴ) = PR₁ * (PM₁ * ULᴴ) * PL₂ᴴ := by
        rw [Matrix.mul_assoc, hL']; simp only [Matrix.mul_assoc]
    _ = PR₁ * URᴴ * PM₂ * PL₂ᴴ := by rw [hM']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR']; simp only [Matrix.mul_assoc]

end Matrices

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1)
  (g : SlotPerm (F.slotCount sort))
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)

variable {R hV h_vv g} in
/-- **The padded maps `M f H` of maps related by twisted unitaries are related by the twisted unitaries of the
padded objects.** -/
theorem whisker_twist {M₁ M₂ H₁ H₂ A₁ A₂ B₁ B₂ : BimCat (cornerRefFrobenius hV)}
    (uM : TwistIso (cornerSlotAut R hV h_vv g) M₁ M₂) (uH : TwistIso (cornerSlotAut R hV h_vv g) H₁ H₂)
    (uA : TwistIso (cornerSlotAut R hV h_vv g) A₁ A₂) (uB : TwistIso (cornerSlotAut R hV h_vv g) B₁ B₂)
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (hf : uB.U * BimCat.mat f₁ = BimCat.mat f₂ * uA.U) :
    BimCat.mat ((M₂ ◁ f₂) ▷ H₂) * ((uM.tensor uA).tensor uH).U =
      ((uM.tensor uB).tensor uH).U * BimCat.mat ((M₁ ◁ f₁) ▷ H₁) := by
  have h1 : (uM.tensor uB).U * BimCat.mat (M₁ ◁ f₁) = BimCat.mat (M₂ ◁ f₂) * (uM.tensor uA).U :=
    TwistIso.tensorHom_comm uM uM uA uB (f := 𝟙 M₁) (f' := 𝟙 M₂)
      (by rw [BimCat.mat_id, BimCat.mat_id, Matrix.mul_one, Matrix.one_mul]) hf
  have h2 : ((uM.tensor uB).tensor uH).U * BimCat.mat ((M₁ ◁ f₁) ▷ H₁) =
      BimCat.mat ((M₂ ◁ f₂) ▷ H₂) * ((uM.tensor uA).tensor uH).U :=
    TwistIso.tensorHom_comm (uM.tensor uA) (uM.tensor uB) uH uH (g := 𝟙 H₁) (g' := 𝟙 H₂) h1
      (by rw [BimCat.mat_id, BimCat.mat_id, Matrix.mul_one, Matrix.one_mul])
  exact h2.symm

section WordPadding

open ReadWords

variable {L₁ L₂ : Type} {read₁ : L₁ → BimCat (cornerRefFrobenius hV)} {read₂ : L₂ → BimCat (cornerRefFrobenius hV)}
  {m₁ h₁ x₁ : L₁} {m₂ h₂ x₂ : L₂}
  {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (ι₁ : D₁ ⟶ FO R hV hp P pP) (ι₂ : D₂ ⟶ FO R hV hp P pP)
  {z₁ z₂ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  (χ₁ : D₁ ⊗ read₁ m₁ ⟶ read₁ m₁ ⊗ read₁ x₁) (hχ₁ : χ₁ ≫ BimCat.adj χ₁ = 𝟙 _ ∧ BimCat.adj χ₁ ≫ χ₁ = 𝟙 _)
  (χ'₁ : read₁ h₁ ⊗ D₁ ⟶ read₁ x₁ ⊗ read₁ h₁)
  (hχ'₁ : χ'₁ ≫ BimCat.adj χ'₁ = 𝟙 _ ∧ BimCat.adj χ'₁ ≫ χ'₁ = 𝟙 _) (iso₁ : ι₁ ≫ BimCat.adj ι₁ = 𝟙 D₁)
  (range₁ : BimCat.adj ι₁ ≫ ι₁ = unitLeft z₁ (FO R hV hp P pP)) (pF₁ : UnitCommutes z₁ (FO R hV hp P pP))
  (hM₁ : unitLeft z₁ (read₁ m₁) = 𝟙 _) (hH₁ : unitRight z₁ (read₁ h₁) = 𝟙 _)
  (lc₁ : ∀ {A B : Words read₁} {f g : A ⟶ B}, .letter m₁ ◁ f = .letter m₁ ◁ g → f = g)
  (rc₁ : ∀ {A B : Words read₁} {f g : A ⟶ B}, f ▷ .letter h₁ = g ▷ .letter h₁ → f = g)
  (χ₂ : D₂ ⊗ read₂ m₂ ⟶ read₂ m₂ ⊗ read₂ x₂) (hχ₂ : χ₂ ≫ BimCat.adj χ₂ = 𝟙 _ ∧ BimCat.adj χ₂ ≫ χ₂ = 𝟙 _)
  (χ'₂ : read₂ h₂ ⊗ D₂ ⟶ read₂ x₂ ⊗ read₂ h₂)
  (hχ'₂ : χ'₂ ≫ BimCat.adj χ'₂ = 𝟙 _ ∧ BimCat.adj χ'₂ ≫ χ'₂ = 𝟙 _) (iso₂ : ι₂ ≫ BimCat.adj ι₂ = 𝟙 D₂)
  (range₂ : BimCat.adj ι₂ ≫ ι₂ = unitLeft z₂ (FO R hV hp P pP)) (pF₂ : UnitCommutes z₂ (FO R hV hp P pP))
  (hM₂ : unitLeft z₂ (read₂ m₂) = 𝟙 _) (hH₂ : unitRight z₂ (read₂ h₂) = 𝟙 _)
  (lc₂ : ∀ {A B : Words read₂} {f g : A ⟶ B}, .letter m₂ ◁ f = .letter m₂ ◁ g → f = g)
  (rc₂ : ∀ {A B : Words read₂} {f g : A ⟶ B}, f ▷ .letter h₂ = g ▷ .letter h₂ → f = g)
  (uD : TwistIso (cornerSlotAut R hV h_vv g) D₁ D₂)
  (uM : TwistIso (cornerSlotAut R hV h_vv g) (read₁ m₁) (read₂ m₂))
  (uX : TwistIso (cornerSlotAut R hV h_vv g) (read₁ x₁) (read₂ x₂))
  (uH : TwistIso (cornerSlotAut R hV h_vv g) (read₁ h₁) (read₂ h₂))


/-- **The ordinary passages of two paddings related by twisted unitaries reduce to each other**
(Lemma 15.16, at the twisted shores): if the cuts, Morita factors, mates and the passages of the probe letters are
intertwined by the twisted unitaries, the ordinary passage of the first padding reduces to that of the second
along the adjoint of the twisted unitary of the padded words. -/
theorem wordPadding_ordinaryPassage_reduces
    (hι : (carrierTwist R hV hp h_vv g P pP).U * BimCat.mat ι₁ = BimCat.mat ι₂ * uD.U)
    (hχ : (uM.tensor uX).U * BimCat.mat χ₁ = BimCat.mat χ₂ * (uD.tensor uM).U)
    (hχ' : (uX.tensor uH).U * BimCat.mat χ'₁ = BimCat.mat χ'₂ * (uH.tensor uD).U)
    {A₁ : Words read₁} {A₂ : Words read₂} (r₁ : Passage (dagger read₁ BimCat.bimMonoidalDagger) (.letter x₁) A₁)
    (r₂ : Passage (dagger read₂ BimCat.bimMonoidalDagger) (.letter x₂) A₂)
    (uA : TwistIso (cornerSlotAut R hV h_vv g) (SymPlGH.Decision.Spaces.Words.real read₁ A₁)
      (SymPlGH.Decision.Spaces.Words.real read₂ A₂))
    (hr : (uA.tensor uX).U * BimCat.mat r₁.map.hom = BimCat.mat r₂.map.hom * (uX.tensor uA).U) :
    CarrierReduces
      ((wordPadding R hV hp P pP ι₁ χ₁ hχ₁ χ'₁ hχ'₁ iso₁ range₁ pF₁ hM₁ hH₁ lc₁ rc₁).toPaddingData.ordinaryPassage
        r₁).map
      ((wordPadding R hV hp P pP ι₂ χ₂ hχ₂ χ'₂ hχ'₂ iso₂ range₂ pF₂ hM₂ hH₂ lc₂ rc₂).toPaddingData.ordinaryPassage
        r₂).map
      (Coord.dagger.adjoint (Coord.ofMat
        (X := (wordPadding R hV hp P pP ι₁ χ₁ hχ₁ χ'₁ hχ'₁ iso₁ range₁ pF₁ hM₁ hH₁ lc₁ rc₁).toPaddingData.padObj A₁)
        (Y := (wordPadding R hV hp P pP ι₂ χ₂ hχ₂ χ'₂ hχ'₂ iso₂ range₂ pF₂ hM₂ hH₂ lc₂ rc₂).toPaddingData.padObj A₂)
        ((uM.tensor uA).tensor uH).U)) := by
  have hM := whisker_twist uM uH (uX.tensor uA) (uA.tensor uX) r₁.map.hom r₂.map.hom hr
  have hL := padPresentL_twist R hV hp h_vv g P pP uD ι₁ ι₂ hι uM uX uA uH χ₁ χ₂ hχ
  have hR := padPresentR_twist R hV hp h_vv g P pP uD ι₁ ι₂ hι uM uX uA uH χ'₁ χ'₂ hχ'
  unfold CarrierReduces
  ext1
  exact reduce_of_twists _ _ _ _ _ _ ((uM.tensor uA).tensor uH).U ((uM.tensor (uX.tensor uA)).tensor uH).U
    ((uM.tensor (uA.tensor uX)).tensor uH).U ((uM.tensor uA).tensor uH).adj_mul
    ((uM.tensor (uX.tensor uA)).tensor uH).mul_adj ((uM.tensor (uA.tensor uX)).tensor uH).adj_mul
    ((uM.tensor (uA.tensor uX)).tensor uH).mul_adj hL hM hR

end WordPadding

end SymPlGH.Evaluation.Odd.Fine
