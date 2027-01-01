module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the fine algebra inside the neutral algebra (Lemma 15.17, Lemma 15.16)

Lemma 15.17 (`𝒜 := F(D_L)`, a unital subalgebra through `F(J_L)`, and `z_c N z_c = 𝒜_c`), and Lemma 15.16
(`A := pNp = p𝒜`).

* `openedIsometry`: the opening `F(J) : F(P) → F(Q)` of a natural isometry `J : P → Q` of carriers
  (`Jᴴ J = 1`) is an isometry of bimodules (`openedIsometry_iso`);
* `neutralCornerIncl k J`: for an isometry `k : E → F(D_L)` onto the corner `p calA`, the inclusion
  `iA = k ≫ F(J_L) : E → N = F(A_L)` of the corner into the neutral algebra, an isometry
  (`neutralCornerIncl_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The opening of a natural isometry of carriers** (Lemma 13.19). -/
def openedIsometry {J : Matrix Z Y ℂ} (hJ : CodeFamily.Carrier.Hom P Q J) (passP passQ) :
    (carrierData R P hV hp passP).letter ⟶ (carrierData R Q hV hp passQ).letter :=
  carrierHom R hV hp hJ passP passQ

/-- The opening of an isometric carrier map is an isometry. -/
theorem openedIsometry_iso {J : Matrix Z Y ℂ} (hJ : CodeFamily.Carrier.Hom P Q J) (hJiso : Jᴴ * J = 1)
    (passP passQ) :
    openedIsometry R hV hp hJ passP passQ ≫ BimCat.adj (openedIsometry R hV hp hJ passP passQ) = 𝟙 _ := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id]
  unfold openedIsometry
  rw [mat_carrierHom]
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ J) = 1
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJiso,
    one_kronecker_one]

/-- **The corner `p calA` inside `N`** (Lemma 15.17, Lemma 15.16): an isometry `k : E → F(D_L)` onto
the corner followed by the opened inclusion `F(J_L) : F(D_L) → F(A_L)`. -/
def neutralCornerIncl {J : Matrix Z Y ℂ} (hJ : CodeFamily.Carrier.Hom P Q J) (passP passQ)
    {E : BimCat (cornerRefFrobenius hV)} (kE : E ⟶ (carrierData R P hV hp passP).letter) :
    E ⟶ (carrierData R Q hV hp passQ).letter :=
  kE ≫ openedIsometry R hV hp hJ passP passQ

/-- **The corner inclusion is an isometry.** -/
theorem neutralCornerIncl_iso {J : Matrix Z Y ℂ} (hJ : CodeFamily.Carrier.Hom P Q J) (hJiso : Jᴴ * J = 1)
    (passP passQ) {E : BimCat (cornerRefFrobenius hV)} (kE : E ⟶ (carrierData R P hV hp passP).letter)
    (hk : kE ≫ BimCat.adj kE = 𝟙 E) :
    neutralCornerIncl R hV hp hJ passP passQ kE ≫ BimCat.adj (neutralCornerIncl R hV hp hJ passP passQ kE) = 𝟙 E := by
  apply BimCat.mat_injective
  have h1 := congrArg BimCat.mat (openedIsometry_iso R hV hp hJ hJiso passP passQ)
  have h2 := congrArg BimCat.mat hk
  simp only [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id] at h1 h2 ⊢
  unfold neutralCornerIncl
  simp only [BimCat.mat_comp, conjTranspose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.mat (openedIsometry R hV hp hJ passP passQ))ᴴ, h1,
    Matrix.one_mul, h2]

end SymPlGH.Evaluation.Odd.Fine
