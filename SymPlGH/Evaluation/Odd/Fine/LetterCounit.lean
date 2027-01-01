module

public import SymPlGH.Evaluation.Odd.Fine.LetterProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# A retraction of the unit of an opened letter (the proof of Lemma 15.16)

Lemma 15.16 and its proof (the unit of `N` is used to evaluate the seed
identity; the field `split : N.unit ≫ e = 1` of the one-shore data). The unit of the opened letter of a
carrier with natural product `μ` and unit `u` is the unit comparison followed by `F(u)`
(`letterUnit_eq`), so `η η^* = ‖u‖² 1` (`letterUnit_norm`) and `‖u‖⁻² η^*` is a retraction of the unit
(`letterRetract`, `letterRetract_split`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
  {μ : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ} (hS : SpecialDaggerFrobeniusMatrix μ u 1)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- The squared norm of the unit vector. -/
abbrev unitNormSq (u : Matrix Y Unit ℂ) : ℂ := (uᴴ * u) () ()

/-- A nonzero column has nonzero squared norm. -/
theorem unitNormSq_ne_zero {u : Matrix Y Unit ℂ} (hu : u ≠ 0) : unitNormSq u ≠ 0 := by
  intro h
  apply hu
  have hsum : ∑ y, star (u y ()) * u y () = 0 := by
    simpa [unitNormSq, Matrix.mul_apply] using h
  have hre : ∀ y, star (u y ()) * u y () = (Complex.normSq (u y ()) : ℂ) := by
    intro y; exact Complex.normSq_eq_conj_mul_self.symm
  simp only [hre] at hsum
  have hreal : ∑ y, Complex.normSq (u y ()) = 0 := by exact_mod_cast hsum
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (u y ()))).mp hreal
  ext y ⟨⟩
  exact Complex.normSq_eq_zero.mp (hzero y (Finset.mem_univ _))

variable (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u)
  (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (passU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))

include passU in
/-- **`η η^* = ‖u‖² 1`** for the opened letter. -/
theorem letterUnit_norm :
    (letterAlg R P hS hV hp hμ hu pass).unit ≫ BimCat.adj (letterAlg R P hS hV hp hμ hu pass).unit =
      unitNormSq u • 𝟙 _ := by
  have hc : carrierHom R hV hp hu passU pass ≫ BimCat.adj (carrierHom R hV hp hu passU pass) =
      unitNormSq u • 𝟙 _ := by
    apply BimCat.mat_injective
    rw [BimCat.mat_comp, BimCat.mat_adj, mat_carrierHom, BimCat.mat_smul, BimCat.mat_id]
    exact (by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
      simp [Matrix.one_apply, kroneckerMap_apply, unitNormSq, Matrix.smul_apply] :
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ u)ᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ u) =
        unitNormSq u • (1 : Matrix (Fin r × Unit) (Fin r × Unit) ℂ))
  have key : ((unitCarrierIso R hV hp passU).hom ≫ carrierHom R hV hp hu passU pass) ≫
      BimCat.adj ((unitCarrierIso R hV hp passU).hom ≫ carrierHom R hV hp hu passU pass) =
      unitNormSq u • 𝟙 _ := by
    rw [SymPlGH.Decision.Spaces.Pair.BimWordRealization.adj_comp]
    have hU : BimCat.adj (unitCarrierIso R hV hp passU).hom = (unitCarrierIso R hV hp passU).inv := rfl
    rw [hU]
    simp only [Category.assoc]
    rw [reassoc_of% hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rw [letterUnit_eq R P hS hV hp hμ hu pass passU]
  exact key

/-- **A retraction of the unit** of the opened letter. -/
def letterRetract : (letterAlg R P hS hV hp hμ hu pass).obj ⟶ 𝟙_ _ :=
  (unitNormSq u)⁻¹ • BimCat.adj (letterAlg R P hS hV hp hμ hu pass).unit

include passU in
/-- For a nonzero unit, the unit of the opened letter followed by the letter retraction is the
    identity. -/
theorem letterRetract_split (hne : u ≠ 0) :
    (letterAlg R P hS hV hp hμ hu pass).unit ≫ letterRetract R P hS hV hp hμ hu pass = 𝟙 _ := by
  unfold letterRetract
  rw [Linear.comp_smul, letterUnit_norm R P hS hV hp hμ hu pass passU, smul_smul,
    inv_mul_cancel₀ (unitNormSq_ne_zero hne), one_smul]

end SymPlGH.Evaluation.Odd.Fine
