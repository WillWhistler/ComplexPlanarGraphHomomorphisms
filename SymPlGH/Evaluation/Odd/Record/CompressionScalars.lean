module

public import SymPlGH.Evaluation.Odd.Fine.OpenedCompression

/-!
# Scalar multiples of bimodule matrices and of their compressions (Lemma 13.19 and Theorem 15.22)

Lemma 13.19 (the maps of the opened category are restrictions of actual bimodule maps), Theorem 15.22.

For two opened carriers `D₁`, `D₂` at a component of the reference, a bimodule matrix `g` stays one under scalars
(`isBimMat_smul`), and the compression of `c • g` is `c` times the compression of `g` (`cmpHom_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains

/-- **A bimodule matrix stays one under scalars.** -/
theorem isBimMat_smul {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
    {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
    {D₁ D₂ : OpenedCarrierData laws std hV hp} {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ}
    (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) (c : ℂ) : OpenedCarrierData.IsBimMat D₁ D₂ (c • g) :=
  ⟨fun A hA => by rw [Matrix.smul_mul, Matrix.mul_smul, hg.1 A hA],
    fun T hT => by rw [Matrix.smul_mul, Matrix.mul_smul, hg.2 T hT]⟩

/-- **The compression of a scalar multiple** is the scalar multiple of the compression. -/
theorem cmpHom_smul {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
    {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
    {D₁ D₂ : OpenedCarrierData laws std hV hp} {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ}
    (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) (c : ℂ) :
    OpenedCarrierData.cmpHom (c • g) (isBimMat_smul hg c) = c • OpenedCarrierData.cmpHom g hg := by
  apply BimCat.mat_injective
  rw [BimCat.mat_smul, OpenedCarrierData.mat_cmpHom, OpenedCarrierData.mat_cmpHom, Matrix.mul_smul,
    Matrix.smul_mul]
  rfl

end SymPlGH.Evaluation.Odd.Record
