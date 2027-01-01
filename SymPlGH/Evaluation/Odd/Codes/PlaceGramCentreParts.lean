module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentreColumns
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramClosureMiddle
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentrePoints

/-!
# The centre data of counted passed columns from its parts (Lemma 15.17)

See Lemma 15.17.

`CentreCounted.ofParts` assembles `CentreCounted R σ F b` from:
* the first marginal `σ_z = Σ_h f_(h z) R_h`;
* the points `w_a = e z_a` of the centre under an idempotent `e` of its range with `e η = e` (`FrobCode.relPoints`), for
  matrix units of the centre, an associative product and the head `σ(e) = F`;
* the closure through the first passage (`closure_of_middle`): passed slices `R_h = Σ_l Q_l (S_(l h) ⊗ 1)`, `U = g gᴴ`
  for the columns `g = f w` commuting with the passage, the middle identity, a self-adjoint head, self-adjoint
  point actions and `k` real;
* the count `N k b = tr F` of the points acting nonzero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {H Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  {Z : FrobCode}

/-- **The centre data of counted passed columns from its parts.** -/
def CentreCounted.ofParts (R : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (σ : Matrix (Y₁ × Y₂) (Z.H × (Y₁ × Y₂)) ℂ)
    (F : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (b : ℂ)
    (hmul : ∀ z z', placeSlice σ z * placeSlice σ z' = ∑ g, Z.m g (z, z') • placeSlice σ g)
    (f : Matrix H Z.H ℂ) (hmarg : ∀ z, placeSlice σ z = colAct R f z)
    (MU : SymPlGH.CopyPartition.EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) Z.P Z.m Z.η) (e : Z.H → ℂ)
    (hassoc : ∀ x y w : Z.H → ℂ, Z.vmul (Z.vmul x y) w = Z.vmul x (Z.vmul y w))
    (hPe : Z.P *ᵥ e = e) (hee : Z.vmul e e = e) (hunit : Z.vmul e (fun h => Z.η h ()) = e)
    (hhead : centreAct σ e = F)
    (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (S : H → H → Matrix Y₁ Y₁ ℂ)
    (hR : ∀ h, R h = ∑ l, Q l * (S l h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    {k : ℂ} (hk : k ≠ 0) (hkr : star k = k) (hF : Fᴴ = F)
    (hherm : ∀ a, (centreAct σ (FrobCode.relPoints MU e a))ᴴ = centreAct σ (FrobCode.relPoints MU e a))
    (hS : ∀ j h, ∑ l, (centreColumns f (FrobCode.relPoints MU e) * (centreColumns f (FrobCode.relPoints MU e))ᴴ) l h •
        S j l =
      ∑ l, (centreColumns f (FrobCode.relPoints MU e) * (centreColumns f (FrobCode.relPoints MU e))ᴴ) j l • S l h)
    (hmid : ∀ l B, ∑ j, (centreColumns f (FrobCode.relPoints MU e) *
        (centreColumns f (FrobCode.relPoints MU e))ᴴ) j l * (F * Q j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      k * (F * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace)
    (hcount : ((Finset.univ.filter fun a => centreAct σ (FrobCode.relPoints MU e a) ≠ 0).card : ℂ) * (k * b) =
      F.trace) :
    CentreCounted R σ F b where
  f := f
  marg := hmarg
  J := Fin MU.blocks
  w := FrobCode.relPoints MU e
  orth := FrobCode.relPoints_orth hassoc hPe hee
  e := e
  head := hhead
  under := FrobCode.relPoints_under hassoc hPe hee
  sum := FrobCode.relPoints_sum hunit
  k := k
  hk := hk
  closure h := by
    have hc := closure_of_middle R Q S hR F (centreColumns f (FrobCode.relPoints MU e)) hkr hF
      (fun a => by rw [colAct_centre f hmarg]; exact hherm a)
      (centreColumns_under hmul f hmarg _ e hhead (FrobCode.relPoints_under hassoc hPe hee)) hS hmid h
    simpa only [colAct_centre f hmarg] using hc
  count := hcount

end SymPlGH.Evaluation.Odd.Codes
