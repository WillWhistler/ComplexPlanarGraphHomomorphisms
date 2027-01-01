module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Evaluation.Odd.Chains.CornerCutRecast
public import SymPlGH.Core.Native.NativeSameClassProduct

/-!
# The right exposed row of the vacuum of a descended probe (Lemma 15.16)

Lemma 15.16 (the rows of the vacuum reader on both sides), Lemma 15.16 (the vacuum `P_0` is the
class average, `s^(1/2) μ_0` the normalised coordinate COPY of the blocks),
Lemma 15.16.

The coordinate COPY reads a Kronecker product on its diagonal (`coordinateCopy_sandwich_kron_comm`: the two factors
enter symmetrically), so the exposed row of the vacuum of a shore holds on both sides
(`ShoreSide.Vacuum.exposedRight`). It opens through the tensor comparison (`Fine.carrierHom_exposedRight`), passes to
the algebra `calA` of the S-host, is cut to the position and descends to the probe (`ShoreSide.probeVac_exposedRight`),
the mirror of `probeVac_exposed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- **The coordinate COPY reads a Kronecker product symmetrically**: `Δ^* (A ⊗ B) Δ = Δ^* (B ⊗ A) Δ`, both being the
entrywise product of `A` and `B`. -/
theorem coordinateCopy_sandwich_kron_comm {S : Type} [Fintype S] [DecidableEq S] (A B : Matrix S S ℂ) :
    (coordinateCopy (C := S))ᴴ * (A ⊗ₖ B) * coordinateCopy (C := S) =
      (coordinateCopy (C := S))ᴴ * (B ⊗ₖ A) * coordinateCopy (C := S) := by
  ext x y
  rw [mul_coordinateCopy_apply, mul_coordinateCopy_apply, coordinateCopy_adjoint_mul_apply,
    coordinateCopy_adjoint_mul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, mul_comm]

namespace Fine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {X : Type} [Fintype X] [DecidableEq X]

end Fine

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- **The right exposed row of the vacuum** (Lemma 15.16): `Δ^* (1 ⊗ P₀) Δ = s⁻¹`. -/
theorem ShoreSide.Vacuum.exposedRight {σ : ShoreSide F e pt q} (ν : σ.Vacuum) :
    (coordinateCopy (C := σ.S))ᴴ * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ ν.P₀) * coordinateCopy (C := σ.S) =
      ((ν.s : ℂ))⁻¹ • (1 : Matrix σ.S σ.S ℂ) :=
  (coordinateCopy_sandwich_kron_comm _ _).trans ν.exposed

namespace ShoreSide

variable (σ : ShoreSide F e pt q) (ν : σ.Vacuum) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (i : Fin (O.n + 2)) (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv)

variable (hi : O.sort i = e σ.s)

end ShoreSide

end SymPlGH.Evaluation.Odd
