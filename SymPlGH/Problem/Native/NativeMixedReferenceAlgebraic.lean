module

public import SymPlGH.Core.MixedReferenceAlgebraic
public import SymPlGH.Problem.Original.OriginalBankGroupedReferencePort

/-!
# Algebraic coefficients of the actual mixed reference

Contract each marked atom table against its occupied charts
and divide by its own nonzero field payment. The resulting
self and mixed tables are those of the physical reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

private theorem exactFieldMatrix_algebraic {X Y : Type}
    (F : PlanarCounting.Statement.ExactFieldPresentation) (embed : F.K →+* ℂ)
    (T : Matrix X Y F.K) : HasAlgebraicEntries (T.map embed) := by
  let _ := F.numberField
  intro i j
  exact (IsAlgebraic.of_finite ℚ (T i j)).algHom embed.toRatAlgHom

namespace NativeProbeExchange

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {embed : P.field.K →+* ℂ} {u : Fin a → Bool} {v : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  (E : NativeProbeExchange R embed u v J K)

/-- The paid physical exchange determines every algebraic entry
in the original occupied code pair, in both supplying charts. -/
theorem exchange_algebraic
    (left : HasAlgebraicEntries J) (right : HasAlgebraicEntries K)
    (leftIso : Jᴴ*J=1) (rightIso : Kᴴ*K=1) : HasAlgebraicEntries E.exchange := by
  let A₀ := orderedProductChart J K
  let B₀ := orderedProductChart K J
  let T := E.placement.table.map embed
  have aIso : A₀ᴴ*A₀=1 := orderedProductChart_isometry J K leftIso rightIso
  have bIso : B₀ᴴ*B₀=1 := orderedProductChart_isometry K J rightIso leftIso
  have aAlg : HasAlgebraicEntries A₀ := (left.kronecker right).submatrix _ _
  have bAlg : HasAlgebraicEntries B₀ := (right.kronecker left).submatrix _ _
  have coeff := (bAlg.conjTranspose.mul (exactFieldMatrix_algebraic P.field embed E.placement.table)).mul aAlg
  have normalized : B₀ᴴ * T * A₀ = embed E.scale • E.exchange := by
    have tRead : T = embed E.scale • (B₀ * E.exchange * A₀ᴴ) := E.read
    rw [tRead,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    calc
      _ = (B₀ᴴ * B₀) * E.exchange * (A₀ᴴ * A₀) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [bIso,aIso,Matrix.one_mul,Matrix.mul_one]
  have paid : HasAlgebraicEntries (embed E.scale • E.exchange) := by
    rw [← normalized]
    exact coeff
  intro i j
  have s : IsAlgebraic ℚ (embed E.scale) :=
    (exactFieldMatrix_algebraic P.field embed (Matrix.of fun (_ _ : Unit) => E.scale)) () ()
  have live : embed E.scale ≠ 0 := (map_ne_zero embed).mpr E.scaleLive
  have entry : IsAlgebraic ℚ ((embed E.scale)⁻¹ * (embed E.scale * E.exchange i j)) :=
    s.inv.mul (paid i j)
  rwa [← mul_assoc,inv_mul_cancel₀ live,one_mul] at entry

end NativeProbeExchange

namespace NativeRegularBankFactor

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I A Source : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} (L : NativeRegularBankFactor D side colour Source A)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm

end NativeRegularBankFactor

end SymPlGH.TwoSorted
