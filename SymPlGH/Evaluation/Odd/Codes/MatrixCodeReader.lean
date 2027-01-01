module

public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeFamily
public import SymPlGH.Evaluation.Frames.CarrierCoupons
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Natural dagger actions of the codes on a carrier, in coordinates (Lemma 13.19)

Lemma 13.19, opened points: a reader which is a natural dagger action of a code
splits a strand into orthogonal bimodule projections `Θ_i` summing to identity. Physically, an
action of the code `s` on a carrier `Y` is a matrix `ρ : Y ← H_s ⊗ Y`; the operator of a vector
`v` of the code is `act ρ v = ρ (v ⊗ 1)`. The action is a dagger representation of the Frobenius
algebra (`act (m (u ⊗ v)) = act u act v`, `act η = 1`, `(act u)† = act u^♯` with the involution
`u^♯ = (u† ⊗ 1) m† η` of the dagger Frobenius algebra), natural for the passage of every code `t`:
passing `t` through the action equals passing `t` through `H_s` and then through `Y`, then acting.

In the coordinates of the code `s` the projections `act (e_x)` of the copied idempotents form a
`CodeFamily.Reader` of the compressed carrier (`MatrixCodeFamily.Reader.reader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

section Act

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- The vector `v` placed on the first leg of `H ⊗ Y`, `v ⊗ 1`. -/
def placeVec (Y : Type) [DecidableEq Y] (v : Matrix H Unit ℂ) : Matrix (H × Y) Y ℂ :=
  Matrix.of fun p y => v p.1 () * if p.2 = y then 1 else 0

/-- The operator of the vector `v` under the action `ρ`, `ρ (v ⊗ 1)`. -/
def act (ρ : Matrix Y (H × Y) ℂ) (v : Matrix H Unit ℂ) : Matrix Y Y ℂ := ρ * placeVec Y v

/-- Placing vectors is additive over finite sums. -/
theorem placeVec_sum {ι : Type} (S : Finset ι) (v : ι → Matrix H Unit ℂ) :
    placeVec Y (∑ i ∈ S, v i) = ∑ i ∈ S, placeVec Y (v i) := by
  ext p y
  simp [placeVec, Matrix.sum_apply]

/-- The action is additive over finite sums. -/
theorem act_sum (ρ : Matrix Y (H × Y) ℂ) {ι : Type} (S : Finset ι) (v : ι → Matrix H Unit ℂ) :
    act ρ (∑ i ∈ S, v i) = ∑ i ∈ S, act ρ (v i) := by
  rw [act, placeVec_sum, Matrix.mul_sum]
  rfl

/-- The action of the zero vector is zero. -/
theorem act_zero (ρ : Matrix Y (H × Y) ℂ) : act ρ (0 : Matrix H Unit ℂ) = 0 := by
  have h := act_sum ρ (∅ : Finset Unit) (fun _ => (0 : Matrix H Unit ℂ))
  simpa using h

end Act

section Columns

variable {k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The basis vector `x` placed on the first leg of `ℂ^k ⊗ Y`. -/
def placeCol (Y : Type) [DecidableEq Y] (x : Fin k) : Matrix (Fin k × Y) Y ℂ :=
  Matrix.of fun p y => if p.1 = x then (if p.2 = y then 1 else 0) else 0

/-- `A ⊗ₖ B` applied to a placed column. -/
theorem kronecker_mul_placeCol (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix Y Y ℂ) (x : Fin k) :
    (A ⊗ₖ B) * placeCol Y x = ∑ x', A x' x • (placeCol Y x' * B) := by
  ext ⟨x0, y⟩ y'
  simp [Matrix.mul_apply, Fintype.sum_prod_type, placeCol,
    Matrix.sum_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]

end Columns

namespace MatrixCode

variable (K : MatrixCode)

/-- The involution of the dagger Frobenius algebra, `u^♯ = (u† ⊗ 1) m† η`. -/
def frobStar (u : Matrix K.H Unit ℂ) : Matrix K.H Unit ℂ :=
  Matrix.of fun h2 _ => ∑ h, star (u h ()) * (K.mᴴ * K.η) (h, h2) ()

namespace Coordinates

variable {K} (B : K.Coordinates)

/-- The cup of a code is the sum of the column tensors of its block units. -/
theorem cup_eq : K.mᴴ * K.η = ∑ a, columnTensor (B.e a) (B.e a) := by
  rw [← B.sum, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun a _ => B.copy a

/-- The copied idempotents are fixed by the involution. -/
theorem frobStar_e (x : Fin B.k) : K.frobStar (B.e x) = B.e x := by
  ext h2 u
  have orth (a : Fin B.k) : ∑ h, star (B.e x h ()) * B.e a h () = if x = a then 1 else 0 := by
    have := B.orth x a
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  simp only [frobStar, Matrix.of_apply, B.cup_eq, Matrix.sum_apply, columnTensor_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, orth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Coordinates

end MatrixCode

namespace MatrixCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : MatrixCodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A natural dagger action of the code `s` on a carrier** (Lemma 13.19, opened points). -/
structure Reader (C : F.Carrier Y) (s : σ) where
  ρ : Matrix Y ((F.code s).H × Y) ℂ
  mul : ∀ u v, act ρ ((F.code s).m * columnTensor u v) = act ρ u * act ρ v
  unit : act ρ (F.code s).η = 1
  dagger : ∀ u, (act ρ u)ᴴ = act ρ ((F.code s).frobStar u)
  /-- Naturality for the passage of every code `t`. -/
  natural : ∀ t, C.pass t * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ ρ) =
    (ρ ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * successiveCarrierPassage (F.T t s) (C.pass t)

namespace Reader

variable {C : F.Carrier Y} {s : σ} (R : Reader C s)

/-- The action in the coordinates of `s`. -/
def ρc : Matrix Y (Fin (F.B s).k × Y) ℂ := R.ρ * ((F.B s).iota ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The projection of the point `x` of the code `s`. -/
def proj (x : Fin (F.B s).k) : Matrix Y Y ℂ := act R.ρ ((F.B s).e x)

/-- The point projection at `x` is the reader applied to the placed column of `x`. -/
theorem proj_eq (x : Fin (F.B s).k) : R.proj x = R.ρc * placeCol Y x := by
  rw [proj, act, ρc, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext ⟨h, y⟩ y'
  simp only [placeVec, placeCol, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, MatrixCode.Coordinates.iota, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]
  simp [Finset.sum_ite_eq']

/-- Naturality with the passing code compressed. -/
theorem natural_probe (t : σ) :
    C.cpass t * ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ R.ρ) =
      (R.ρ ⊗ₖ (1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ)) *
        successiveCarrierPassage ((F.B t).probePass (F.T t s)) (C.cpass t) := by
  have N := MatrixPassNatural.successiveCarrier
    ((F.B t).probePass_natural (F.laws t s).support) ((F.B t).probePass_natural (C.laws t).support)
  unfold MatrixPassNatural at N
  calc C.cpass t * ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ R.ρ)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ (F.B t).iotaᴴ) *
          (C.pass t * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ R.ρ)) *
          ((F.B t).iota ⊗ₖ (1 : Matrix ((F.code s).H × Y) ((F.code s).H × Y) ℂ)) := by
        rw [Carrier.cpass, MatrixCode.Coordinates.probePass]
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (F.B t).iotaᴴ) *
          (R.ρ ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) *
          (successiveCarrierPassage (F.T t s) (C.pass t) *
            ((F.B t).iota ⊗ₖ (1 : Matrix ((F.code s).H × Y) ((F.code s).H × Y) ℂ))) := by
        rw [R.natural t]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (F.B t).iotaᴴ) *
          (R.ρ ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) *
          (((1 : Matrix ((F.code s).H × Y) ((F.code s).H × Y) ℂ) ⊗ₖ (F.B t).iota) *
            successiveCarrierPassage ((F.B t).probePass (F.T t s)) (C.cpass t)) := by
        rw [N]
        rfl
    _ = _ := by
        rw [← Matrix.mul_assoc]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_one, (F.B t).iota_isometry]

/-- Naturality with both codes compressed. -/
theorem natural_coord (t : σ) :
    C.cpass t * ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ R.ρc) =
      (R.ρc ⊗ₖ (1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ)) *
        successiveCarrierPassage (F.cross t s) (C.cpass t) := by
  have slide : successiveCarrierPassage ((F.B t).probePass (F.T t s)) (C.cpass t) *
      ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ ((F.B s).iota ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (((F.B s).iota ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ)) *
        successiveCarrierPassage (F.cross t s) (C.cpass t) := by
    rw [matrixCarrierNaturality_iff_block]
    intro a c
    rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage,
      Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, F.probePass_slide t s, Matrix.mul_one,
      Matrix.one_mul]
  calc C.cpass t * ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ R.ρc)
      = C.cpass t * ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ R.ρ) *
          ((1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ) ⊗ₖ ((F.B s).iota ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ρc]
    _ = (R.ρ ⊗ₖ (1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ)) *
          (((F.B s).iota ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix (Fin (F.B t).k) (Fin (F.B t).k) ℂ)) *
          successiveCarrierPassage (F.cross t s) (C.cpass t) := by
        rw [R.natural_probe t, Matrix.mul_assoc, slide, ← Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ρc]

/-- The point projections of a reader are Hermitian. -/
theorem proj_herm (x : Fin (F.B s).k) : (R.proj x).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [proj, R.dagger, (F.B s).frobStar_e]

/-- The point projections of a reader are orthogonal idempotents. -/
theorem proj_orth (x x' : Fin (F.B s).k) :
    R.proj x * R.proj x' = if x = x' then R.proj x else 0 := by
  rw [proj, proj, ← R.mul, (F.B s).prod]
  split_ifs
  · rfl
  · exact act_zero R.ρ

/-- The point projections of a reader sum to one. -/
theorem proj_sum : ∑ x, R.proj x = 1 := by
  simp only [proj]
  rw [← act_sum, (F.B s).sum, R.unit]

/-- The point projections are natural for the code passages through the carrier, up to the
    coordinate crossing. -/
theorem proj_natural (t : σ) (a c : Fin (F.B t).k) (x : Fin (F.B s).k) :
    passageBlock (C.cpass t) a c * R.proj x =
      ∑ b, ∑ x', passageBlock (F.cross t s) b c x' x • (R.proj x' * passageBlock (C.cpass t) a b) := by
  have blocks := (matrixCarrierNaturality_iff_block _ _ _).1 (R.natural_coord t) a c
  rw [passageBlock_successiveCarrierPassage] at blocks
  calc passageBlock (C.cpass t) a c * R.proj x
      = passageBlock (C.cpass t) a c * R.ρc * placeCol Y x := by rw [proj_eq, Matrix.mul_assoc]
    _ = R.ρc * ((∑ w, passageBlock (F.cross t s) w c ⊗ₖ passageBlock (C.cpass t) a w) *
          placeCol Y x) := by rw [blocks, Matrix.mul_assoc]
    _ = R.ρc * ∑ w, ∑ x', passageBlock (F.cross t s) w c x' x •
          (placeCol Y x' * passageBlock (C.cpass t) a w) := by
        rw [Matrix.sum_mul]
        simp only [kronecker_mul_placeCol]
    _ = _ := by
        simp only [Matrix.mul_sum, Matrix.mul_smul, proj_eq, Matrix.mul_assoc]

/-- **The reader of the compressed carrier** (Lemma 13.19). -/
def reader : CodeFamily.Reader (F := F.codeFamily) C.carrier s where
  proj := R.proj
  herm := R.proj_herm
  orth := R.proj_orth
  sum := R.proj_sum
  natural := R.proj_natural

end Reader

end MatrixCodeFamily

end SymPlGH.Evaluation.Odd.Codes
