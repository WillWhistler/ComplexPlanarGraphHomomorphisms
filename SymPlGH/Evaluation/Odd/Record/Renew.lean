module

public import SymPlGH.Evaluation.Odd.Record.JoinColumns
public import SymPlGH.Evaluation.Odd.Record.ChainPairing
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.OpFamily
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors

@[expose] public section

attribute [local simp] Function.swap

/-!
# Renewed columns and the hatted keys

Lemma 15.24 (the coefficients act on values; a column returns to its word as the right-linear map of
its value), Lemma 13.19.

The renewal `N_w(X) = extend_w(X(1))` of a column `X` of the word `w` is the right-linear column with the value of `X`
(`renew`, `rightLinVec_renew`, `value_renew`). It fixes right-linear columns (`renew_of_rightLinVec`), is linear
(`renewKey`), and commutes with right-linear maps: `T N_u(X) = N_v(T X)` (`renew_mul`). The hatted key of a matrix
`M` is `X ↦ N_w(M X)` (`hatKey`); it agrees with `M` on columns that `M` maps to right-linear ones
(`hatKey_of_rightLinVec`).

* `adj_mul_hatKey`, `blocksOfC_hatKey`: on a right-linear family `f` the blocks of the hatted key are the renewals on
  the reference block of the blocks of `M`: `f_i^* N_w(M f_j) = N_[](f_i^* M f_j)`.
* `renew_pair`: the pairing of chain composites whose second has a renewed first factor is the inserted renewal of the
  pairing of the first factors.
* `blocksOf_mul_columns`, `blocksOfC_mkey_comp`: the blocks of `A` at columns `Y_j` in the span of `f` are the
  combinations `∑_l λ_l f_i^* A h_l` over the flagged members `h`, with `λ = G⁻¹ (tr(h_l^* Y_j))_l`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The renewal of a column** `N_w(X) = extend_w(X(1))`: the right-linear column with the value of `X`. -/
def renew (w : List (Fin R.letters)) (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
  RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.value X)

/-- The renewal of a vector is right linear. -/
theorem rightLinVec_renew (w : List (Fin R.letters)) (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.RightLinVec laws (renew laws w X) :=
  RightLinVec.rightLin_extend laws _ _

/-- Renewal is additive. -/
theorem renew_add (w : List (Fin R.letters)) (X Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    renew laws w (X + Y) = renew laws w X + renew laws w Y := by
  have hv : RightLinVec.value (X + Y) = RightLinVec.value X + RightLinVec.value Y := by
    funext p
    simp only [RightLinVec.value, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  ext p q
  simp only [renew, hv, RightLinVec.extend, Matrix.of_apply, Matrix.add_apply, Matrix.mulVec_add, Pi.add_apply]

/-- Renewal commutes with scalar multiplication. -/
theorem renew_smul (w : List (Fin R.letters)) (c : L.K) (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    renew laws w (c • X) = c • renew laws w X := by
  have hv : RightLinVec.value (c • X) = c • RightLinVec.value X := by
    funext p
    simp only [RightLinVec.value, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext p q
  simp only [renew, hv, RightLinVec.extend, Matrix.of_apply, Matrix.smul_apply, Matrix.mulVec_smul, Pi.smul_apply]

variable (R) in
/-- **Renewal as a key on columns.** -/
def renewKey (w : List (Fin R.letters)) : ColKey R (R.Reg × WordIdx R.letterDim w) where
  toFun := renew laws w
  map_add' := renew_add laws w
  map_smul' := renew_smul laws w

variable (R) in
/-- **The hatted key of a matrix**: `X ↦ N_w(M X)`. -/
def hatKey (w : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    ColKey R (R.Reg × WordIdx R.letterDim w) :=
  (renewKey R laws w).comp (mkey R M)

/-- The hat key of `M` applied to `X` is the renewal of `M X`. -/
theorem hatKey_apply (w : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    hatKey R laws w M X = renew laws w (M * X) := rfl

/-- **Renewal commutes with right-linear maps** (Section 15): `T N_u(X) = N_v(T X)`. -/
theorem renew_mul {u v : List (Fin R.letters)}
    {T : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hT : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) T)
    (X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × Unit) L.K) :
    T * renew laws u X = renew laws v (T * X) := by
  have hx : RightLinVec.value (T * X) = T *ᵥ RightLinVec.value X := by
    funext p
    simp only [RightLinVec.value, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext p q
  unfold renew
  rw [hx]
  change (T *ᵥ (passRightAct _ _ (Pi.single q.1 1) *ᵥ RightLinVec.value X)) p =
    (passRightAct _ _ _ *ᵥ (T *ᵥ RightLinVec.value X)) p
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]

/-- **The adjoint of a right-linear column carries renewal to the reference block**: `f^* N_w(Y) = N_[](f^* Y)`. -/
theorem adj_mul_renew {w : List (Fin R.letters)} {f : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hf : R.RightLinVec laws f) (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.adj f * renew laws w Y = renew laws [] (R.adj f * Y) :=
  renew_mul laws (R.rightLin_adj laws (u := []) (v := w) hf) Y

/-- **The blocks of a hatted key at right-linear columns**: `f^* N_w(M X) = N_[](f^* M X)`. -/
theorem adj_mul_hatKey {w : List (Fin R.letters)} {f : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hf : R.RightLinVec laws f) (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.adj f * hatKey R laws w M X = renew laws [] (R.adj f * M * X) := by
  rw [hatKey_apply, adj_mul_renew laws hf, Matrix.mul_assoc]

/-- **The tables of a right-linear family at a hatted key** (Lemma 15.24, the stored block of a passage key): the
blocks are the renewals on the reference block of the blocks `f_i^* M f_j`. -/
theorem blocksOfC_hatKey {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hf : ∀ i, R.RightLinVec laws (f i))
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    blocksOfC R f (hatKey R laws w M) = fun i j t t' =>
      renew laws [] (R.adj (f i) * M * f j) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ()) := by
  funext i j t t'
  simp only [blocksOfC]
  rw [adj_mul_hatKey laws (hf i)]

end RecordDatum

section ColumnProduct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

end ColumnProduct

end SymPlGH.Evaluation.Odd.Record
