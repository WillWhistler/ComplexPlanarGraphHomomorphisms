module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeColumn
public import SymPlGH.Evaluation.Odd.Record.LiftedProbeRows
public import SymPlGH.Evaluation.Odd.Record.TwistRootTerm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The probe rows of a twisted right-linear matrix and its doubled test

Section 14 (the test `M_λ = t_λ* S_λ t_λ`: on nonzero rows positive exactly for parallel rows
of one summand), Lemma 14.37, read in
the labelled frame of Section 14: the value of a node at a right lift twists the left
multiplications by its stored list `α_g A_t` and is right linear.

Let `V` be a matrix between two typed words that twists the left multiplications by a unitary automorphism `φ` of the
frame product (`TwistedBy φ V`) and commutes with the right action. At an output selected word `sv` of lines and an
output column `c`, write `D r_c` for the column at the first matrix unit of `c` of its doubled test `D = Y* Y`,
`Y = S_sv V` (`dTestM`).

* `MultLines.mrowAt_doubled`: **every product of two entries of the probe row is a reading of the doubled test**, with
  the matrix units of the line moved to the input through `φ*`;
* `MultLines.mrow_smul_of_col`, `MultLines.col_smul_of_mrow`: **two matrices of one twist have parallel probe rows of
  one summand exactly when their doubled tests have parallel columns**;
* `MultLines.leftOf_eq_of_colM_smul`: parallel nonzero columns have one left block at the column;
* `MultLines.colM_ne_zero_iff_mrowAt`: **the column is nonzero exactly when the probe row is**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable (laws : R.Laws)

/-- **The doubled test of a matrix at a selected word** (Lemma 12.7): `Y* Y`, `Y` the matrix
followed by the readers of the
selected word. -/
def dTestM {u v : List (Fin R.letters)} (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (sv : SelWord R) : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  R.adj (R.selAt laws v (R.posOf sv) * V) * (R.selAt laws v (R.posOf sv) * V)

include laws in
/-- **A multiplicative matrix is multiplicative on products.** -/
theorem mulVec_prod_of_mulHom {φ : Matrix R.Reg R.Reg L.K} (hm : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (x y : R.Reg → L.K) : φ *ᵥ R.prod x y = R.prod (φ *ᵥ x) (φ *ᵥ y) := by
  rw [R.prod_eq_leftMul_mulVec, R.prod_eq_leftMul_mulVec, Matrix.mulVec_mulVec, ← R.leftMulR_eq laws,
    R.leftMul_of_mul_eq laws hm, ← Matrix.mulVec_mulVec, R.leftMulR_eq laws]

/-- **The inverse of a unitary automorphism of the frame product is multiplicative.** -/
theorem adj_mulHom {φ : Matrix R.Reg R.Reg L.K} (hm : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (hu : R.adj φ * φ = 1) :
    R.adj φ * R.mul = R.mul * (R.adj φ ⊗ₖ R.adj φ) := by
  have hu' : φ * R.adj φ = 1 := mul_eq_one_comm.mp hu
  calc R.adj φ * R.mul = R.adj φ * R.mul * ((φ ⊗ₖ φ) * (R.adj φ ⊗ₖ R.adj φ)) := by
        rw [← Matrix.mul_kronecker_mul, hu', Matrix.one_kronecker_one, Matrix.mul_one]
    _ = R.adj φ * (φ * R.mul) * (R.adj φ ⊗ₖ R.adj φ) := by
        rw [hm]; simp only [Matrix.mul_assoc]
    _ = R.mul * (R.adj φ ⊗ₖ R.adj φ) := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

include laws in
/-- The adjoint of a unitary matrix is unitary. -/
theorem adj_unitary {φ : Matrix R.Reg R.Reg L.K} (hu : R.adj φ * φ = 1) : R.adj (R.adj φ) * R.adj φ = 1 := by
  rw [R.adj_adj laws]
  exact mul_eq_one_comm.mp hu

/-- **A matrix twisted by a unitary automorphism and right linear** (Lemma 13.19 and Section 14):
the value of a node at a
right lift twists the left multiplications by its stored list, a unitary automorphism of the frame product, and
commutes with the right action of the passages of its words. -/
structure TwistedRL {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (φ : Matrix R.Reg R.Reg L.K) :
    Prop where
  mul : φ * R.mul = R.mul * (φ ⊗ₖ φ)
  unitary : R.adj φ * φ = 1
  twisted : R.TwistedBy laws φ V
  right : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V

variable {laws} in
/-- The twist undoes its adjoint. -/
theorem TwistedRL.inv {u v : List (Fin R.letters)}
    {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (x : R.Reg → L.K) : φ *ᵥ (R.adj φ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hV.unitary, Matrix.one_mulVec]

variable {laws} in
/-- The adjoint of the twist keeps the self-adjoint elements. -/
theorem TwistedRL.adj_star {u v : List (Fin R.letters)}
    {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) {x : R.Reg → L.K} (hx : R.star x = x) : R.star (R.adj φ *ᵥ x) = R.adj φ *ᵥ x := by
  rw [← mulVec_star_of_unitary laws (R.adj_mulHom hV.mul hV.unitary) (R.adj_unitary laws hV.unitary), hx]

/-- **The doubled test of a right-linear matrix commutes with the right action** of the input word (Lemma 12.7:
`M_λ = t* S t` is right-linear): the adjoint of a right-linear map between unitary passages is right-linear. -/
theorem dTestM_rightLin {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (sv : SelWord R) (z : R.Reg → L.K) :
    R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z * R.dTestM laws V sv := by
  unfold dTestM
  set Y := R.selAt laws v (R.posOf sv) * V with hY
  have hYr : ∀ z, Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z * Y := by
    intro z
    rw [hY, Matrix.mul_assoc, hRL z, ← Matrix.mul_assoc, R.selAt_rightLin laws v (R.posOf sv) z, Matrix.mul_assoc]
  have hadj : R.adj Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z * R.adj Y := by
    have e2 := congrArg R.adj (hYr (R.rstar laws z))
    have e3 : R.adj (Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.rstar laws z)) =
        R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.rstar laws z)) * R.adj Y :=
      R.adj_mul _ _
    have e4 : R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (R.rstar laws z) * Y) =
        R.adj Y * R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (R.rstar laws z)) :=
      R.adj_mul _ _
    rw [e3, e4, R.adj_passRightAct laws _ (R.unitary_word laws u),
      R.adj_passRightAct laws _ (R.unitary_word laws v), R.rstar_rstar laws] at e2
    exact e2.symm
  rw [Matrix.mul_assoc, hYr, ← Matrix.mul_assoc, hadj, Matrix.mul_assoc]

/-- **The doubled test of a twisted matrix commutes with the left multiplication by a self-adjoint
element** (Lemma 12.7:
the matrix is twisted by `φ` on the left, its adjoint by the inverse, and `Y* Y` by `1`). -/
theorem dTestM_leftComm {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (sv : SelWord R) {x : R.Reg → L.K} (hx : R.star x = x) :
    R.dTestM laws V sv *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.dTestM laws V sv := by
  unfold dTestM
  set Y := R.selAt laws v (R.posOf sv) * V with hY
  set y := φ *ᵥ x with hy
  have hys : R.star y = y := by rw [hy, ← mulVec_star_of_unitary laws hV.mul hV.unitary, hx]
  have hYl : Y * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * Y := by
    rw [hY, Matrix.mul_assoc, hV.twisted x, ← Matrix.mul_assoc, ← R.selAt_leftLinear laws v (R.posOf sv) y,
      Matrix.mul_assoc]
  have hadj : R.adj Y * (leftMulR (R.regAlgebra laws) y ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.adj Y := by
    have e2 := congrArg R.adj hYl
    have e3 : R.adj (Y * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) =
        R.adj (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          R.adj Y := R.adj_mul _ _
    have e4 : R.adj ((leftMulR (R.regAlgebra laws) y ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * Y) =
        R.adj Y * R.adj (leftMulR (R.regAlgebra laws) y ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) := R.adj_mul _ _
    rw [e3, e4, R.leftMulR_eq laws, R.leftMulR_eq laws, R.adj_leftMul_kron laws hx u,
      R.adj_leftMul_kron laws hys v] at e2
    rw [R.leftMulR_eq laws, R.leftMulR_eq laws]
    exact e2.symm
  rw [Matrix.mul_assoc, hYl, ← Matrix.mul_assoc, hadj, Matrix.mul_assoc]

end RecordDatum

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- **The matrix units of the line moved to the input through `ψ`** (Lemma 14.37: the projection through the same
reader layer): left multiplication by `ψ(e_(b', j₁, j₂))` and the right action of `e_(c, k₁, k₂)`. -/
def inUnitsM (u : List (Fin R.letters)) (ψ : Matrix R.Reg R.Reg L.K) (b' : Fin M.blocks) (j₁ j₂ : Fin (M.size b'))
    (c : Fin M.blocks) (k₁ k₂ : Fin (M.size c)) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  (leftMulR (R.regAlgebra laws) (ψ *ᵥ M.unit b' j₁ j₂) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k₁ k₂)

/-- **The matrix units pass through a twisted right-linear matrix** (Lemma 14.37): the matrix after
the units moved to its
input through the inverse `ψ` of its twist is the matrix followed by the units on its output. -/
theorem twisted_mul_inUnitsM {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ ψ : Matrix R.Reg R.Reg L.K}
    (hTw : R.TwistedBy laws φ V)
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hψ : ∀ x, φ *ᵥ (ψ *ᵥ x) = x) (b' : Fin M.blocks) (j₁ j₂ : Fin (M.size b')) (c : Fin M.blocks)
    (k₁ k₂ : Fin (M.size c)) :
    V * M.inUnitsM u ψ b' j₁ j₂ c k₁ k₂ =
      (leftMulR (R.regAlgebra laws) (M.unit b' j₁ j₂) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k₁ k₂) * V) := by
  unfold inUnitsM
  rw [← Matrix.mul_assoc, hTw, hψ, Matrix.mul_assoc, hRL]

variable (hsize : ∀ b, 0 < M.size b)

/-- **The reading of a doubled test at a pair of probe indices**, the units moved to the input
through `ψ` (Lemma 14.37): at
two indices on the column `c` with the left block `b'`, the inner product of the basis vector of `j` moved by the units
from `j` to `i` with the test applied to the basis vector of `i` moved by the units at `i`; zero at the other
indices. -/
def doubledReadM {u : List (Fin R.letters)} (ψ : Matrix R.Reg R.Reg L.K) (c b' : Fin M.blocks)
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx)
    (W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) : L.K :=
  if hi : i.2.1.1 = b' ∧ i.2.2.1 = c then
    if hj : j.2.1.1 = b' ∧ j.2.2.1 = c then
      R.inner (M.inUnitsM u ψ b' (hi.1 ▸ i.2.1.2) (hj.1 ▸ j.2.1.2) c (hj.2 ▸ j.2.2.2) (hi.2 ▸ i.2.2.2) *ᵥ
          M.basisVec hsize j.1)
        (W *ᵥ (M.inUnitsM u ψ b' (hi.1 ▸ i.2.1.2) (hi.1 ▸ i.2.1.2) c (hi.2 ▸ i.2.2.2) (hi.2 ▸ i.2.2.2) *ᵥ
          M.basisVec hsize i.1))
    else 0
  else 0

omit hsize in
/-- **A bimodule map read at the diagonal units of a column** (Lemma 14.37: the matching matrix indices are summed),
the left unit
moved through `ψ`: a map commuting with the right action and with the left multiplication by self-adjoint elements,
after the units at the diagonal indices `(j, j; k, k)`, is the left unit and the right units around the map at the
first matrix unit `e_(c,0,0)` of the column. -/
theorem mul_inUnitsM_diag {u : List (Fin R.letters)}
    (W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
    (hR : ∀ z, W * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z * W)
    (hL : ∀ x, R.star x = x → W * (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * W)
    (ψ : Matrix R.Reg R.Reg L.K) (hψs : ∀ x, R.star x = x → R.star (ψ *ᵥ x) = ψ *ᵥ x) (b' : Fin M.blocks)
    (j : Fin (M.size b')) (c : Fin M.blocks) (k : Fin (M.size c)) :
    W * M.inUnitsM u ψ b' j j c k k =
      (leftMulR (R.regAlgebra laws) (ψ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c ⟨0, M.size_pos c⟩ k) *
          (W * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k ⟨0, M.size_pos c⟩) := by
  have hs : R.star (ψ *ᵥ M.unit b' j j) = ψ *ᵥ M.unit b' j j := hψs _ (M.unit_star b' j j)
  have hu : M.unit c k k =
      R.prod (R.prod (M.unit c k ⟨0, M.size_pos c⟩) (M.corner c)) (M.unit c ⟨0, M.size_pos c⟩ k) := by
    rw [M.prod_unit_same, ite_eq_left rfl, M.prod_unit_same, ite_eq_left rfl]
  have hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c ⟨0, M.size_pos c⟩ k) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k ⟨0, M.size_pos c⟩) := by
    rw [hu, ← RightLinVec.passRightAct_mul laws, ← RightLinVec.passRightAct_mul laws, Matrix.mul_assoc]
  unfold inUnitsM
  rw [hr, ← Matrix.mul_assoc, hL _ hs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
    (M.unit c ⟨0, M.size_pos c⟩ k)), hR, Matrix.mul_assoc]

omit hsize in
/-- **The doubled test after the diagonal units of a column** is read off its column at the first matrix unit
`e_(c,0,0)`: `D e = L_x r_(e_(c,0,k)) (D r_(e_(c,0,0))) r_(e_(c,k,0))`. -/
theorem dTestM_mul_inUnits_diag {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (sv : SelWord R) (b' : Fin M.blocks) (j : Fin (M.size b')) (c : Fin M.blocks)
    (k : Fin (M.size c)) :
    R.dTestM laws V sv * M.inUnitsM u (R.adj φ) b' j j c k k =
      (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c ⟨0, M.size_pos c⟩ k) *
          (R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k ⟨0, M.size_pos c⟩) :=
  M.mul_inUnitsM_diag _ (fun z => R.dTestM_rightLin laws V hV.right sv z)
    (fun _ hx => R.dTestM_leftComm laws V hV sv hx) (R.adj φ) (fun _ hx => hV.adj_star hx) b' j c k

omit hsize in
/-- **Parallel columns give parallel doubled tests after the diagonal units**, for two matrices of one twist. -/
theorem dTestM_mul_inUnits_smul {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hV' : R.TwistedRL laws V' φ) (sv sv' : SelWord R) (c : Fin M.blocks) (a : L.K)
    (hcol : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      a • (R.dTestM laws V' sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)))
    (b' : Fin M.blocks) (j : Fin (M.size b')) (k : Fin (M.size c)) :
    R.dTestM laws V sv * M.inUnitsM u (R.adj φ) b' j j c k k =
      a • (R.dTestM laws V' sv' * M.inUnitsM u (R.adj φ) b' j j c k k) := by
  rw [M.dTestM_mul_inUnits_diag V hV sv b' j c k, M.dTestM_mul_inUnits_diag V' hV' sv' b' j c k, hcol]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

omit hsize in
/-- **The doubled test after the diagonal units at the right index `0`**: `D e_(j,j;0,0) = L_x (D r_c)`. -/
theorem dTestM_mul_inUnits_zero {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (sv : SelWord R) (b' : Fin M.blocks) (j : Fin (M.size b')) (c : Fin M.blocks) :
    R.dTestM laws V sv * M.inUnitsM u (R.adj φ) b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ =
      (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        (R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) := by
  have hcc : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) *
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) := by
    rw [RightLinVec.passRightAct_mul laws, M.prod_unit_same, ite_eq_left rfl]
  rw [M.dTestM_mul_inUnits_diag V hV sv b' j c ⟨0, M.size_pos c⟩]
  simp only [Matrix.mul_assoc]
  rw [hcc, ← Matrix.mul_assoc (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c))
      (R.dTestM laws V sv), ← R.dTestM_rightLin laws V hV.right sv (M.corner c), Matrix.mul_assoc, hcc]

/-- **The doubled readings of parallel columns are proportional** (Lemma 14.37): for two matrices of one twist whose
doubled tests have parallel columns at `e_(c,0,0)`, the doubled readings at every pair of indices are proportional with
the same factor. -/
theorem doubledReadM_smul_of_col {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hV' : R.TwistedRL laws V' φ) (sv sv' : SelWord R) (c b' : Fin M.blocks) (a : L.K)
    (hcol : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      a • (R.dTestM laws V' sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)))
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) :
    M.doubledReadM hsize (R.adj φ) c b' i j (R.dTestM laws V sv) =
      a * M.doubledReadM hsize (R.adj φ) c b' i j (R.dTestM laws V' sv') := by
  unfold doubledReadM
  split_ifs with hi hj
  · rw [Matrix.mulVec_mulVec, M.dTestM_mul_inUnits_smul V V' hV hV' sv sv' c a hcol, Matrix.smul_mulVec,
      MultLines.inner_smul_right', Matrix.mulVec_mulVec]
  · rw [mul_zero]
  · rw [mul_zero]

end MoritaLines

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The coordinates of the probe row of a matrix are the coefficients of its images** at the line of the column. -/
theorem mrowAt_eq_basisCoef {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u)
    (j : Fin (M.size b')) (k : Fin (M.size c)) :
    M.prowAt u (ML.mrow V sv ev c) (q, ⟨b', j⟩, ⟨c, k⟩) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j, k⟩ (V *ᵥ M.basisVec hsize q) := by
  unfold MoritaLines.prowAt
  rw [ML.mrow_mk]
  simp only [↓reduceIte]
  rw [dite_eq_left hb]
  rfl

/-- **The matrix after the readers on the moved basis vectors** (Lemma 14.37): at an output column `c` whose left block
is `b'`, the matrix after the readers of the output selected word sends the basis vector `b_q` moved by the units
`(b', j₁, j₂; c, k₁, k₂)` to the coordinate of the probe row at `(q, (b', j₂), (c, k₁))` times the line vector at
`(j₁, k₂)`. -/
theorem selM_mul_inUnits {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ ψ : Matrix R.Reg R.Reg L.K}
    (hTw : R.TwistedBy laws φ V)
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hψ : ∀ x, φ *ᵥ (ψ *ᵥ x) = x) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u) (j₁ j₂ : Fin (M.size b'))
    (k₁ k₂ : Fin (M.size c)) :
    (R.selAt laws v (R.posOf sv) * V) *ᵥ (M.inUnitsM u ψ b' j₁ j₂ c k₁ k₂ *ᵥ M.basisVec hsize q) =
      M.prowAt u (ML.mrow V sv ev c) (q, ⟨b', j₂⟩, ⟨c, k₁⟩) •
        M.basisVec hsize ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ := by
  rw [ML.mrowAt_eq_basisCoef V sv ev c b' hb q j₂ k₁, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    M.twisted_mul_inUnitsM V hTw hRL hψ b' j₁ j₂ c k₁ k₂, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ML.selAt_units sv ev hv b' c hb j₁ j₂ k₁ k₂]

/-- **The doubled probe row of a matrix on the column** (the core of `mrowAt_doubled`): at two indices with the left
block `b'` and the right block `c`, the product of the entries is the inner product of the two moved basis vectors under
the doubled test, divided by the norm of the line. -/
theorem mrowAt_doubled_on {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ ψ : Matrix R.Reg R.Reg L.K}
    (hTw : R.TwistedBy laws φ V)
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hψ : ∀ x, φ *ᵥ (ψ *ᵥ x) = x) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (p p' : M.BasisIdx u) (jo jo' : Fin (M.size b'))
    (kq kq' : Fin (M.size c)) :
    M.prowAt u (ML.mrow V sv ev c) (p, ⟨b', jo⟩, ⟨c, kq⟩) *
        R.conj (M.prowAt u (ML.mrow V sv ev c) (p', ⟨b', jo'⟩, ⟨c, kq'⟩)) =
      (ML.norm sv b' c (M.lineIdx sv b' c hb))⁻¹ *
        R.inner (M.inUnitsM u ψ b' jo jo' c kq' kq *ᵥ M.basisVec hsize p')
          (R.dTestM laws V sv *ᵥ (M.inUnitsM u ψ b' jo jo c kq kq *ᵥ M.basisVec hsize p)) := by
  unfold RecordDatum.dTestM
  rw [← Matrix.mulVec_mulVec, R.inner_mulVec_adj laws, R.adj_adj laws,
    ML.selM_mul_inUnits V hTw hRL hψ sv ev hv c b' hb p jo jo kq kq,
    ML.selM_mul_inUnits V hTw hRL hψ sv ev hv c b' hb p' jo jo' kq' kq, inner_smul_left',
    MultLines.inner_smul_right', ML.inner_basisVec_same]
  simp only [↓reduceIte]
  have hn := ML.norm_ne sv b' c (M.lineIdx sv b' c hb)
  field_simp

/-- **The doubled probe row of a matrix is read linearly off its doubled test** (Lemma 14.37): at an output column `c`
whose left block is `b'`, every product of two entries of the probe row is the reading of the doubled test at the two
indices, divided by the norm of the line. -/
theorem mrowAt_doubled {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ ψ : Matrix R.Reg R.Reg L.K}
    (hTw : R.TwistedBy laws φ V)
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hψ : ∀ x, φ *ᵥ (ψ *ᵥ x) = x) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) :
    M.prowAt u (ML.mrow V sv ev c) i * R.conj (M.prowAt u (ML.mrow V sv ev c) j) =
      (ML.norm sv b' c (M.lineIdx sv b' c hb))⁻¹ * M.doubledReadM hsize ψ c b' i j (R.dTestM laws V sv) := by
  obtain ⟨p, ⟨bo, jo⟩, ⟨cq, kq⟩⟩ := i
  obtain ⟨p', ⟨bo', jo'⟩, ⟨cq', kq'⟩⟩ := j
  have hoff : ∀ (p₀ : M.BasisIdx u) (b₀ : Fin M.blocks) (j₀ : Fin (M.size b₀)) (c₀ : Fin M.blocks)
      (k₀ : Fin (M.size c₀)), ¬ (b₀ = b' ∧ c₀ = c) → M.prowAt u (ML.mrow V sv ev c) (p₀, ⟨b₀, j₀⟩, ⟨c₀, k₀⟩) = 0 := by
    intro p₀ b₀ j₀ c₀ k₀ hn
    unfold MoritaLines.prowAt
    rw [ML.mrow_mk]
    by_cases hc : c₀ = c
    · subst hc
      have hb₀ : ¬ M.leftOf sv c₀ = some b₀ := fun e' => hn ⟨(Option.some.inj (hb.symm.trans e')).symm, rfl⟩
      simp [hb₀]
    · simp [hc]
  unfold MoritaLines.doubledReadM
  simp only
  by_cases hi : bo = b' ∧ cq = c
  · by_cases hj : bo' = b' ∧ cq' = c
    · obtain ⟨hb₁, hc₁⟩ := hi
      obtain ⟨hb₂, hc₂⟩ := hj
      have e₁ : b' = bo := hb₁.symm
      have e₂ : c = cq := hc₁.symm
      have e₃ : b' = bo' := hb₂.symm
      have e₄ : c = cq' := hc₂.symm
      subst e₁ e₂ e₃ e₄
      rw [dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c), dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c)]
      exact ML.mrowAt_doubled_on V hTw hRL hψ sv ev hv c b' hb p p' jo jo' kq kq'
    · rw [hoff p' bo' jo' cq' kq' hj, map_zero, mul_zero, dite_eq_left hi, dite_eq_right hj, mul_zero]
  · rw [hoff p bo jo cq kq hi, zero_mul, dite_eq_right hi, mul_zero]

/-- **Parallel columns of the doubled tests give parallel probe rows of one summand** (Section 14 and Lemma 14.37): two
matrices of one twist whose doubled tests have parallel columns at `e_(c,0,0)` have parallel probe rows at the column
`c`, the second being nonzero. -/
theorem mrow_smul_of_col {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hV' : R.TwistedRL laws V' φ) (sv sv' : SelWord R) (ev : sv.letters = v)
    (ev' : sv'.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (hv' : ∀ s ∈ sv', M.isLine s.1) (c b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b') (hb' : M.leftOf sv' c = some b') (a : L.K) (ha : a ≠ 0)
    (hcol : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      a • (R.dTestM laws V' sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)))
    (hne : M.prowAt u (ML.mrow V' sv' ev' c) ≠ 0) :
    ∃ μ : L.K, μ ≠ 0 ∧ M.prowAt u (ML.mrow V sv ev c) = μ • M.prowAt u (ML.mrow V' sv' ev' c) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, M.prowAt u (ML.mrow V' sv' ev' c) j₀ ≠ 0 := by
    by_contra hc
    exact hne (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
  have hn := ML.norm_ne sv b' c (M.lineIdx sv b' c hb)
  have hn' := ML.norm_ne sv' b' c (M.lineIdx sv' b' c hb')
  refine smul_of_outer_eq R.conj (fun x h0 => R.conj.injective (h0.trans (map_zero R.conj).symm))
    (κ := ML.norm sv' b' c (M.lineIdx sv' b' c hb') / ML.norm sv b' c (M.lineIdx sv b' c hb) * a)
    (mul_ne_zero (div_ne_zero hn' hn) ha) (fun i j => ?_) hj₀
  rw [ML.mrowAt_doubled V hV.twisted hV.right hV.inv sv ev hv c b' hb i j,
    ML.mrowAt_doubled V' hV'.twisted hV'.right hV'.inv sv' ev' hv' c b' hb' i j,
    M.doubledReadM_smul_of_col hsize V V' hV hV' sv sv' c b' a hcol i j]
  field_simp

/-- **The form of the doubled test on the basis vectors after the diagonal units** (the partial trace over the left
units of the line): at the column `c` with left block `b'` and the right unit index `0`,
`⟨b_q', D (e_(j,j; 0,0) b_q)⟩ = x(q, j, 0) · conj(n x(q', j, 0))`. -/
theorem inner_dTestM_inUnits {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q q' : M.BasisIdx u) (j : Fin (M.size b')) :
    R.inner (M.basisVec hsize q') (R.dTestM laws V sv *ᵥ
        (M.inUnitsM u (R.adj φ) b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ *ᵥ M.basisVec hsize q)) =
      M.prowAt u (ML.mrow V sv ev c) (q, ⟨b', j⟩, ⟨c, ⟨0, M.size_pos c⟩⟩) *
        R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb) *
          M.prowAt u (ML.mrow V sv ev c) (q', ⟨b', j⟩, ⟨c, ⟨0, M.size_pos c⟩⟩)) := by
  unfold RecordDatum.dTestM
  rw [← Matrix.mulVec_mulVec, R.inner_mulVec_adj laws, R.adj_adj laws,
    ML.selM_mul_inUnits V hV.twisted hV.right hV.inv sv ev hv c b' hb q j j ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩,
    MultLines.inner_smul_right', R.inner_conj_symm laws, ← Matrix.mulVec_mulVec,
    ML.mrowAt_eq_basisCoef V sv ev c b' hb q' j ⟨0, M.size_pos c⟩]
  congr 2
  unfold MultLines.basisCoef MultLines.basisNorm
  field_simp [ML.norm_ne sv b' c (M.lineIdx sv b' c hb)]

/-- **Parallel probe rows give proportional doubled tests after the diagonal units** (the partial
trace of Lemma 14.37 over
the left units at the right unit index `0`): for two matrices of one twist, rows `x = μ x'` at the column `c` give
`D e_(j,j;0,0) = κ D' e_(j,j;0,0)` with `κ = μ μ̄ n̄ / n̄'`. -/
theorem dTestM_inUnits_smul_of_mrow {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hV' : R.TwistedRL laws V' φ) (sv sv' : SelWord R) (ev : sv.letters = v)
    (ev' : sv'.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (hv' : ∀ s ∈ sv', M.isLine s.1) (c b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b') (hb' : M.leftOf sv' c = some b') (μ : L.K)
    (hx : M.prowAt u (ML.mrow V sv ev c) = μ • M.prowAt u (ML.mrow V' sv' ev' c)) (j : Fin (M.size b')) :
    R.dTestM laws V sv * M.inUnitsM u (R.adj φ) b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ =
      (μ * R.conj μ * R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) /
          R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb'))) •
        (R.dTestM laws V' sv' * M.inUnitsM u (R.adj φ) b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) := by
  have hn' : R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb')) ≠ 0 := fun h0 =>
    ML.norm_ne sv' b' c (M.lineIdx sv' b' c hb') (R.conj.injective (h0.trans (map_zero R.conj).symm))
  apply ML.eq_of_inner_basisVec_mulVec
  intro p q
  rw [← Matrix.mulVec_mulVec, ML.inner_dTestM_inUnits V hV sv ev hv c b' hb q p j, Matrix.smul_mulVec,
    MultLines.inner_smul_right', ← Matrix.mulVec_mulVec, ML.inner_dTestM_inUnits V' hV' sv' ev' hv' c b' hb' q p j,
    hx]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

include ML in
/-- **The doubled test of a matrix at a column is supported on the left block of the line** (the line of the output at
the column has one left block `b'`, moved to the input by the inverse twist): `L(φ* 1_b') D r_c = D r_c`. -/
theorem leftSupport_dTestM {u v : List (Fin R.letters)} (sv : SelWord R) (ev : sv.letters = v)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') :
    (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        (R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) =
      R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) := by
  subst ev
  have hp : R.star (R.adj φ *ᵥ M.blockUnit b') = R.adj φ *ᵥ M.blockUnit b' :=
    hV.adj_star (star_blockUnit (M := M) b')
  rw [← Matrix.mul_assoc, ← R.dTestM_leftComm laws V hV sv hp, Matrix.mul_assoc]
  unfold RecordDatum.dTestM
  rw [Matrix.mul_assoc (R.adj _), Matrix.mul_assoc (R.adj _)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  -- the matrix after the readers kills the other left blocks at the column
  have hY : (R.selAt laws sv.letters (R.posOf sv) * V) *
      (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) (M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *
        (R.selAt laws sv.letters (R.posOf sv) * V) := by
    rw [Matrix.mul_assoc, hV.twisted, hV.inv, ← Matrix.mul_assoc, ← R.selAt_leftLinear laws, Matrix.mul_assoc]
  have hYr : (R.selAt laws sv.letters (R.posOf sv) * V) *
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *
        (R.selAt laws sv.letters (R.posOf sv) * V) := by
    rw [Matrix.mul_assoc, hV.right, ← Matrix.mul_assoc, R.selAt_rightLin laws, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hY, Matrix.mul_assoc, hYr]
  refine mat_ext_mulVec fun w => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [← R.selProj_eq_selAt laws sv, ML.blockUnit_corner_sel sv hv c b' hb]

/-- **Parallel probe rows of one summand give parallel columns of the doubled tests** (Lemma 14.37,
the partial trace over
the units of the line): for two matrices of one twist, rows `x = μ x'` at the column `c` give
`D r_(e_(c,0,0)) = κ D' r_(e_(c,0,0))`, `κ = μ μ̄ n̄ / n̄'`. -/
theorem col_smul_of_mrow {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hV' : R.TwistedRL laws V' φ) (sv sv' : SelWord R) (ev : sv.letters = v)
    (ev' : sv'.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (hv' : ∀ s ∈ sv', M.isLine s.1) (c b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b') (hb' : M.leftOf sv' c = some b') (μ : L.K)
    (hx : M.prowAt u (ML.mrow V sv ev c) = μ • M.prowAt u (ML.mrow V' sv' ev' c)) :
    R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      (μ * R.conj μ * R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) /
          R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb'))) •
        (R.dTestM laws V' sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) := by
  have hj : ∀ j : Fin (M.size b'),
      (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          (R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) =
        (μ * R.conj μ * R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) /
            R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb'))) •
          ((leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.unit b' j j) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
            (R.dTestM laws V' sv' *
              passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c))) := by
    intro j
    have e1 := ML.dTestM_inUnits_smul_of_mrow V V' hV hV' sv sv' ev ev' hv hv' c b' hb hb' μ hx j
    rw [M.dTestM_mul_inUnits_zero V hV sv b' j c, M.dTestM_mul_inUnits_zero V' hV' sv' b' j c] at e1
    exact e1
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (M.size b')))) rfl fun j _ => hj j
  rw [← Finset.sum_mul, ← Finset.smul_sum, ← Finset.sum_mul, sum_leftMulR_units_kron,
    ML.leftSupport_dTestM sv ev V hV hv c b' hb, ML.leftSupport_dTestM sv' ev' V' hV' hv' c b' hb'] at hsum
  exact hsum

/-- **A zero column of the doubled test makes the probe row zero** (Section 14 and Lemma 14.37). -/
theorem mrowAt_eq_zero_of_col {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (hcol : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (M.corner c) = 0) :
    M.prowAt u (ML.mrow V sv ev c) = 0 := by
  have h0 : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      (0 : L.K) • (R.dTestM laws V sv *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) := by
    rw [hcol, smul_zero]
  funext i
  have e1 := ML.mrowAt_doubled V hV.twisted hV.right hV.inv sv ev hv c b' hb i i
  rw [M.doubledReadM_smul_of_col hsize V V hV hV sv sv c b' 0 h0 i i, zero_mul, mul_zero] at e1
  rcases mul_eq_zero.mp e1 with h1 | h1
  · exact h1
  · exact R.conj.injective (h1.trans (map_zero R.conj).symm)

include ML in
/-- **Parallel nonzero columns of the doubled tests of two matrices of one twist have the same left block** at the
column (Lemma 12.7: the rows of one summand). -/
theorem leftOf_eq_of_colM_smul {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (hV' : R.TwistedRL laws V' φ) (sv sv' : SelWord R) (ev : sv.letters = v)
    (ev' : sv'.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (hv' : ∀ s ∈ sv', M.isLine s.1) (c b b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b) (hb' : M.leftOf sv' c = some b') (a : L.K)
    (hcol : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      a • (R.dTestM laws V' sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)))
    (hne : R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (M.corner c) ≠ 0) :
    b = b' := by
  by_contra hbb
  apply hne
  have hL := ML.leftSupport_dTestM sv ev V hV hv c b hb
  have hL' := ML.leftSupport_dTestM sv' ev' V' hV' hv' c b' hb'
  set X := R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)
  set X' := R.dTestM laws V' sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)
  have hprod : (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.blockUnit b) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      (leftMulR (R.regAlgebra laws) (R.adj φ *ᵥ M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) = 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← R.leftMulR_prod laws,
      ← R.mulVec_prod_of_mulHom laws (R.adj_mulHom hV.mul hV.unitary), M.blockUnit_mul, ite_eq_right hbb,
      Matrix.mulVec_zero, R.leftMulR_eq laws, R.leftMul_zero, Matrix.zero_kronecker]
  calc X = _ := hL.symm
    _ = _ := by rw [hcol, Matrix.mul_smul, ← hL', ← Matrix.mul_assoc, hprod, Matrix.zero_mul, smul_zero]

/-- **A nonzero coordinate of the probe row of a matrix sits at the left block of the line at the column.** -/
theorem leftOf_of_mrowAt_ne_zero {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) (i : M.BasisIdx u × M.UnitIdx × M.UnitIdx)
    (hi : M.prowAt u (ML.mrow V sv ev c) i ≠ 0) : M.leftOf sv c = some i.2.1.1 := by
  unfold MoritaLines.prowAt at hi
  rw [ML.mrow_mk] at hi
  split_ifs at hi with hq hb
  · rw [← hq]
    exact hb
  · exact absurd rfl hi
  · exact absurd rfl hi

include ML in
/-- **Without a line of the selected word at the column, the column of the doubled test is zero.** -/
theorem colM_eq_zero_of_leftOf_none {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (c : Fin M.blocks)
    (hb : M.leftOf sv c = none) :
    R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) = 0 := by
  subst ev
  unfold RecordDatum.dTestM
  have hYr : (R.selAt laws sv.letters (R.posOf sv) * V) *
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *
        (R.selAt laws sv.letters (R.posOf sv) * V) := by
    rw [Matrix.mul_assoc, hRL, ← Matrix.mul_assoc, R.selAt_rightLin laws, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hYr]
  have h0 : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *
      (R.selAt laws sv.letters (R.posOf sv) * V) = 0 := by
    refine mat_ext_mulVec fun w => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← R.selProj_eq_selAt laws sv,
      ML.corner_sel_eq_zero sv hv c hb, Matrix.zero_mulVec]
  rw [h0, Matrix.mul_zero]

/-- The probe rows of a matrix are supported on its input word. -/
theorem mrow_support {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) : ∀ p o q, ML.mrow V sv ev c p o q ≠ 0 → p.1 = u := by
  intro p o q hne
  by_contra hp
  exact hne (ML.mrow_other V sv ev c p hp o q)

/-- **Probe rows of matrices are proportional exactly when their restrictions to the input word are.** -/
theorem mrow_smul_iff_mrowAt {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv sv' : SelWord R)
    (ev : sv.letters = v) (ev' : sv'.letters = v) (c : Fin M.blocks) (μ : L.K) :
    ML.mrow V sv ev c = μ • ML.mrow V' sv' ev' c ↔
      M.prowAt u (ML.mrow V sv ev c) = μ • M.prowAt u (ML.mrow V' sv' ev' c) := by
  constructor
  · intro hx
    rw [hx]
    rfl
  · exact prow_eq_smul_of_prowAt (ML.mrow_support V sv ev c) (ML.mrow_support V' sv' ev' c)

/-- **The probe row of a matrix is zero exactly when its restriction to the input word is.** -/
theorem mrow_eq_zero_iff_mrowAt {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.mrow V sv ev c = 0 ↔ M.prowAt u (ML.mrow V sv ev c) = 0 := by
  have h0 := ML.mrow_smul_iff_mrowAt V V sv sv ev ev c 0
  simp only [zero_smul] at h0
  exact h0

/-- **The column of the doubled test of a twisted right-linear matrix is nonzero exactly when its probe row is**
(Lemma 12.7: `G(λ, λ) > 0` exactly for a nonzero row). -/
theorem colM_ne_zero_iff_mrowAt {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) {φ : Matrix R.Reg R.Reg L.K}
    (hV : R.TwistedRL laws V φ) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c : Fin M.blocks) :
    R.dTestM laws V sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) ≠ 0 ↔
      M.prowAt u (ML.mrow V sv ev c) ≠ 0 := by
  constructor
  · intro hz h0
    rcases hb : M.leftOf sv c with _ | b
    · exact hz (ML.colM_eq_zero_of_leftOf_none V hV.right sv ev hv c hb)
    · have h0' : M.prowAt u (ML.mrow V sv ev c) = (0 : L.K) • M.prowAt u (ML.mrow V sv ev c) := by
        rw [h0, smul_zero]
      apply hz
      rw [ML.col_smul_of_mrow V V hV hV sv sv ev ev hv hv c b hb hb 0 h0']
      simp
  · intro hx h0
    obtain ⟨i, hi⟩ := MultLines.exists_prowAt_ne_zero hx
    exact hx (ML.mrowAt_eq_zero_of_col V hV sv ev hv c _ (ML.leftOf_of_mrowAt_ne_zero V sv ev c i hi) h0)

/-! ### An invertible matrix on the input -/

/-- **An invertible matrix on the input keeps the zero probe rows**: the probe row of `V Ψ` is zero exactly when that of
`V` is, when `Ψ` has a right inverse. -/
theorem mrow_mul_eq_zero_iff {u u' v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (Ψ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u') L.K)
    (Ψ' : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u) L.K) (hΨ : Ψ * Ψ' = 1)
    (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.mrow (V * Ψ) sv ev c = 0 ↔ ML.mrow V sv ev c = 0 := by
  have hV : ML.mrow V sv ev c = M.compP u' (ML.lmatM Ψ') (ML.mrow (V * Ψ) sv ev c) := by
    rw [← ML.mrow_mul, Matrix.mul_assoc, hΨ, Matrix.mul_one]
  constructor
  · intro h0
    rw [hV, h0, M.compProgram_zero_right]
  · intro h0
    rw [ML.mrow_mul, h0, M.compProgram_zero_right]

/-- **An invertible matrix on the input keeps the proportional probe rows**: the probe rows of `V Ψ` and `V' Ψ` are
proportional exactly when those of `V` and `V'` are, with the same factor, when `Ψ` has a right inverse. -/
theorem mrow_mul_smul_iff {u u' v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (Ψ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u') L.K)
    (Ψ' : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u) L.K) (hΨ : Ψ * Ψ' = 1)
    (sv sv' : SelWord R) (ev : sv.letters = v) (ev' : sv'.letters = v) (c : Fin M.blocks) (μ : L.K) :
    ML.mrow (V * Ψ) sv ev c = μ • ML.mrow (V' * Ψ) sv' ev' c ↔ ML.mrow V sv ev c = μ • ML.mrow V' sv' ev' c := by
  have hback : ∀ (W : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sw : SelWord R)
      (ew : sw.letters = v), ML.mrow W sw ew c = M.compP u' (ML.lmatM Ψ') (ML.mrow (W * Ψ) sw ew c) := by
    intro W sw ew
    rw [← ML.mrow_mul, Matrix.mul_assoc, hΨ, Matrix.mul_one]
  have hsm : ∀ (A : M.LMat) (G : M.PRow) (w : List (Fin R.letters)), M.compP w A (μ • G) = μ • M.compP w A G := by
    intro A G w
    have h := M.compProgram_smul w 1 μ A G
    rw [one_smul, one_mul] at h
    exact h
  constructor
  · intro h
    rw [hback V sv ev, hback V' sv' ev', h, hsm]
  · intro h
    rw [ML.mrow_mul, ML.mrow_mul, h, hsm]

end MultLines

/-! ## The values of the nodes at the lifts -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- At the list `1` the value in typed coordinates is the value at the unit, renumbered. -/
theorem typedVal_one (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    T.typedVal laws mat A readers hreaders lin ρ e ℓ 1 1 =
      (T.unitL laws mat A readers hreaders ρ e ℓ).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u lin)) := by
  unfold typedVal
  rw [laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]

/-- **The value of a node at a right lift in typed coordinates is twisted by its stored list `α_g A_t` and right
linear** (Lemma 13.19 and Section 14): `g` the label at its root, `t` its twist; the stored list is a unitary
automorphism of the frame product. -/
theorem typedVal_twistedRL (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    R.TwistedRL laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1)
      (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) where
  mul := R.mulHom_mul (R.slotAction_mul_eq laws _) (hA.mul_hom _)
  unitary := by
    rw [R.adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.adj (R.slotAction _)), R.adj_slotAction laws,
      ← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one, Matrix.one_mul, hA.adj_mul]
  twisted := by
    rw [T.typedVal_one hA]
    exact (T.unitL_twistedBy hA ρ e ℓ).submatrix _ _
  right := by
    rw [T.typedVal_one hA]
    exact RightLin.reindex (T.wordEquiv u (leftLift T.σ u ρ)) (T.wordEquiv v (leftLift T.σ v ρ))
      (WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ))
      (WordLines.passRightAct_wordPassage_view (laws := laws) T v (leftLift T.σ v ρ))
      (T.unitL_rightLin hA ρ e ℓ)

variable (A) in
/-- **The input list in typed coordinates**: `α_h A_s` read from the typed input word at the lift `lin` to the typed
input word at the lift `l`. -/
def twistMat (u : List (Fin n)) (l lin : H) (h : R.Perms) (s : H) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word u l)) (R.Reg × WordIdx R.letterDim (T.word u lin)) L.K :=
  ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u l)) (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u lin))

variable (A) in
/-- The inverse of the input list in typed coordinates. -/
def twistMatInv (u : List (Fin n)) (l lin : H) (h : R.Perms) (s : H) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word u lin)) (R.Reg × WordIdx R.letterDim (T.word u l)) L.K :=
  (R.adj (R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u lin)) (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u l))

include laws in
/-- The input list in typed coordinates has a right inverse. -/
theorem twistMat_mul_inv (hA : TwistLaws R A act) (u : List (Fin n)) (l lin : H) (h : R.Perms) (s : H) :
    T.twistMat A u l lin h s * T.twistMatInv A u l lin h s = 1 := by
  have hu : (R.slotAction h * A s) * R.adj (R.slotAction h * A s) = 1 := by
    rw [R.adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A s), hA.mul_adj, Matrix.one_mul,
      laws.slotAction_unitary h]
  unfold twistMat twistMatInv
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- **The value at the input list is the value at the list `1` after the input list** in typed coordinates. -/
theorem typedVal_eq_mul_twistMat (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) :
    T.typedVal laws mat A readers hreaders lin ρ e ℓ h s =
      T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1 *
        T.twistMat A u (leftLift T.σ u ρ) lin h s := by
  rw [T.typedVal_one hA]
  unfold typedVal twistMat
  rw [Matrix.submatrix_mul_equiv]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
