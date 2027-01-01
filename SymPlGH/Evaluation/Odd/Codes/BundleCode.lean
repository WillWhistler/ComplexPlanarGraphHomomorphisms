module

public import SymPlGH.Evaluation.Odd.Codes.PointCode
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Record.BalancedMultiplication

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bundle of a code over the COPY algebra of one slot of each sort (Lemma 15.17)

Section 15 and Lemma 13.25 (the tensor rule of opened maps; the balanced product through multiplication).

`BundleCodeReads Y` collects matrices on `K ⊗ Y` over the COPY algebra `K` of a finite set: a projection `E`, a product
`M` and a unit `U` before scaling, and a unitary passage `T` of `K` past `Y` passing the left multiplications, with the
laws of a range passage read through the tensor rules (`ltensorMat T h * rtensorMat g Z` for `g ⊗ h`, as in
`PointCodeReads`), and the bimodule laws: `E`, `M` and `U` commute with the left multiplications of `K` and with its
right actions through the passages. On the underlying space `K ⊗ Y` they form a code of Section 13
(`BundleCodeReads.code`): the projection `E`, the product `a • M J̃` through the multiplication map `J̃` (`Record.jt`,
the balanced product), and the unit `b • U η_K`, for scalars with `a b = 1` and `s |a|² = 1`.

* `copyReg`: the COPY algebra of a finite set as a regular algebra (`copyReg_assoc`, `copyReg_special`);
* `unitaryPass`: a unitary passage as a reference passage;
* `jt_conjTranspose_mul`: `J̃ᴴ J̃` is the balancing projection `∑_t ρ(e_t) ⊗ L_{e_t}`;
* `BundleCodeReads.m_unitLeft`, `m_unitRight`, `m_assoc`, `m_special`, `m_frobenius`: the laws of the flattened
  product `M J̃` before scaling, from the laws of the reads through the tensor rules of the multiplication map
  (`jt_rtensor`, `jt_ltensor`), its associativity (`jt_assoc`) and its coisometry; the Frobenius law uses that the
  right side has balanced output (`J_balanced_of`, from `jt_balanced`);
* `BundleCodeReads.code`: the resulting code of Section 13 on `K ⊗ Y`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Frames.CodeFamily.Carrier (leftUnitorMat rightUnitorMat)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### The COPY algebra and a unitary passage -/

variable (X) in
/-- **The COPY algebra of a finite set as a regular algebra**: `e_a e_b = [a = b] e_a`, the unit `∑ e_a`. -/
def copyReg : RegAlgebra X ℂ where
  mul := copyProduct X
  unit := fun _ => 1
  unit_mul := by
    intro i b
    simp only [copyProduct, one_mul]
    by_cases h : i = b
    · subst h
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      rintro rfl h2
      exact h h2.symm

/-- The entry of the multiplication of the COPY algebra at `(i, (a, b))` is `1` when `a = i` and `b
    = i`, and `0` otherwise. -/
theorem copyReg_mul_apply (i a b : X) : (copyReg X).mul i (a, b) = if a = i ∧ b = i then 1 else 0 := rfl

/-- The COPY algebra is associative. -/
theorem copyReg_assoc : (copyReg X).Assoc := by
  intro i a b c
  simp only [copyReg_mul_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp only [and_true, true_and]
    by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hc : c = i <;> simp [ha, hb, hc]
  · intro t _ ht
    simp [ht]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

/-- The COPY algebra is special: `m m^* = 1`. -/
theorem copyReg_special : (copyReg X).mul * (copyReg X).mulᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, copyReg_mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · by_cases h : j = i
      · subst h
        simp
      · simp [Ne.symm h]
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · simp

/-- Right multiplication in the COPY algebra is the diagonal multiplication. -/
theorem rightMulR_copyReg (z : X → ℂ) : rightMulR (copyReg X) z = diagonal z := by
  ext i a
  simp only [rightMulR, Matrix.of_apply, copyReg_mul_apply, diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : a = i
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [hb]
  · simp

/-- Left multiplication in the COPY algebra is the diagonal multiplication. -/
theorem leftMulR_copyReg (x : X → ℂ) : leftMulR (copyReg X) x = diagonal x := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, copyReg_mul_apply, diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : b = i
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro a _ ha
    simp [ha]
  · simp

/-- **A unitary passage as a reference passage**: the inverse is the adjoint. -/
def unitaryPass {Y : Type} [Fintype Y] [DecidableEq Y] (T : Matrix (Y × X) (X × Y) ℂ) (h : T * Tᴴ = 1)
    (h' : Tᴴ * T = 1) : RefPassage X Y ℂ :=
  ⟨T, Tᴴ, h, h'⟩

/-! ### The right actions of the points and the balancing projection -/

section Balancing

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (T : Matrix (Y × X) (X × Y) ℂ) (hT : T * Tᴴ = 1) (hT' : Tᴴ * T = 1)

/-- **The right action of a point** of the COPY algebra on `K ⊗ Y` through the passage. -/
abbrev pointAct (t : X) : Matrix (X × Y) (X × Y) ℂ :=
  passRightAct (copyReg X) (unitaryPass T hT hT') (Pi.single t 1)

/-- The point action at `t` is the compression by `T` of the diagonal unit at `t`. -/
theorem pointAct_eq (t : X) :
    pointAct T hT hT' t = Tᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ diagonal (Pi.single t 1)) * T := by
  simp only [pointAct, passRightAct, rightMulR_copyReg]
  rfl

/-- The indicator vector of a point is real. -/
theorem star_single_one (t : X) : star (Pi.single t (1 : ℂ) : X → ℂ) = (Pi.single t (1 : ℂ) : X → ℂ) := by
  funext x
  by_cases h : x = t
  · subst h
    simp
  · simp [h]

/-- The right action of a point is self-adjoint. -/
theorem pointAct_adj (t : X) : (pointAct T hT hT' t)ᴴ = pointAct T hT hT' t := by
  rw [pointAct_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, diagonal_conjTranspose, star_single_one, Matrix.mul_assoc]

/-- Indicator vectors multiply pointwise as orthogonal idempotents. -/
theorem single_mul_single (t t' : X) :
    (fun x => (Pi.single t (1 : ℂ) : X → ℂ) x * (Pi.single t' (1 : ℂ) : X → ℂ) x) =
      if t = t' then (Pi.single t (1 : ℂ) : X → ℂ) else 0 := by
  funext x
  by_cases h : t = t'
  · subst h
    by_cases hx : x = t
    · subst hx
      simp
    · simp [hx]
  · by_cases hx : x = t
    · subst hx
      simp [h]
    · simp [Pi.single_apply, hx, h]

/-- The right actions of the points are orthogonal idempotents. -/
theorem pointAct_mul (t t' : X) :
    pointAct T hT hT' t * pointAct T hT hT' t' = if t = t' then pointAct T hT hT' t else 0 := by
  rw [pointAct_eq, pointAct_eq]
  have e : Tᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ diagonal (Pi.single t 1)) * T *
      (Tᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ diagonal (Pi.single t' 1)) * T) =
      Tᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (diagonal (Pi.single t 1) * diagonal (Pi.single t' 1))) * T := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T Tᴴ, hT, Matrix.one_mul, ← Matrix.mul_assoc (1 ⊗ₖ diagonal (Pi.single t 1)),
      ← mul_kronecker_mul, Matrix.one_mul]
  rw [e, diagonal_mul_diagonal, single_mul_single]
  split_ifs
  · rfl
  · rw [show (diagonal (0 : X → ℂ)) = 0 from diagonal_zero, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The right actions of the points sum to the identity. -/
theorem sum_pointAct : ∑ t, pointAct T hT hT' t = 1 := by
  simp only [pointAct_eq]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← kronecker_sum']
  have hs : ∑ t, diagonal (Pi.single t (1 : ℂ)) = (1 : Matrix X X ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp [Pi.single_apply]
    · simp [h]
  rw [hs, one_kronecker_one, Matrix.mul_one, hT']

/-- **The balancing projection** (Lemma 13.25): `J̃ᴴ J̃ = ∑_t ρ(e_t) ⊗ L_{e_t}` on `F(Y) ⊗ F(Y')`. -/
theorem jt_conjTranspose_mul :
    (jt (copyReg X) (unitaryPass T hT hT') Y')ᴴ * jt (copyReg X) (unitaryPass T hT hT') Y' =
      ∑ t, pointAct T hT hT' t ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) := by
  ext ⟨⟨i, y⟩, ⟨t, y'⟩⟩ ⟨⟨j, z⟩, ⟨t', z'⟩⟩
  have hL : ((jt (copyReg X) (unitaryPass T hT hT') Y')ᴴ * jt (copyReg X) (unitaryPass T hT hT') Y')
      ((i, y), (t, y')) ((j, z), (t', z')) =
      (if y' = z' then 1 else 0) * ((pointAct T hT hT' t)ᴴ * pointAct T hT hT' t') (i, y) (j, z) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, jt, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single y']
    · by_cases h : y' = z'
      · subst h
        simp
      · simp [h]
    · intro w' _ hw'
      simp [hw']
    · simp
  rw [hL, pointAct_adj, pointAct_mul]
  simp only [Matrix.sum_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : t = t'
  · subst h
    rw [Finset.sum_eq_single t]
    · by_cases hy : y' = z' <;> simp [hy]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  · simp only [h, ite_false, Matrix.zero_apply, mul_zero]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    simp

end Balancing

/-! ### The reads of a bundle -/

/-- **The reads of a code on a range over the COPY algebra of a finite set** (Lemma 15.17): a projection `E`,
a product `M` and a unit `U` before scaling on `K ⊗ Y`, and a unitary passage `T` of `K` past `Y` passing the left
multiplications, with the laws of a range passage read through the tensor rules (as `PointCodeReads`, without a point)
and the bimodule laws: `E`, `M` and `U` commute with the left multiplications of `K` and with its right actions through
the passages (`T` for `Y`, its cable for `Y ⊗ Y`, the trivial passage for the unit). -/
structure BundleCodeReads (X : Type) [Fintype X] [DecidableEq X] (Y : Type) [Fintype Y] [DecidableEq Y] where
  E : Matrix (X × Y) (X × Y) ℂ
  M : Matrix (X × Y) (X × (Y × Y)) ℂ
  U : Matrix (X × Y) (X × Unit) ℂ
  T : Matrix (Y × X) (X × Y) ℂ
  s : ℂ
  T_unitary : T * Tᴴ = 1
  T_unitary' : Tᴴ * T = 1
  T_passLeft : (unitaryPass T T_unitary T_unitary').PassLeft (copyReg X)
  E_idem : E * E = E
  E_adj : Eᴴ = E
  mul_proj : E * M = M
  tensor_mul : M * (ltensorMat T E * rtensorMat E Y) = M
  unit_proj : E * U = U
  mul_assoc : M * (ltensorMat T E * rtensorMat M Y) =
    M * (ltensorMat T M * rtensorMat E (Y × Y)) *
      ((1 : Matrix X X ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y Y Y)ᴴ)
  unit_mul : M * (ltensorMat T E * rtensorMat U Y) * ((1 : Matrix X X ℂ) ⊗ₖ leftUnitorMat Y)ᴴ = E
  mul_unit : M * (ltensorMat T U * rtensorMat E Unit) * ((1 : Matrix X X ℂ) ⊗ₖ rightUnitorMat Y)ᴴ = E
  special : M * Mᴴ = s • E
  frobenius : (ltensorMat T E * rtensorMat M Y) *
    ((1 : Matrix X X ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y Y Y)ᴴ)ᴴ * (ltensorMat T Mᴴ * rtensorMat E Y) =
      Mᴴ * M
  E_left : ∀ t, E * (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * E
  E_right : ∀ z, E * passRightAct (copyReg X) (unitaryPass T T_unitary T_unitary') z =
    passRightAct (copyReg X) (unitaryPass T T_unitary T_unitary') z * E
  M_left : ∀ t, M * (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) =
    (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * M
  M_right : ∀ z, M * passRightAct (copyReg X)
      ((unitaryPass T T_unitary T_unitary').cable (unitaryPass T T_unitary T_unitary')) z =
    passRightAct (copyReg X) (unitaryPass T T_unitary T_unitary') z * M
  U_left : ∀ t, U * (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
    (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * U
  U_right : ∀ z, U * passRightAct (copyReg X) (RefPassage.trivial X ℂ) z =
    passRightAct (copyReg X) (unitaryPass T T_unitary T_unitary') z * U

namespace BundleCodeReads

variable {Y : Type} [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- The passage of the reads as a reference passage. -/
abbrev PT : RefPassage X Y ℂ := unitaryPass R.T R.T_unitary R.T_unitary'

/-- **The multiplication map** of two openings of `Y` Lemma 13.25. -/
abbrev J : Matrix (X × (Y × Y)) ((X × Y) × (X × Y)) ℂ := jt (copyReg X) R.PT Y

/-- The product before scaling on the underlying space: the product read after the multiplication map. -/
abbrev m : Matrix (X × Y) ((X × Y) × (X × Y)) ℂ := R.M * R.J

/-- The comparison `J` of the bundle is a coisometry. -/
theorem J_coiso : R.J * R.Jᴴ = 1 :=
  jt_mul_conjTranspose (copyReg X) R.PT copyReg_special rfl

/-- **A matrix is determined by its composite with the multiplication map.** -/
theorem cancel_J {Z : Type} {A B : Matrix Z (X × (Y × Y)) ℂ} (h : A * R.J = B * R.J) : A = B := by
  have e := congrArg (· * R.Jᴴ) h
  simpa only [Matrix.mul_assoc, R.J_coiso, Matrix.mul_one] using e

/-- The comparison `J` intertwines the right tensor of `E` with `E ⊗ₖ 1`. -/
theorem rt_E_J : rtensorMat R.E Y * R.J = R.J * (R.E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) :=
  jt_rtensor (copyReg X) R.PT R.PT R.E R.E_right

/-- The comparison `J` intertwines the left tensor of `E` with `1 ⊗ₖ E`. -/
theorem lt_E_J : ltensorMat R.T R.E * R.J = R.J * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E) :=
  jt_ltensor (copyReg X) R.PT R.T_unitary' R.E R.E_left

/-- The product reads its inputs in the range of the projection. -/
theorem m_EE : R.m * (R.E ⊗ₖ R.E) = R.m := by
  have h := congrArg (· * R.J) R.tensor_mul
  simp only [Matrix.mul_assoc] at h
  rw [rt_E_J, ← Matrix.mul_assoc (ltensorMat R.T R.E), lt_E_J, Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one] at h
  simpa only [m, Matrix.mul_assoc] using h

/-- The bundle multiplication absorbs `E` on the first factor. -/
theorem m_E1 : R.m * (R.E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) = R.m := by
  rw [← R.m_EE, Matrix.mul_assoc, ← mul_kronecker_mul, R.E_idem, Matrix.mul_one, R.m_EE]

/-- The bundle multiplication absorbs `E` on the second factor. -/
theorem m_1E : R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E) = R.m := by
  rw [← R.m_EE, Matrix.mul_assoc, ← mul_kronecker_mul, R.E_idem, Matrix.mul_one, R.m_EE]

/-- The bundle matrix `M` absorbs the right tensor of `E`. -/
theorem M_rtE : R.M * rtensorMat R.E Y = R.M := by
  apply R.cancel_J
  rw [Matrix.mul_assoc, rt_E_J, ← Matrix.mul_assoc]
  exact R.m_E1

/-- The bundle matrix `M` absorbs the left tensor of `E`. -/
theorem M_ltE : R.M * ltensorMat R.T R.E = R.M := by
  apply R.cancel_J
  rw [Matrix.mul_assoc, lt_E_J, ← Matrix.mul_assoc]
  exact R.m_1E

/-- The projection `E` fixes the bundle multiplication. -/
theorem E_m : R.E * R.m = R.m := by
  rw [m, ← Matrix.mul_assoc, R.mul_proj]

/-- **The product is special**: `m mᴴ = s E`. -/
theorem m_special : R.m * R.mᴴ = R.s • R.E := by
  rw [m, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.J, R.J_coiso, Matrix.one_mul, R.special]

/-- The unit column of the COPY algebra: `∑_a e_a`. -/
abbrev colA (X : Type) [Fintype X] [DecidableEq X] : Matrix (X × Unit) Unit ℂ := Matrix.of fun _ _ => 1

/-- The right action through the trivial passage is diagonal multiplication by `z`. -/
theorem passRightAct_trivial_apply (z : X → ℂ) (a b : X) :
    passRightAct (copyReg X) (RefPassage.trivial X ℂ) z (a, ()) (b, ()) = if a = b then z a else 0 := by
  simp only [passRightAct, RefPassage.trivial, rightMulR_copyReg, Matrix.mul_apply, Matrix.of_apply,
    kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.univ_punit,
    Finset.sum_singleton]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-- **The unit of the COPY algebra on the left of the multiplication map** is the left unitor. -/
theorem jt_trivial_unitLeft {Y : Type} [Fintype Y] [DecidableEq Y] :
    jt (copyReg X) (RefPassage.trivial X ℂ) Y *
        (colA X ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)).submatrix id (fun i => ((), i)) =
      ((1 : Matrix X X ℂ) ⊗ₖ leftUnitorMat Y)ᴴ := by
  ext ⟨a, ⟨⟩, y⟩ ⟨c, y'⟩
  simp only [Matrix.mul_apply, jt, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply, id,
    passRightAct_trivial_apply, Matrix.one_apply, conjTranspose_apply, leftUnitorMat, Fintype.sum_prod_type,
    Fintype.univ_punit, Finset.sum_singleton]
  by_cases h1 : a = c <;> by_cases h2 : y = y'
  · subst h1 h2
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  all_goals
    refine (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_).trans ?_
    · by_cases hb : a = b <;> by_cases hd : d = c <;> by_cases he : e = y' <;> simp_all [Pi.single_apply]
    · simp_all [eq_comm]

/-- **The unit of the COPY algebra on the right of the multiplication map** is the right unitor: the right
actions of the points sum to the identity. -/
theorem jt_unitRight :
    jt (copyReg X) R.PT Unit * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ colA X).submatrix id (fun i => (i, ())) =
      ((1 : Matrix X X ℂ) ⊗ₖ rightUnitorMat Y)ᴴ := by
  have hs := sum_pointAct R.T R.T_unitary R.T_unitary'
  ext ⟨a, y, ⟨⟩⟩ ⟨b, y'⟩
  have hsum := congrFun (congrFun hs (a, y)) (b, y')
  rw [Matrix.sum_apply] at hsum
  have lhs : (jt (copyReg X) R.PT Unit * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ colA X).submatrix id
      (fun i => (i, ()))) (a, (y, ())) (b, y') = ∑ c, pointAct R.T R.T_unitary R.T_unitary' c (a, y) (b, y') := by
    simp only [Matrix.mul_apply, jt, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply, id,
      Matrix.one_apply, Fintype.sum_prod_type, Fintype.univ_punit, Finset.sum_singleton]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single y']
      · simp
      · intro w _ hw
        simp [hw]
      · simp
    · intro b' _ hb'
      simp [hb']
    · simp
  rw [lhs, hsum]
  simp only [conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, rightUnitorMat, Matrix.of_apply,
    Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : y = y'
  · subst h1 h2
    simp
  · simp [h2]
  · simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

/-- Column reindexing commutes with left multiplication. -/
theorem mul_submatrix_col {A B C D : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B C ℂ) (f : D → C) :
    (P * Q).submatrix id f = P * Q.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply]

/-- The unit of the bundle: the unit read on the unit of the COPY algebra. -/
abbrev η₀ : Matrix (X × Y) Unit ℂ := R.U * colA X

/-- The projection `E` fixes the bundle unit. -/
theorem E_η₀ : R.E * R.η₀ = R.η₀ := by
  rw [η₀, ← Matrix.mul_assoc, R.unit_proj]

/-- **The left unit law** of the product before scaling. -/
theorem m_unitLeft : R.m * insertLeftUnit R.η₀ = R.E := by
  have hU := jt_rtensor (copyReg X) (RefPassage.trivial X ℂ) R.PT R.U R.U_right (Z := Y)
  have e1 : insertLeftUnit R.η₀ = (R.U ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      (colA X ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)).submatrix id (fun i => ((), i)) := by
    rw [insertLeftUnit, η₀, ← Matrix.one_mul (1 : Matrix (X × Y) (X × Y) ℂ), mul_kronecker_mul, Matrix.one_mul,
      mul_submatrix_col]
  have e2 := R.unit_mul
  rw [← Matrix.mul_assoc R.M, R.M_ltE] at e2
  rw [e1, m, Matrix.mul_assoc R.M, ← Matrix.mul_assoc R.J, ← hU, Matrix.mul_assoc, jt_trivial_unitLeft,
    ← Matrix.mul_assoc]
  exact e2

/-- **A left-linear map on the second factor commutes with the projection on the first** through the tensor rules. -/
theorem lt_rt_E {W Y' : Type} [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y']
    (g : Matrix (X × Y') (X × W) ℂ)
    (hgl : ∀ t, g * (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix W W ℂ)) =
      (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * g) :
    ltensorMat R.T g * rtensorMat R.E W = rtensorMat R.E Y' * ltensorMat R.T g := by
  have hc : jt (copyReg X) R.PT W * (jt (copyReg X) R.PT W)ᴴ = 1 :=
    jt_mul_conjTranspose (copyReg X) R.PT copyReg_special rfl
  have hE := jt_rtensor (copyReg X) R.PT R.PT R.E R.E_right (Z := W)
  have hE' := jt_rtensor (copyReg X) R.PT R.PT R.E R.E_right (Z := Y')
  have hg : ltensorMat R.T g * jt (copyReg X) R.PT W =
      jt (copyReg X) R.PT Y' * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ g) :=
    jt_ltensor (copyReg X) R.PT R.T_unitary' g hgl
  have key : ltensorMat R.T g * rtensorMat R.E W * jt (copyReg X) R.PT W =
      rtensorMat R.E Y' * ltensorMat R.T g * jt (copyReg X) R.PT W := by
    calc ltensorMat R.T g * rtensorMat R.E W * jt (copyReg X) R.PT W
        = (ltensorMat R.T g * jt (copyReg X) R.PT W) * (R.E ⊗ₖ (1 : Matrix (X × W) (X × W) ℂ)) := by
          rw [Matrix.mul_assoc, hE, ← Matrix.mul_assoc]
      _ = jt (copyReg X) R.PT Y' * (R.E ⊗ₖ g) := by
          rw [hg, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (rtensorMat R.E Y' * jt (copyReg X) R.PT Y') * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ g) := by
          rw [hE', Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = rtensorMat R.E Y' * ltensorMat R.T g * jt (copyReg X) R.PT W := by
          rw [Matrix.mul_assoc (rtensorMat R.E Y'), Matrix.mul_assoc, hg]
  have e := congrArg (· * (jt (copyReg X) R.PT W)ᴴ) key
  simpa only [Matrix.mul_assoc, hc, Matrix.mul_one] using e

/-- The left tensor of `U` commutes with the right tensor of `E`. -/
theorem lt_U_rt_E : ltensorMat R.T R.U * rtensorMat R.E Unit = rtensorMat R.E Y * ltensorMat R.T R.U :=
  R.lt_rt_E R.U R.U_left

/-- **The right unit law** of the product before scaling. -/
theorem m_unitRight : R.m * insertRightUnit R.η₀ = R.E := by
  have hU : ltensorMat R.T R.U * jt (copyReg X) R.PT Unit =
      R.J * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.U) :=
    jt_ltensor (copyReg X) R.PT R.T_unitary' R.U R.U_left
  have e1 : insertRightUnit R.η₀ = ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.U) *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ colA X).submatrix id (fun i => (i, ())) := by
    rw [insertRightUnit, η₀, ← Matrix.one_mul (1 : Matrix (X × Y) (X × Y) ℂ), mul_kronecker_mul, Matrix.one_mul,
      mul_submatrix_col]
  have e2 := R.mul_unit
  rw [lt_U_rt_E, ← Matrix.mul_assoc R.M, R.M_rtE] at e2
  rw [e1, m, Matrix.mul_assoc R.M, ← Matrix.mul_assoc R.J, ← hU, Matrix.mul_assoc, jt_unitRight,
    ← Matrix.mul_assoc]
  exact e2

/-- The reassociation of the rows on the last three factors and of the columns, as products. -/
theorem submatrix_assoc_both {A B C D P Q R' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype R'] [DecidableEq R'] (N : Matrix (A × ((B × C) × D)) ((P × Q) × R') ℂ) :
    N.submatrix (fun q : A × (B × (C × D)) => (q.1, ((q.2.1, q.2.2.1), q.2.2.2)))
        (fun c : P × (Q × R') => ((c.1, c.2.1), c.2.2)) =
      ((1 : Matrix A A ℂ) ⊗ₖ assocMat B C D) * N * (assocMat P Q R')ᴴ := by
  ext ⟨a, b, c, d⟩ ⟨p, q, r⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, assocMat,
    Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and]

/-- **The associativity law** of the product before scaling. -/
theorem m_assoc : R.m * (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
    R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.m) * assocMat (X × Y) (X × Y) (X × Y) := by
  have hlaw : R.M * rtensorMat R.M Y =
      R.M * ltensorMat R.T R.M * ((1 : Matrix X X ℂ) ⊗ₖ assocMat Y Y Y) := by
    have e := R.mul_assoc
    rw [← Matrix.mul_assoc R.M (ltensorMat R.T R.E), R.M_ltE, R.lt_rt_E R.M R.M_left,
      ← Matrix.mul_assoc R.M (rtensorMat R.E Y), R.M_rtE, carrierAssocMat_eq, conjTranspose_conjTranspose] at e
    exact e
  have hMr : rtensorMat R.M Y * jt (copyReg X) (R.PT.cable R.PT) Y =
      R.J * (R.M ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) :=
    jt_rtensor (copyReg X) (R.PT.cable R.PT) R.PT R.M R.M_right (Z := Y)
  have hMl : ltensorMat R.T R.M * jt (copyReg X) R.PT (Y × Y) =
      R.J * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.M) :=
    jt_ltensor (copyReg X) R.PT R.T_unitary' R.M R.M_left
  have hA := jt_assoc (Y'' := Y) (copyReg X) copyReg_assoc R.PT R.PT R.T_passLeft (Y' := Y)
  rw [submatrix_assoc_both] at hA
  have hA' : ((1 : Matrix X X ℂ) ⊗ₖ assocMat Y Y Y) * jt (copyReg X) (R.PT.cable R.PT) Y *
      (R.J ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      jt (copyReg X) R.PT (Y × Y) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.J) *
        assocMat (X × Y) (X × Y) (X × Y) := by
    rw [← hA, Matrix.mul_assoc _ _ (assocMat (X × Y) (X × Y) (X × Y)), assocMat_adjoint_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  calc R.m * (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))
      = R.M * (R.J * (R.M ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))) * (R.J ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) := by
        rw [m, ← Matrix.one_mul (1 : Matrix (X × Y) (X × Y) ℂ), mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = R.M * ltensorMat R.T R.M * (((1 : Matrix X X ℂ) ⊗ₖ assocMat Y Y Y) *
          jt (copyReg X) (R.PT.cable R.PT) Y * (R.J ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))) := by
        rw [← hMr, ← Matrix.mul_assoc R.M, hlaw]
        simp only [Matrix.mul_assoc]
    _ = R.M * (ltensorMat R.T R.M * jt (copyReg X) R.PT (Y × Y)) *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.J) * assocMat (X × Y) (X × Y) (X × Y) := by
        rw [hA']
        simp only [Matrix.mul_assoc]
    _ = R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.m) * assocMat (X × Y) (X × Y) (X × Y) := by
        rw [hMl, m, show ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (R.M * R.J)) =
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.M) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.J) by
            rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]

/-- The adjoint of the product reads left-linearly. -/
theorem Mh_left (t : X) : R.Mᴴ * (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) * R.Mᴴ := by
  have h := congrArg Matrix.conjTranspose (R.M_left t)
  have hL : (leftMulR (copyReg X) (Pi.single t 1))ᴴ = leftMulR (copyReg X) (Pi.single t 1) := by
    rw [leftMulR_copyReg, diagonal_conjTranspose, star_single_one]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hL] at h
  exact h.symm

/-- **The point actions on the output move to the second input** of the product. -/
theorem pointAct_m (t : X) : passRightAct (copyReg X) R.PT (Pi.single t 1) * R.m =
    R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ passRightAct (copyReg X) R.PT (Pi.single t 1)) := by
  have h := jt_right (copyReg X) copyReg_assoc R.PT R.PT R.T_passLeft (Y' := Y) (Pi.single t 1)
  calc passRightAct (copyReg X) R.PT (Pi.single t 1) * R.m
      = (R.M * passRightAct (copyReg X) (R.PT.cable R.PT) (Pi.single t 1)) * R.J := by
        rw [R.M_right, m, Matrix.mul_assoc]
    _ = R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ passRightAct (copyReg X) R.PT (Pi.single t 1)) := by
        rw [Matrix.mul_assoc, ← h, m, Matrix.mul_assoc]

/-- **The product is balanced**: the point action on the first input is the left multiplication on the second. -/
theorem m_rho (t : X) : R.m * (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
    R.m * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have h := jt_balanced (copyReg X) copyReg_assoc R.PT (Y' := Y) (Pi.single t 1)
  rw [leftMulR_copyReg] at h
  rw [m, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- The point right action intertwines the adjoint bundle multiplication. -/
theorem rho_mh (t : X) : (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * R.mᴴ =
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) * R.mᴴ := by
  have h := congrArg Matrix.conjTranspose (R.m_rho t)
  have hρ : (passRightAct (copyReg X) R.PT (Pi.single t 1))ᴴ = passRightAct (copyReg X) R.PT (Pi.single t 1) :=
    pointAct_adj R.T R.T_unitary R.T_unitary' t
  have hD : (diagonal (Pi.single t (1 : ℂ)) : Matrix X X ℂ)ᴴ = diagonal (Pi.single t 1) := by
    rw [diagonal_conjTranspose, star_single_one]
  simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hρ, hD] using h

/-- **A matrix with balanced output is fixed by the balancing projection.** -/
theorem J_balanced_of {Z : Type} [Fintype Z] [DecidableEq Z] (N : Matrix ((X × Y) × (X × Y)) Z ℂ)
    (h : ∀ t, (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * N =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) * N) :
    R.Jᴴ * (R.J * N) = N := by
  have hsum : ∑ t, (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) = 1 := by
    have hs : ∑ t, passRightAct (copyReg X) R.PT (Pi.single t 1) = 1 := sum_pointAct R.T R.T_unitary R.T_unitary'
    have e : ∑ t, (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
        (∑ t, passRightAct (copyReg X) R.PT (Pi.single t 1)) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [e, hs, one_kronecker_one]
  have hJ : R.Jᴴ * R.J = ∑ t, pointAct R.T R.T_unitary R.T_unitary' t ⊗ₖ
      (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := jt_conjTranspose_mul R.T R.T_unitary R.T_unitary'
  rw [← Matrix.mul_assoc, hJ, Matrix.sum_mul]
  calc ∑ t, (pointAct R.T R.T_unitary R.T_unitary' t ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) * N
      = ∑ t, (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * N := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hp : passRightAct (copyReg X) R.PT (Pi.single t 1) * passRightAct (copyReg X) R.PT (Pi.single t 1) =
            passRightAct (copyReg X) R.PT (Pi.single t 1) := by
          have e := pointAct_mul R.T R.T_unitary R.T_unitary' t t
          simp only [ite_true] at e
          exact e
        calc (pointAct R.T R.T_unitary R.T_unitary' t ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) * N
            = (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
                (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) * N) := by
              rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          _ = (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * N := by
              rw [← h t, ← Matrix.mul_assoc, ← mul_kronecker_mul, hp, Matrix.mul_one]
    _ = N := by rw [← Matrix.sum_mul, hsum, Matrix.one_mul]

/-- The reassociation is natural from the other side. -/
theorem kron_assocMat_adjoint {A E F : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype F]
    [DecidableEq F] (a : Matrix A A ℂ) (b : Matrix E E ℂ) (c : Matrix F F ℂ) :
    ((a ⊗ₖ b) ⊗ₖ c) * (assocMat A E F)ᴴ = (assocMat A E F)ᴴ * (a ⊗ₖ (b ⊗ₖ c)) := by
  have k := kron_assocMat a b c
  calc ((a ⊗ₖ b) ⊗ₖ c) * (assocMat A E F)ᴴ
      = (assocMat A E F)ᴴ * (assocMat A E F * ((a ⊗ₖ b) ⊗ₖ c)) * (assocMat A E F)ᴴ := by
        rw [← Matrix.mul_assoc (assocMat A E F)ᴴ, assocMat_adjoint_mul, Matrix.one_mul]
    _ = (assocMat A E F)ᴴ * (a ⊗ₖ (b ⊗ₖ c)) := by
        rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, BlockReading.assocMat_mul_adjoint, Matrix.mul_one]

/-- The right side of the Frobenius law has balanced output. -/
theorem frob_rhs_cond (t : X) :
    (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      ((R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ)) =
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) *
      ((R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ)) := by
  have A1 : (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ passRightAct (copyReg X) R.PT (Pi.single t 1)) ⊗ₖ
        (1 : Matrix (X × Y) (X × Y) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, R.pointAct_m t]
  have A2 : (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ passRightAct (copyReg X) R.PT (Pi.single t 1)) ⊗ₖ
        (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ =
      (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ
          (1 : Matrix (X × Y) (X × Y) ℂ))) := by
    rw [Matrix.mul_assoc, kron_assocMat_adjoint, ← Matrix.mul_assoc]
  have A3 : (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ
        (1 : Matrix (X × Y) (X × Y) ℂ))) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) =
      (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
          (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)))) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) := by
    rw [Matrix.mul_assoc _ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (passRightAct (copyReg X) R.PT (Pi.single t 1) ⊗ₖ
        (1 : Matrix (X × Y) (X × Y) ℂ))), ← mul_kronecker_mul, R.rho_mh t, Matrix.one_mul,
      Matrix.mul_assoc _ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
          (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)))), ← mul_kronecker_mul, Matrix.one_mul]
  have A4 : (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
        (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)))) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ := by
    calc (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
            (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))))
        = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * ((((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
            (1 : Matrix (X × Y) (X × Y) ℂ)) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) *
              (assocMat (X × Y) (X × Y) (X × Y))ᴴ) := by
          rw [Matrix.mul_assoc, kron_assocMat_adjoint]
      _ = ((R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
            (1 : Matrix (X × Y) (X × Y) ℂ)) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)))) *
              (assocMat (X × Y) (X × Y) (X × Y))ᴴ := by
          rw [Matrix.mul_assoc]
      _ = (R.m ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ := by
          rw [← mul_kronecker_mul, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      _ = ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ := by
          rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [← Matrix.mul_assoc]
  rw [A1, A2, A3, A4]

/-- **The right side of the Frobenius law is balanced.** -/
theorem frob_rhs_balanced :
    R.Jᴴ * (R.J * ((R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ))) =
    (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) :=
  R.J_balanced_of _ R.frob_rhs_cond

/-- **The projections on the passive legs are absorbed** in the Frobenius composite. -/
theorem frob_E_free : (R.m ⊗ₖ R.E) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ * (R.E ⊗ₖ R.mᴴ) =
    (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) := by
  have hmE : R.mᴴ = ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E) * R.mᴴ := by
    rw [← R.E_adj, ← conjTranspose_one, ← conjTranspose_kronecker, ← conjTranspose_mul, R.m_1E]
  have k1 := kron_assocMat (1 : Matrix (X × Y) (X × Y) ℂ) (1 : Matrix (X × Y) (X × Y) ℂ) R.E
  have k2 := kron_assocMat R.E (1 : Matrix (X × Y) (X × Y) ℂ) (1 : Matrix (X × Y) (X × Y) ℂ)
  rw [one_kronecker_one] at k1 k2
  have k1' := congrArg Matrix.conjTranspose k1
  have k2' := congrArg Matrix.conjTranspose k2
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, R.E_adj] at k1' k2'
  calc (R.m ⊗ₖ R.E) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ * (R.E ⊗ₖ R.mᴴ)
      = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
          (((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ R.E) *
            (assocMat (X × Y) (X × Y) (X × Y))ᴴ) * (R.E ⊗ₖ R.mᴴ) := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
          (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E)) * (R.E ⊗ₖ R.mᴴ)) := by
        rw [← k1']
        simp only [Matrix.mul_assoc]
    _ = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
          ((R.E ⊗ₖ (1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ)) *
            ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ)) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← hmE, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * ((assocMat (X × Y) (X × Y) (X × Y))ᴴ *
          (R.E ⊗ₖ (1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ))) *
            ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (assocMat (X × Y) (X × Y) (X × Y))ᴴ *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) := by
        rw [k2', ← Matrix.mul_assoc (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)), ← mul_kronecker_mul, Matrix.mul_one,
          R.m_E1]

/-- **The Frobenius law** of the product before scaling: `mᴴ m = (m ⊗ 1) α⁻¹ (1 ⊗ mᴴ)`. -/
theorem m_frobenius : R.mᴴ * R.m = (R.m ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
    (assocMat (X × Y) (X × Y) (X × Y))ᴴ * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.mᴴ) := by
  have hfrob := R.frobenius
  rw [carrierAssocMat_eq, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one] at hfrob
  have hA := jt_assoc (Y'' := Y) (copyReg X) copyReg_assoc R.PT R.PT R.T_passLeft (Y' := Y)
  rw [submatrix_assoc_both] at hA
  have h2 : jt (copyReg X) R.PT (Y × Y) = ((1 : Matrix X X ℂ) ⊗ₖ assocMat Y Y Y) *
      (jt (copyReg X) (R.PT.cable R.PT) Y * (R.J ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))) *
        (assocMat (X × Y) (X × Y) (X × Y))ᴴ * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.Jᴴ) := by
    rw [hA, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, R.J_coiso, one_kronecker_one, Matrix.mul_one]
  have h1 : ltensorMat R.T R.Mᴴ * R.J =
      jt (copyReg X) R.PT (Y × Y) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.Mᴴ) :=
    jt_ltensor (copyReg X) R.PT R.T_unitary' R.Mᴴ R.Mh_left
  have hMr : rtensorMat R.M Y * jt (copyReg X) (R.PT.cable R.PT) Y =
      R.J * (R.M ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) :=
    jt_rtensor (copyReg X) (R.PT.cable R.PT) R.PT R.M R.M_right (Z := Y)
  have B7 : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.Jᴴ) * (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.Mᴴ) *
      (R.E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))) = R.E ⊗ₖ R.mᴴ := by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      m, conjTranspose_mul]
  have B6 : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E) * ((R.M ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      ((R.J ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * ((assocMat (X × Y) (X × Y) (X × Y))ᴴ * (R.E ⊗ₖ R.mᴴ)))) =
      (R.m ⊗ₖ R.E) * ((assocMat (X × Y) (X × Y) (X × Y))ᴴ * (R.E ⊗ₖ R.mᴴ)) := by
    rw [← Matrix.mul_assoc (R.M ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)), ← mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.mul_assoc ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E), ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, m]
  have e1 : R.mᴴ * R.m = R.Jᴴ * (R.Mᴴ * R.M * R.J) := by
    rw [m, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hE := R.frob_E_free
  have hb := R.frob_rhs_balanced
  simp only [Matrix.mul_assoc] at hE hb
  rw [e1, ← hfrob]
  simp only [Matrix.mul_assoc]
  rw [R.rt_E_J, ← Matrix.mul_assoc (ltensorMat R.T R.Mᴴ) R.J, h1, h2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ (assocMat Y Y Y)ᴴ) ((1 : Matrix X X ℂ) ⊗ₖ assocMat Y Y Y),
    ← mul_kronecker_mul, Matrix.one_mul, assocMat_adjoint_mul, one_kronecker_one, Matrix.one_mul,
    ← Matrix.mul_assoc (rtensorMat R.M Y) (jt (copyReg X) (R.PT.cable R.PT) Y), hMr]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ltensorMat R.T R.E) R.J, R.lt_E_J]
  simp only [Matrix.mul_assoc]
  rw [B7, B6, hE]
  exact hb

/-! #### The code -/

variable {a b : ℂ} (hab : a * b = 1) (hs : R.s * ((starRingEnd ℂ) a * a) = 1)

include hab in
/-- The scaled bundle multiplication and unit form a supported unital product on `E`. -/
theorem supp_code : SupportedUnitalProduct R.E (a • R.m) (b • R.η₀) where
  output := by rw [Matrix.mul_smul, R.E_m]
  left_input := by rw [Matrix.smul_mul, R.m_E1]
  right_input := by rw [Matrix.smul_mul, R.m_1E]
  unitSupport := by rw [Matrix.mul_smul, R.E_η₀]
  leftUnit := by
    rw [SymPlGH.CopyPartition.insertLeftUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul,
      R.m_unitLeft]
  rightUnit := by
    rw [SymPlGH.CopyPartition.insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul,
      R.m_unitRight]
  assoc := by
    rw [multiplyFirstPair_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.kronecker_smul, Matrix.smul_mul,
      Matrix.mul_smul, multiplyFirstPair_eq, ← Matrix.mul_assoc, R.m_assoc, Matrix.mul_assoc,
      BlockReading.assocMat_mul_adjoint, Matrix.mul_one]

include hab hs in
/-- The scaled bundle multiplication and unit form a special dagger Frobenius matrix algebra on
    `E`. -/
theorem frob_code : SpecialDaggerFrobeniusMatrix (a • R.m) (b • R.η₀) R.E where
  leftUnit := (R.supp_code hab).leftUnit
  rightUnit := (R.supp_code hab).rightUnit
  assoc := (R.supp_code hab).assoc
  special := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, R.m_special, smul_smul]
    rw [show a * star a * R.s = R.s * ((starRingEnd ℂ) a * a) by
      rw [Complex.star_def]; ring, hs, one_smul]
  frobenius := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, R.m_frobenius,
      multiplyFirstPair_smul, multiplyFirstPair_eq, Matrix.kronecker_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- **The code on the underlying space** (Section 15; it is special dagger Frobenius by flattening): on
`K ⊗ Y`, the projection `E`, the product `a • M J̃` through the multiplication map and the unit `b • U η_K`. -/
def code : FrobCode where
  H := X × Y
  P := R.E
  m := a • R.m
  η := b • R.η₀
  idem := R.E_idem
  adj := R.E_adj
  supp := R.supp_code hab
  frob := R.frob_code hab hs

/-- The projection of the bundle code is `E`. -/
theorem code_P : (R.code hab hs).P = R.E := rfl

/-- The unit of the bundle code is `b • (U * colA X)`. -/
theorem code_η : (R.code hab hs).η = b • (R.U * colA X) := rfl


end BundleCodeReads

end SymPlGH.Evaluation.Odd.Codes
