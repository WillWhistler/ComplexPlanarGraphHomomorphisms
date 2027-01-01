module

public import SymPlGH.Paper.Section13NumberedWires
public import SymPlGH.Paper.Section13AdjoiningNumbering
public import SymPlGH.Evaluation.Frames.CarrierTensor
public import SymPlGH.Core.Physical.PhysicalRegularMatrixModel

@[expose] public section

attribute [local simp] Function.swap

/-!
# Numbered wires: the right action, identities at numbered wires, numbered parts, the criterion
# and the closed value (Lemmas 13.19, 13.20, 13.21, 13.23 and the step "Numbered parts")

The setting is that of Lemma 13.19 (adjoining a numbering). `L` is the code `s` of a family `F` of
label wires with `d = n + 2` labels (`full`), whose self-passage fixes the copying tensor. The list
wire has the coordinates `H = Fin (n + 2) → F.X s`; on it the algebra of numberings `N` is the range
of `p = F.regularProjection s n` with the product `m = F.regularMul s n` and the unit
`F.regularUnit s n`. An element of `N` is a vector `w : H → ℂ` with `p w = w` (`InN`). The map
`γ_i : L → N`, "the label numbered `i`", is `NumberedWires.slotMat`, and
`β_i (η ⊗ v) = η γ_i(v)` is `NumberedWires.numberedBeta`.

A wire `Y` is passed by `L` through a matrix `pass : Y ⊗ L ← L ⊗ Y` (for a carrier `P` of the family,
`P.pass s`). The list wire passes `Y` one factor after the other, and the restriction of that passage
to `N ⊗ Y` is `numPass pass = (1 ⊗ p) c` (Lemma 13.19(a)). On `N ⊗ Y` the algebra `N` acts from the
left by its product (`leftAct`) and from the right through the inverse of `numPass pass`
(`rightAct`): `(η ⊗ y) · η' = ∑_j η η'_j ⊗ y_j` where `P_{NY}⁻¹ (y ⊗ η') = ∑_j η'_j ⊗ y_j`.

A map of `N ⊗ Y` to `N ⊗ Y'` is a matrix supported on `p ⊗ 1` on both sides (`IsMapOf`); it
*commutes with both actions* (`CommutesBoth`) if it commutes with the left and the right action of
every element of `N`. The paper's word "position" (for the argument of a table), "numbered part"
(the range of `Θ_i`) and "closed value" (for the element `cl(T)` of Lemma 13.23) are used below.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.NumberedWires
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-! ### The algebra of numberings and its two actions -/

/-- **An element of the algebra of numberings** `N`, the range of `p`. -/
def InN (w : H → ℂ) : Prop := O *ᵥ w = w

/-- The product `η η'` of two elements of `N`. -/
def prod (w w' : H → ℂ) : H → ℂ := fun k => ∑ a, ∑ b, m k (a, b) * w a * w' b

/-- **A central element** of `N`. -/
def IsCentral (z : H → ℂ) : Prop :=
  InN F s n z ∧ ∀ w, InN F s n w → prod F s n z w = prod F s n w z

/-- **A central projection**: a central element whose left multiplication on `N` is an orthogonal
projection. -/
def IsCentralProjection (k : H → ℂ) : Prop :=
  IsCentral F s n k ∧ (leftMulM m k * O)ᴴ = leftMulM m k * O ∧
    (leftMulM m k * O) * (leftMulM m k * O) = leftMulM m k * O

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The passage of `N` through `Y`**: the passage of the list wire, one factor after the other,
restricted to `N ⊗ Y` (Lemma 13.19(a)). -/
def numPass (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) : Matrix (Y × H) (H × Y) ℂ :=
  projectedMatrixPassage O (orderedCablePassage pass (n + 2))

/-- The left action of `w ∈ N` on `N ⊗ Y`. -/
def leftAct (w : H → ℂ) : Matrix (H × Y) (H × Y) ℂ := leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)

/-- The right action of `w ∈ N` on `N ⊗ Y`, through the inverse of the passage of `N`. -/
def rightAct (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (w : H → ℂ) : Matrix (H × Y) (H × Y) ℂ :=
  rightActM m (numPass F s n pass)ᴴ w

/-- **A map of `N ⊗ Y` to `N ⊗ Y'`**: a matrix supported on `N` on both sides. -/
def IsMapOf (T : Matrix (H × Y') (H × Y) ℂ) : Prop :=
  (O ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T = T ∧ T * (O ⊗ₖ (1 : Matrix Y Y ℂ)) = T

/-- **A map that commutes with both actions** of `N`. -/
def CommutesBoth (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ)
    (pass' : Matrix (Y' × F.X s) (F.X s × Y') ℂ) (T : Matrix (H × Y') (H × Y) ℂ) : Prop :=
  IsMapOf F s n T ∧ ∀ w, InN F s n w →
    T * leftAct F s n w = leftAct F s n w * T ∧
      T * rightAct F s n pass w = rightAct F s n pass' w * T

/-- **A map `f : Y → Y'` commutes with the passages** of `L`: `P_{LY'} (1 ⊗ f) = (f ⊗ 1) P_{LY}`,
in entries. -/
def PassesMap (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (pass' : Matrix (Y' × F.X s) (F.X s × Y') ℂ)
    (f : Matrix Y' Y ℂ) : Prop :=
  ∀ a b, passageBlock pass' a b * f = f * passageBlock pass a b

/-- The product takes values in `N`. -/
theorem regularMul_output : O * m = m :=
  physicalRegularProduct_outputSupport (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)

/-- The product vanishes off `N` in its first factor. -/
theorem regularMul_left : m * (O ⊗ₖ (1 : Matrix H H ℂ)) = m :=
  physicalRegularProduct_leftInputSupport (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)

/-- The product vanishes off `N` in its second factor. -/
theorem regularMul_right : m * ((1 : Matrix H H ℂ) ⊗ₖ O) = m :=
  physicalRegularProduct_rightInputSupport (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)

theorem regularMul_output_apply (k : H) (q : H × H) : ∑ j, O k j * m j q = m k q := by
  have h := congrFun (congrFun (regularMul_output F s n) k) q
  rwa [Matrix.mul_apply] at h

theorem regularMul_left_apply (k a b : H) : ∑ a', m k (a', b) * O a' a = m k (a, b) := by
  conv_rhs => rw [← regularMul_left F s n]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [hb]
  · simp

theorem regularMul_right_apply (k a b : H) : ∑ b', m k (a, b') * O b' b = m k (a, b) := by
  conv_rhs => rw [← regularMul_right F s n]
  symm
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [ha]
  · simp

theorem regularProjection_leftMulM (w : H → ℂ) : O * leftMulM m w = leftMulM m w := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← regularMul_output_apply F s n k' (a, k), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem leftMulM_regularProjection (w : H → ℂ) : leftMulM m w * O = leftMulM m w := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← regularMul_right_apply F s n k' a k, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem regularProjection_rightMulM (w : H → ℂ) : O * rightMulM m w = rightMulM m w := by
  ext k' k
  simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← regularMul_output_apply F s n k' (k, a), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulM_regularProjection (w : H → ℂ) : rightMulM m w * O = rightMulM m w := by
  ext k' k
  simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← regularMul_left_apply F s n k' k a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem regularProjection_rightActM {Z : Type} [Fintype Z] [DecidableEq Z]
    (c : Matrix (H × Z) (Z × H) ℂ) (w : H → ℂ) :
    (O ⊗ₖ (1 : Matrix Z Z ℂ)) * rightActM m c w = rightActM m c w := by
  ext ⟨k', y'⟩ ⟨k, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have inner : ∀ j, ∑ y'', (O ⊗ₖ (1 : Matrix Z Z ℂ)) (k', y') (j, y'') * rightActM m c w (j, y'') (k, y)
      = O k' j * rightActM m c w (j, y') (k, y) := by
    intro j
    rw [Finset.sum_eq_single y']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl fun j _ => inner j]
  simp only [rightActM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← regularMul_output_apply F s n k' (k, t), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem regularProjection_leftAct (w : H → ℂ) :
    (O ⊗ₖ (1 : Matrix Y Y ℂ)) * leftAct F s n w = leftAct F s n w := by
  rw [leftAct, ← Matrix.mul_kronecker_mul, Matrix.one_mul, regularProjection_leftMulM]

/-- **An adjoint criterion**: if `A : N ⊗ Z → N` and the `β_j` satisfy `A_j (U ⊗ 1) = V A_j`
for a resolution `∑ A_j^* A_j = O ⊗ 1`, `A_i A_j^* = [i = j] O`, then `U A_i^* = A_i^* V` whenever
`U` is supported on `N` in its rows and `V O = V`. -/
theorem adjoint_of_resolution {Z ι : Type} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix H (H × Z) ℂ) (res : ∑ j, (A j)ᴴ * A j = O ⊗ₖ (1 : Matrix Z Z ℂ))
    (orth : ∀ i j, A i * (A j)ᴴ = if i = j then O else 0) (U : Matrix (H × Z) (H × Z) ℂ)
    (V : Matrix H H ℂ) (hU : (O ⊗ₖ (1 : Matrix Z Z ℂ)) * U = U) (hV : V * O = V)
    (comm : ∀ j, A j * U = V * A j) (i : ι) : U * (A i)ᴴ = (A i)ᴴ * V := by
  calc U * (A i)ᴴ = (∑ j, (A j)ᴴ * A j) * U * (A i)ᴴ := by rw [res, hU]
    _ = ∑ j, (A j)ᴴ * V * (A j * (A i)ᴴ) := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_assoc ((A j)ᴴ), comm, ← Matrix.mul_assoc ((A j)ᴴ) V, Matrix.mul_assoc]
    _ = (A i)ᴴ * V := by
        simp only [orth]
        rw [Finset.sum_eq_single i]
        · simp only [ite_true]; rw [Matrix.mul_assoc, hV]
        · intro j _ hj; simp [hj]
        · simp

/-! ### Maps given by a product with a map of the wire -/

section Generic

variable {G Z : Type} [Fintype G] [DecidableEq G] [Fintype Z] [DecidableEq Z]

/-- Moving the first of four sums to the end. -/
theorem sum4_cycle {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq Z] in
/-- The map `η ⊗ y ↦ η φ(y)` of `N ⊗ Z` to `N`, in entries. -/
theorem mulWith_apply (mm : Matrix G (G × G) ℂ) (φ : Matrix G Z ℂ) (k' η : G) (x : Z) :
    (mm * ((1 : Matrix G G ℂ) ⊗ₖ φ)) k' (η, x) = ∑ c, mm k' (η, c) * φ c x := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single η]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

omit [DecidableEq Z] in
/-- **The right-action criterion**: if `φ(y) w = ∑_j w_j φ(y_j)` for `P⁻¹(y ⊗ w) = ∑_j w_j ⊗ y_j`,
then `η ⊗ y ↦ η φ(y)` carries the right action of `w` on `N ⊗ Z` to the right multiplication. -/
theorem mulWith_rightActM (mm : Matrix G (G × G) ℂ)
    (assoc : ∀ i a b c, ∑ t, mm i (t, c) * mm t (a, b) = ∑ t, mm i (a, t) * mm t (b, c))
    (φ : Matrix G Z ℂ) (cinv : Matrix (G × Z) (Z × G) ℂ) (w : G → ℂ)
    (slide : ∀ t y, ∑ a, ∑ b, mm t (a, b) * φ a y * w b =
      ∑ s, ∑ y', (∑ c, mm t (s, c) * φ c y') * ∑ b, cinv (s, y') (y, b) * w b) :
    mm * ((1 : Matrix G G ℂ) ⊗ₖ φ) * rightActM mm cinv w =
      rightMulM mm w * (mm * ((1 : Matrix G G ℂ) ⊗ₖ φ)) := by
  ext k' ⟨k, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mulWith_apply, rightActM, rightMulM, Matrix.of_apply]
  set B : G → Z → ℂ := fun s x => ∑ b, cinv (s, x) (y, b) * w b with hB
  calc ∑ η, ∑ x, (∑ c, mm k' (η, c) * φ c x) * ∑ s, mm η (k, s) * B s x
      = ∑ η, ∑ x, ∑ c, ∑ s, mm k' (η, c) * φ c x * (mm η (k, s) * B s x) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ c, ∑ s, ∑ η, mm k' (η, c) * φ c x * (mm η (k, s) * B s x) := sum4_cycle _
    _ = ∑ x, ∑ c, ∑ s, ∑ t, mm k' (k, t) * (mm t (s, c) * φ c x * B s x) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun s' _ => ?_
        have h := assoc k' k s' c
        calc ∑ η, mm k' (η, c) * φ c x * (mm η (k, s') * B s' x)
            = (∑ η, mm k' (η, c) * mm η (k, s')) * (φ c x * B s' x) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ t, mm k' (k, t) * mm t (s', c)) * (φ c x * B s' x) := by rw [h]
          _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, ∑ s, ∑ x, ∑ c, mm k' (k, t) * (mm t (s, c) * φ c x * B s x) := by
        rw [sum4_cycle, sum4_cycle, Finset.sum_comm]
    _ = ∑ t, mm k' (k, t) * ∑ s, ∑ x, (∑ c, mm t (s, c) * φ c x) * B s x := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ t, mm k' (k, t) * ∑ a, ∑ b, mm t (a, b) * φ a y * w b := by
        simp only [hB, slide]
    _ = ∑ c, ∑ s, ∑ t, w s * φ c y * (mm k' (k, t) * mm t (c, s)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, ∑ s, ∑ j, w s * φ c y * (mm k' (j, s) * mm j (k, c)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, assoc k' k c s']
    _ = ∑ j, (∑ s, mm k' (j, s) * w s) * ∑ c, mm j (k, c) * φ c y := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum3_rot'' ]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq G] in
/-- Products of left multiplications in an associative algebra. -/
theorem leftMulM_mul_of_assoc (mm : Matrix G (G × G) ℂ)
    (assoc : ∀ i a b c, ∑ t, mm i (t, c) * mm t (a, b) = ∑ t, mm i (a, t) * mm t (b, c))
    (x y : G → ℂ) :
    leftMulM mm x * leftMulM mm y =
      leftMulM mm (fun k => ∑ a, ∑ b, mm k (a, b) * x a * y b) := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ j, ∑ b, ∑ a, mm k' (a, j) * x a * (mm j (b, k) * y b)
      = ∑ a, ∑ b, x a * y b * ∑ j, mm k' (a, j) * mm j (b, k) := by
        rw [sum3_swap13']
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ b, x a * y b * ∑ j, mm k' (j, k) * mm j (a, b) := by simp only [assoc]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [sum3_rot'']
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- A Kronecker product with a sum on the left. -/
theorem numSum_kron {ι A B C D : Type} [Fintype ι] (M : ι → Matrix A B ℂ) (N : Matrix C D ℂ) :
    (∑ i, M i) ⊗ₖ N = ∑ i, M i ⊗ₖ N := by
  ext a b
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- A Kronecker product with a sum on the right. -/
theorem numKron_sum {ι A B C D : Type} [Fintype ι] (M : Matrix A B ℂ) (N : ι → Matrix C D ℂ) :
    M ⊗ₖ (∑ i, N i) = ∑ i, M ⊗ₖ N i := by
  ext a b
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Exchanging the outer and the inner of three sums, in any additive monoid. -/
theorem sum3_swap13_gen {K₁ K₂ K₃ M : Type} [Fintype K₁] [Fintype K₂] [Fintype K₃]
    [AddCommMonoid M] (f : K₁ → K₂ → K₃ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The block `β(· ⊗ e_a)` of a map `β : N ⊗ Z → N`. -/
def rowBlock (β : Matrix G (G × Z) ℂ) (a : Z) : Matrix G G ℂ :=
  Matrix.of fun b η => β b (η, a)

/-- The block `(1 ⊗ e_a^*) β^*` of a map `β^* : N → N ⊗ Z`. -/
def colBlock (β : Matrix (G × Z) G ℂ) (a : Z) : Matrix G G ℂ :=
  Matrix.of fun η b => β (η, a) b

omit [Fintype G] [DecidableEq G] [Fintype Z] [DecidableEq Z] in
theorem rowBlock_ext {β β' : Matrix G (G × Z) ℂ} (h : ∀ a, rowBlock β a = rowBlock β' a) :
    β = β' := by
  ext b ⟨η, a⟩
  exact congrFun (congrFun (h a) b) η

omit [Fintype G] [DecidableEq G] [Fintype Z] [DecidableEq Z] in
theorem colBlock_ext {β β' : Matrix (G × Z) G ℂ} (h : ∀ a, colBlock β a = colBlock β' a) :
    β = β' := by
  ext ⟨η, a⟩ b
  exact congrFun (congrFun (h a) η) b

omit [DecidableEq G] [DecidableEq Z] in
theorem rowBlock_mul (β : Matrix G (G × Z) ℂ) (R : Matrix (G × Z) (G × Z) ℂ) (a : Z) :
    rowBlock (β * R) a = ∑ a', rowBlock β a' * Matrix.of (fun k' k => R (k', a') (k, a)) := by
  ext b η
  simp only [rowBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq G] [DecidableEq Z] in
theorem colBlock_mul (β : Matrix (G × Z) G ℂ) (R : Matrix (G × Z) (G × Z) ℂ) (a : Z) :
    colBlock (R * β) a = ∑ a', Matrix.of (fun k' k => R (k', a) (k, a')) * colBlock β a' := by
  ext b η
  simp only [colBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq G] [Fintype Z] [DecidableEq Z] in
theorem rowBlock_mul_left (V : Matrix G G ℂ) (β : Matrix G (G × Z) ℂ) (a : Z) :
    rowBlock (V * β) a = V * rowBlock β a := by
  ext b η
  simp [rowBlock, Matrix.mul_apply]

omit [DecidableEq G] [Fintype Z] [DecidableEq Z] in
theorem colBlock_mul_right (V : Matrix G G ℂ) (β : Matrix (G × Z) G ℂ) (a : Z) :
    colBlock (β * V) a = colBlock β a * V := by
  ext b η
  simp [colBlock, Matrix.mul_apply]

omit [DecidableEq G] in
theorem rowBlock_mul_kron (β : Matrix G (G × Z) ℂ) (V : Matrix G G ℂ) (a : Z) :
    rowBlock (β * (V ⊗ₖ (1 : Matrix Z Z ℂ))) a = rowBlock β a * V := by
  ext b η
  simp only [rowBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] in
theorem colBlock_kron_mul (β : Matrix (G × Z) G ℂ) (V : Matrix G G ℂ) (a : Z) :
    colBlock ((V ⊗ₖ (1 : Matrix Z Z ℂ)) * β) a = V * colBlock β a := by
  ext b η
  simp only [colBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] in
theorem blk_mul_kron {Z' : Type} (T : Matrix (G × Z') (G × Z) ℂ) (V : Matrix G G ℂ) (a : Z') (b : Z) :
    (Matrix.of fun p q => (T * (V ⊗ₖ (1 : Matrix Z Z ℂ))) (p, a) (q, b)) =
      (Matrix.of fun p q => T (p, a) (q, b)) * V := by
  ext p q
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] in
theorem blk_kron_mul {Z' : Type} [Fintype Z'] [DecidableEq Z'] (T : Matrix (G × Z') (G × Z) ℂ)
    (V : Matrix G G ℂ) (a : Z') (b : Z) :
    (Matrix.of fun p q => ((V ⊗ₖ (1 : Matrix Z' Z' ℂ)) * T) (p, a) (q, b)) =
      V * Matrix.of fun p q => T (p, a) (q, b) := by
  ext p q
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] in
theorem blk_ext {Z' : Type} {T U : Matrix (G × Z') (G × Z) ℂ}
    (h : ∀ a b, (Matrix.of fun p q => T (p, a) (q, b)) = Matrix.of fun p q => U (p, a) (q, b)) :
    T = U := by
  ext ⟨p, a⟩ ⟨q, b⟩
  exact congrFun (congrFun (h a b) p) q

omit [DecidableEq G] in
theorem numBlk_mul {Z' Z'' : Type} [Fintype Z'] (T : Matrix (G × Z'') (G × Z') ℂ)
    (U : Matrix (G × Z') (G × Z) ℂ) (a : Z'') (b : Z) :
    (Matrix.of fun p q => (T * U) (p, a) (q, b)) =
      ∑ c, (Matrix.of fun p q => T (p, a) (q, c)) * Matrix.of fun p q => U (p, c) (q, b) := by
  ext p q
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

end Generic

/-! ### Lemma 13.19: the numbered wires and the right action -/

/-- The slot images lie in `N`. -/
theorem slotImage_supported (i : Fin (n + 2)) (x : F.X s) :
    O * F.slotImage s n i x = F.slotImage s n i x :=
  physicalRegularSlotPoint_supported (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (oneWireBasisPoint (fun _ => x)) i

/-- `γ_i` takes values in `N`. -/
theorem regularProjection_slotMat (i : Fin (n + 2)) : O * slotMat F s n i = slotMat F s n i := by
  ext a x
  have h := congrFun (congrFun (slotImage_supported F s n i x) a) ()
  simpa only [slotMat, Matrix.mul_apply, Matrix.of_apply] using h

/-- The right action of `N` on `N ⊗ L`, through the self-passages. -/
abbrev lineRightAct (w : H → ℂ) : Matrix (H × F.X s) (H × F.X s) ℂ :=
  rightAct F s n (F.cross s s) w

/-- **The numbered wires and the right action (Lemma 13.19), the equation**:
`γ_i(v) η' = ∑_k η'_k γ_i(v_k)`, where `v ⊗ η' ↦ ∑_k η'_k ⊗ v_k` is the passage of `L` through the
list wire (`F.framePass s (n + 2)`); as maps `L ⊗ N → N`,
`m (γ_i ⊗ 1) = m (1 ⊗ γ_i) P`. It holds on the whole list wire, and so on `L ⊗ N`. -/
theorem slotImage_mul_eq (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    m * (slotMat F s n i ⊗ₖ (1 : Matrix H H ℂ)) =
      m * ((1 : Matrix H H ℂ) ⊗ₖ slotMat F s n i) * F.framePass s (n + 2) := by
  have hne : Nonempty (F.X s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  have frame : orderedCablePassage (F.framePass s (n + 2)) (n + 2) *
      (slotMat F s n i ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ slotMat F s n i) * F.framePass s (n + 2) :=
    CodeFamily.opening_slotPassage (F.single s) () n full p (F.frameCarrier s n) i
  have ex := regularMul_exchange F s n
  rw [F.physicalCableBlockExchange_eq_frame s n] at ex
  calc m * (slotMat F s n i ⊗ₖ (1 : Matrix H H ℂ))
      = m * orderedCablePassage (F.framePass s (n + 2)) (n + 2) *
          (slotMat F s n i ⊗ₖ (1 : Matrix H H ℂ)) := by rw [ex]
    _ = _ := by rw [Matrix.mul_assoc, frame, ← Matrix.mul_assoc]

/-- **Lemma 13.19, the unitary of Lemma 13.19(c)**: each `β_i` commutes with the right action of `N`,
the right action on the summand `N` being the multiplication from the right. -/
theorem numberedBeta_rightAction (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2))
    (w : H → ℂ) (hw : InN F s n w) :
    numberedBeta F s n i * lineRightAct F s n w = rightMulM m w * numberedBeta F s n i := by
  have E : ∀ t y b', ∑ a, m t (a, b') * slotMat F s n i a y =
      ∑ s', ∑ y', (∑ c, m t (s', c) * slotMat F s n i c y') * F.framePass s (n + 2) (s', y') (y, b') := by
    intro t y b'
    have h := congrFun (congrFun (slotImage_mul_eq F s n full i) t) (y, b')
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simp only [mulWith_apply] at h
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [← h]
  have hcinv : ∀ s' y' y, ∑ b, (numPass F s n (F.cross s s))ᴴ (s', y') (y, b) * w b =
      ∑ b', F.framePass s (n + 2) (s', y') (y, b') * w b' := by
    intro s' y' y
    have hO : (numPass F s n (F.cross s s))ᴴ = F.framePass s (n + 2) *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ O) := by
      unfold numPass projectedMatrixPassage CodeFamily.framePass
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        F.regularProjection_adjoint s n]
    rw [hO]
    have hw' := fun b' => congrFun hw b'
    simp only [Matrix.mulVec, dotProduct] at hw'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← hw' b', Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine mulWith_rightActM m (regularMul_assoc F s n) _ _ w fun t y => ?_
  simp only [hcinv]
  calc ∑ a, ∑ b, m t (a, b) * slotMat F s n i a y * w b
      = ∑ b, (∑ a, m t (a, b) * slotMat F s n i a y) * w b := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ b, (∑ s', ∑ y', (∑ c, m t (s', c) * slotMat F s n i c y') *
          F.framePass s (n + 2) (s', y') (y, b)) * w b := by simp only [E]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- The formula `β_i^*(η) = ∑_a η γ_i(e_a) ⊗ e_a`. -/
theorem numberedBeta_adjoint_apply (i : Fin (n + 2)) (η : H) (a : F.X s) (k : H) :
    (numberedBeta F s n i)ᴴ (η, a) k = rightImage F s n a i η k := by
  rw [Matrix.conjTranspose_apply, numberedBeta_apply, ← Matrix.conjTranspose_apply,
    rightImage_hermitian]

/-- **Lemma 13.19, the maps `β_i^*`**: each `β_i^* : N → N ⊗ L` commutes with both actions. -/
theorem numberedBeta_adjoint_actions (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2))
    (w : H → ℂ) (hw : InN F s n w) :
    leftAct F s n w * (numberedBeta F s n i)ᴴ = (numberedBeta F s n i)ᴴ * leftMulM m w ∧
      lineRightAct F s n w * (numberedBeta F s n i)ᴴ = (numberedBeta F s n i)ᴴ * rightMulM m w := by
  have res := sum_numberedBeta_adjoint_mul F s n full
  have orth := numberedBeta_mul_adjoint F s n full
  refine ⟨adjoint_of_resolution F s n _ res orth _ _ (regularProjection_leftAct F s n w)
      (leftMulM_regularProjection F s n w) (fun j => numberedBeta_leftAction F s n j w) i,
    adjoint_of_resolution F s n _ res orth _ _ (regularProjection_rightActM F s n _ w)
      (rightMulM_regularProjection F s n w)
      (fun j => numberedBeta_rightAction F s n full j w hw) i⟩

/-! #### The algebra of numberings: units and multiplications -/

theorem sdf : SpecialDaggerFrobeniusMatrix m
    (physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
      (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)) O :=
  physicalRegularProduct_specialDaggerFrobenius (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (F.selfPorts_flip s)

/-- The unit on the left, in entries. -/
theorem numUnit_left_apply (k b : H) : ∑ a, m k (a, b) * F.regularUnit s n a = O k b := by
  have h := congrFun (congrFun (sdf F s n).leftUnit k) b
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [insertLeftUnit, CodeFamily.regularUnit]
  · intro b' _ hb; simp [insertLeftUnit, hb]
  · simp

/-- The unit on the right, in entries. -/
theorem numUnit_right_apply (k b : H) : ∑ a, m k (b, a) * F.regularUnit s n a = O k b := by
  have h := congrFun (congrFun (sdf F s n).rightUnit k) b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b] at h
  · rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [insertRightUnit, CodeFamily.regularUnit]
  · intro b' _ hb
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [insertRightUnit, hb]
  · simp

/-- `lm_x 1 = x` for `x ∈ N`. -/
theorem leftMulM_unit {x : H → ℂ} (hx : InN F s n x) :
    leftMulM m x *ᵥ F.regularUnit s n = x := by
  funext k
  have hk := congrFun hx k
  simp only [Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply] at hk ⊢
  rw [← hk]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← numUnit_right_apply F s n k a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `lm_x y = ρ_y x`: the left multiplication by `x` and the right multiplication by `y` agree on
the other factor. -/
theorem leftMulM_mulVec_eq (x y : H → ℂ) : leftMulM m x *ᵥ y = rightMulM m y *ᵥ x := by
  funext k
  simp only [Matrix.mulVec, dotProduct, leftMulM, rightMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `lm_x y` is the product `x y`. -/
theorem leftMulM_mulVec_eq_prod (x y : H → ℂ) : leftMulM m x *ᵥ y = prod F s n x y := by
  funext k
  simp only [Matrix.mulVec, dotProduct, leftMulM, prod, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem inN_column (b : H) : InN F s n (fun j => O j b) := by
  funext k
  have h := congrFun (congrFun (F.regularProjection_idem s n) k) b
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

/-- Two maps of `N` with `V O = V` that agree on `N` are equal. -/
theorem eq_of_mulVec_eq {V W : Matrix H H ℂ} (hV : V * O = V) (hW : W * O = W)
    (h : ∀ x, InN F s n x → V *ᵥ x = W *ᵥ x) : V = W := by
  rw [← hV, ← hW]
  ext k b
  have e := congrFun (h _ (inN_column F s n b)) k
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

/-- **A map of `N` that commutes with the left multiplications is the right multiplication by
the image of `1_N`.** -/
theorem eq_rightMulM_of_commute {V : Matrix H H ℂ} (hV : V * O = V)
    (comm : ∀ x, InN F s n x → V * leftMulM m x = leftMulM m x * V) :
    V = rightMulM m (V *ᵥ F.regularUnit s n) := by
  refine eq_of_mulVec_eq F s n hV (rightMulM_regularProjection F s n _) fun x hx => ?_
  calc V *ᵥ x = V *ᵥ (leftMulM m x *ᵥ F.regularUnit s n) := by rw [leftMulM_unit F s n hx]
    _ = (leftMulM m x * V) *ᵥ F.regularUnit s n := by rw [Matrix.mulVec_mulVec, comm x hx]
    _ = leftMulM m x *ᵥ (V *ᵥ F.regularUnit s n) := by rw [Matrix.mulVec_mulVec]
    _ = _ := leftMulM_mulVec_eq F s n x _

/-- Products of left multiplications. -/
theorem leftMulM_mul (x y : H → ℂ) :
    leftMulM m x * leftMulM m y = leftMulM m (prod F s n x y) :=
  leftMulM_mul_of_assoc _ (regularMul_assoc F s n) x y

/-- For a central element `z`, the right multiplication on `N` is the left multiplication. -/
theorem rightMulM_eq_leftMulM_of_central {z : H → ℂ} (hz : IsCentral F s n z) :
    rightMulM m z = leftMulM m z * O := by
  refine eq_of_mulVec_eq F s n (rightMulM_regularProjection F s n _) ?_ fun x hx => ?_
  · rw [Matrix.mul_assoc, F.regularProjection_idem s n]
  · rw [← Matrix.mulVec_mulVec, hx, ← leftMulM_mulVec_eq, leftMulM_mulVec_eq_prod,
      leftMulM_mulVec_eq_prod, hz.2 x hx]

/-! #### Blocks of a map of `N ⊗ Y` -/

/-- The block `T_{ab}` of a map of `N ⊗ Y`, an operator on `N`. -/
def numBlock (T : Matrix (H × Y') (H × Y) ℂ) (a : Y') (b : Y) : Matrix H H ℂ :=
  Matrix.of fun k' k => T (k', a) (k, b)

/-- `P⁻¹(y ⊗ w)` read at the label `a` of `Y`: the vector `∑_h P⁻¹(t, a)(y, h) w_h`. -/
def passVec (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (a y : Y) (w : H → ℂ) : H → ℂ :=
  fun t => ∑ h, (numPass F s n pass)ᴴ (t, a) (y, h) * w h

theorem block_rightAct (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (w : H → ℂ) (a b : Y) :
    numBlock F s n (rightAct F s n pass w) a b = rightMulM m (passVec F s n pass a b w) := by
  ext k' k
  simp [numBlock, rightAct, rightActM, rightMulM, passVec]

theorem block_mul {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (T : Matrix (H × Y'') (H × Y') ℂ)
    (U : Matrix (H × Y') (H × Y) ℂ) (a : Y'') (b : Y) :
    numBlock F s n (T * U) a b = ∑ c, numBlock F s n T a c * numBlock F s n U c b := by
  ext k' k
  simp only [numBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

theorem block_leftAct_mul (T : Matrix (H × Y) (H × Y) ℂ) (x : H → ℂ) (a b : Y) :
    numBlock F s n (T * leftAct F s n x) a b = numBlock F s n T a b * leftMulM m x ∧
      numBlock F s n (leftAct F s n x * T) a b = leftMulM m x * numBlock F s n T a b := by
  constructor
  · rw [block_mul]
    rw [Finset.sum_eq_single b]
    · congr 1; ext k' k; simp [numBlock, leftAct]
    · intro c _ hc
      have : numBlock F s n (leftAct F s n x) c b = 0 := by ext k' k; simp [numBlock, leftAct, hc]
      rw [this, Matrix.mul_zero]
    · simp
  · rw [block_mul]
    rw [Finset.sum_eq_single a]
    · congr 1; ext k' k; simp [numBlock, leftAct]
    · intro c _ hc
      have : numBlock F s n (leftAct F s n x) a c = 0 := by ext k' k; simp [numBlock, leftAct, Ne.symm hc]
      rw [this, Matrix.zero_mul]
    · simp

/-- **A regular passage**: the list wire passes `Y` by a passage that commutes with `p`
(Lemma 13.19(a)). -/
def RegPass (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) : Prop :=
  orderedCablePassage pass (n + 2) * (O ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ O) * orderedCablePassage pass (n + 2)

/-- A passage with a magic array of entries that satisfies the Yang-Baxter relation with the
self-passage is regular. -/
theorem regPass_of (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (magic : CheckerboardBlockProjections pass)
    (braid : ProbeHalfBraid (F.cross s s) pass pass) : RegPass F s n pass := by
  have squares := magic.ordered_copy_squares
  exact physicalDistinctTupleProjection_generatorPassNatural (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    pass squares.1 squares.2 braid.ordered_exchange_square

theorem regPass_carrier (P : F.Carrier Y) : RegPass F s n (P.pass s) :=
  CodeFamily.cable_regular F s P n

/-- The passage vector stays in `N`. -/
theorem passVec_inN' {pass : Matrix (Y × F.X s) (F.X s × Y) ℂ} (reg : RegPass F s n pass)
    (a y : Y) (w : H → ℂ) : InN F s n (passVec F s n pass a y w) := by
  have hO : ((O ⊗ₖ (1 : Matrix Y Y ℂ)) * (numPass F s n pass)ᴴ) =
      (numPass F s n pass)ᴴ := by
    have r := congrArg Matrix.conjTranspose reg
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      F.regularProjection_adjoint s n] at r
    unfold numPass projectedMatrixPassage
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      F.regularProjection_adjoint s n, ← Matrix.mul_assoc, r, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, F.regularProjection_idem s n]
  funext t
  simp only [Matrix.mulVec, dotProduct, passVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e := congrFun (congrFun hO (t, a)) (y, h)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one]; ring
  · intro c _ hc; simp [Ne.symm hc]
  · simp

theorem passVec_inN (P : F.Carrier Y) (a y : Y) (w : H → ℂ) :
    InN F s n (passVec F s n (P.pass s) a y w) :=
  passVec_inN' F s n (regPass_carrier F s n P) a y w

/-- The inverse of the restricted passage, in entries. -/
theorem numPass_adjoint_apply (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (t : H) (a y : Y) (h : H) :
    (numPass F s n pass)ᴴ (t, a) (y, h) =
      ∑ h₁, (orderedCablePassage pass (n + 2))ᴴ (t, a) (y, h₁) * O h₁ h := by
  simp only [numPass, projectedMatrixPassage, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, F.regularProjection_adjoint s n]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp
  · intro y₁ _ hy
    refine Finset.sum_eq_zero fun h₁ _ => ?_
    simp [hy]
  · simp

/-- With `w ∈ N`, the passage vector is read off the cable passage itself. -/
theorem passVec_eq_cable (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (a y : Y) {w : H → ℂ}
    (hw : InN F s n w) :
    passVec F s n pass a y w = fun t => ∑ h, (orderedCablePassage pass (n + 2))ᴴ (t, a) (y, h) * w h := by
  funext t
  have hw' := fun b => congrFun hw b
  simp only [Matrix.mulVec, dotProduct] at hw'
  simp only [passVec, numPass_adjoint_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [← hw' h₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The list wire passes `Y₁ ⊗ Y₂` one factor after the other**: the passage vector through
`Y₁ ⊗ Y₂` is that through `Y₂` followed by that through `Y₁`. -/
theorem passVec_successive {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (p₁ : Matrix (Y₁ × F.X s) (F.X s × Y₁) ℂ) (p₂ : Matrix (Y₂ × F.X s) (F.X s × Y₂) ℂ)
    (reg₂ : RegPass F s n p₂) (a₁ y₁ : Y₁) (a₂ y₂ : Y₂) {w : H → ℂ} (hw : InN F s n w) :
    passVec F s n (successiveCarrierPassage p₁ p₂) (a₁, a₂) (y₁, y₂) w =
      passVec F s n p₁ a₁ y₁ (passVec F s n p₂ a₂ y₂ w) := by
  rw [passVec_eq_cable F s n _ _ _ hw, passVec_eq_cable F s n _ _ _ (passVec_inN' F s n reg₂ a₂ y₂ w),
    passVec_eq_cable F s n _ _ _ hw]
  funext t
  rw [orderedCablePassage_successiveCarrierPassage, successiveCarrierPassage_adjoint]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem passVec_tensor {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂) (a₁ y₁ : Y₁) (a₂ y₂ : Y₂) {w : H → ℂ}
    (hw : InN F s n w) :
    passVec F s n ((P₁.tensor P₂).pass s) (a₁, a₂) (y₁, y₂) w =
      passVec F s n (P₁.pass s) a₁ y₁ (passVec F s n (P₂.pass s) a₂ y₂ w) := by
  rw [passVec_eq_cable F s n _ _ _ hw, passVec_eq_cable F s n _ _ _ (passVec_inN F s n P₂ a₂ y₂ w),
    passVec_eq_cable F s n _ _ _ hw]
  funext t
  rw [CodeFamily.Carrier.tensor_pass, orderedCablePassage_successiveCarrierPassage,
    successiveCarrierPassage_adjoint]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The numBlock of `1 ⊗ f`. -/
theorem block_one_kron {Z : Type} [Fintype Z] [DecidableEq Z] (f : Matrix Y' Z ℂ) (a : Y') (b : Z) :
    numBlock F s n ((1 : Matrix H H ℂ) ⊗ₖ f) a b = f a b • (1 : Matrix H H ℂ) := by
  ext k' k
  simp [numBlock, Matrix.one_apply, mul_comm]

/-! ### Lemma 13.20: identities at numbered wires -/

/-- The list `L^{k+1}` of label wires, with the coordinates `Fin (k + 1) → F.X s`; `L` passes it by
`F.framePass s (k + 1)`. -/
abbrev Lw (k : ℕ) : Type := Fin (k + 1) → F.X s

/-- The right multiplication by `γ_{j_1}(v_1) ⋯ γ_{j_k}(v_k)`, that is `R_{γ_{j_k}(v_k)} ⋯ R_{γ_{j_1}(v_1)}`. -/
def rprod : (k : ℕ) → (Fin (k + 1) → Fin (n + 2)) → Lw F s k → Matrix H H ℂ
  | 0, J, v => rightImage F s n (v 0) (J 0)
  | k + 1, J, v => rightImage F s n (v (Fin.last (k + 1))) (J (Fin.last (k + 1))) *
      rprod k (fun i => J (Fin.castSucc i)) (fun i => v (Fin.castSucc i))

/-- The same factors in the other order, `R_{γ_{j_1}(v_1)} ⋯ R_{γ_{j_k}(v_k)}`: the right
multiplication by `γ_{j_k}(v_k) ⋯ γ_{j_1}(v_1)`. -/
def rprodRev : (k : ℕ) → (Fin (k + 1) → Fin (n + 2)) → Lw F s k → Matrix H H ℂ
  | 0, J, v => rightImage F s n (v 0) (J 0)
  | k + 1, J, v => rprodRev k (fun i => J (Fin.castSucc i)) (fun i => v (Fin.castSucc i)) *
      rightImage F s n (v (Fin.last (k + 1))) (J (Fin.last (k + 1)))

/-- `β_{j_1 ⋯ j_k} (η ⊗ v_1 ⊗ ⋯ ⊗ v_k) = η γ_{j_1}(v_1) ⋯ γ_{j_k}(v_k)`. -/
def betaWord (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) : Matrix H (H × Lw F s k) ℂ :=
  Matrix.of fun b q => rprod F s n k J q.2 b q.1

theorem rprod_adjoint : ∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (v : Lw F s k),
    (rprod F s n k J v)ᴴ = rprodRev F s n k J v
  | 0, J, v => rightImage_hermitian F s n _ _
  | k + 1, J, v => by
    rw [rprod, rprodRev, Matrix.conjTranspose_mul, rprod_adjoint k, rightImage_hermitian]

/-- Relabelling the passed wire relabels the passage vectors. -/
theorem passVec_reindex {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : B ≃ A) (p : Matrix (A × F.X s) (F.X s × A) ℂ) (a y : B) (w : H → ℂ) :
    passVec F s n (reindexCarrierPassage e p) a y w = passVec F s n p (e a) (e y) w := by
  funext t
  simp only [passVec, numPass_adjoint_apply, orderedCablePassage_reindexCarrier]
  rfl

theorem regPass_framePass (q : ℕ) : RegPass F s n (F.framePass s (q + 1)) :=
  regPass_of F s n _ (F.framePass_magic s q) (F.framePass_braid s q)

/-- The passage through one slot is the self-passage. -/
theorem passVec_framePass_one (a y : Fin 1 → F.X s) (w : H → ℂ) :
    passVec F s n (F.framePass s 1) a y w = passVec F s n (F.cross s s) (a 0) (y 0) w := by
  rw [CodeFamily.framePass_one, passVec_reindex]
  rfl

theorem passVec_framePass_one' (a y : Fin (0 + 1) → F.X s) (w : H → ℂ) :
    passVec F s n (F.framePass s (0 + 1)) a y w = passVec F s n (F.cross s s) (a 0) (y 0) w :=
  passVec_framePass_one F s n a y w

/-- **The list wire passes `L^{k+2}` one factor after the other**: through the last `L`, then
through the first `k + 1`. -/
theorem passVec_framePass_append (k : ℕ) (u u' : Fin (k + 1) → F.X s) (t t' : Fin 1 → F.X s)
    {w : H → ℂ} (hw : InN F s n w) :
    passVec F s n (F.framePass s (k + 2)) (Fin.appendEquiv (k + 1) 1 (u', t'))
        (Fin.appendEquiv (k + 1) 1 (u, t)) w =
      passVec F s n (F.framePass s (k + 1)) u' u (passVec F s n (F.cross s s) (t' 0) (t 0) w) := by
  rw [CodeFamily.framePass_succ, passVec_reindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    passVec_successive F s n _ _ (regPass_framePass F s n 0) _ _ _ _ hw, passVec_framePass_one]

theorem append_castSucc (k : ℕ) (u : Fin (k + 1) → F.X s) (t : Fin 1 → F.X s) (i : Fin (k + 1)) :
    Fin.appendEquiv (k + 1) 1 (u, t) (Fin.castSucc i) = u i := by
  change Fin.append u t (Fin.castAdd 1 i) = u i
  exact Fin.append_left u t i

theorem numAppend_last (k : ℕ) (u : Fin (k + 1) → F.X s) (t : Fin 1 → F.X s) :
    Fin.appendEquiv (k + 1) 1 (u, t) (Fin.last (k + 1)) = t 0 := by
  have : Fin.last (k + 1) = Fin.natAdd (k + 1) (0 : Fin 1) := Fin.ext (by simp)
  rw [this]
  change Fin.append u t (Fin.natAdd (k + 1) 0) = t 0
  exact Fin.append_right u t 0

/-- The blocks of the relation `R_w β_i^* = β_i^* ρ_w` of Lemma 13.19. -/
theorem rightImage_slide (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) {v : H → ℂ}
    (hv : InN F s n v) (a : F.X s) :
    ∑ a', rightMulM m (passVec F s n (F.cross s s) a a' v) * rightImage F s n a' i =
      rightImage F s n a i * rightMulM m v := by
  have h := (numberedBeta_adjoint_actions F s n full i v hv).2
  ext η k
  have e := congrFun (congrFun h (η, a)) k
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [numberedBeta_adjoint_apply] at e
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  rw [← e, Finset.sum_comm]
  rfl

/-- The blocks of `β_i R_w = ρ_w β_i` (Lemma 13.19). -/
theorem rightImage_slide' (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) {v : H → ℂ}
    (hv : InN F s n v) (a : F.X s) :
    ∑ a', rightImage F s n a' i * rightMulM m (passVec F s n (F.cross s s) a' a v) =
      rightMulM m v * rightImage F s n a i := by
  have h := numberedBeta_rightAction F s n full i v hv
  ext b η
  have e := congrFun (congrFun h b) (η, a)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [numberedBeta_apply] at e
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  convert e using 2
  rfl

/-- **The slide of `β_{j_1 ⋯ j_k}`** in blocks: `∑_{a'} R_J(a') ρ(P⁻¹ … w) = ρ_w R_J(a)`. -/
theorem rprod_slide (full : Fintype.card (F.X s) = n + 2) :
    ∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (a : Lw F s k) {w : H → ℂ}, InN F s n w →
      ∑ a', rprod F s n k J a' * rightMulM m (passVec F s n (F.framePass s (k + 1)) a' a w) =
        rightMulM m w * rprod F s n k J a
  | 0, J, a, w, hw => by
    simp only [rprod, passVec_framePass_one']
    rw [← rightImage_slide' F s n full (J 0) hw (a 0)]
    exact Fintype.sum_equiv (oneCodeIndex (F.X s)) _ _ fun a' => by
      rw [show (oneCodeIndex (F.X s)) a' = a' 0 from rfl]
  | k + 1, J, a, w, hw => by
    obtain ⟨⟨u, t⟩, rfl⟩ := (Fin.appendEquiv (k + 1) 1).surjective a
    have e1 : ∀ u' t', rprod F s n (k + 1) J (Fin.appendEquiv (k + 1) 1 (u', t')) =
        rightImage F s n (t' 0) (J (Fin.last (k + 1))) *
          rprod F s n k (fun i => J (Fin.castSucc i)) u' := by
      intro u' t'
      simp only [rprod, append_castSucc, numAppend_last]
    have inner : ∀ t' : Fin 1 → F.X s, ∑ u', rprod F s n k (fun i => J (Fin.castSucc i)) u' *
        rightMulM m (passVec F s n (F.framePass s (k + 1)) u' u
          (passVec F s n (F.cross s s) (t' 0) (t 0) w)) =
        rightMulM m (passVec F s n (F.cross s s) (t' 0) (t 0) w) *
          rprod F s n k (fun i => J (Fin.castSucc i)) u := fun t' =>
      rprod_slide full k _ u (passVec_inN' F s n (regPass_of F s n _ (F.magic s s) (F.braid s s s)) _ _ w)
    rw [← (Fin.appendEquiv (k + 1) 1).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e1, passVec_framePass_append F s n k _ _ _ _ hw]
    have step : ∀ t' : Fin 1 → F.X s, ∑ u', rightImage F s n (t' 0) (J (Fin.last (k + 1))) *
        rprod F s n k (fun i => J (Fin.castSucc i)) u' *
        rightMulM m (passVec F s n (F.framePass s (k + 1)) u' u
          (passVec F s n (F.cross s s) (t' 0) (t 0) w)) =
        rightImage F s n (t' 0) (J (Fin.last (k + 1))) *
          rightMulM m (passVec F s n (F.cross s s) (t' 0) (t 0) w) *
          rprod F s n k (fun i => J (Fin.castSucc i)) u := by
      intro t'
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_sum, inner t']
    rw [Finset.sum_congr rfl fun t' _ => step t', ← Matrix.sum_mul,
      ← Matrix.mul_assoc (rightMulM m w)]
    refine congrArg (fun M => M * rprod F s n k (fun i => J (Fin.castSucc i)) u) ?_
    refine (Fintype.sum_equiv (oneCodeIndex (F.X s)) _ _ fun t' => ?_).trans
      (rightImage_slide' F s n full _ hw (t 0))
    rw [show (oneCodeIndex (F.X s)) t' = t' 0 from rfl]

/-- **The slide of `β_{j_1 ⋯ j_k}^*`** in blocks. -/
theorem rprodRev_slide (full : Fintype.card (F.X s) = n + 2) :
    ∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (a : Lw F s k) {w : H → ℂ}, InN F s n w →
      ∑ a', rightMulM m (passVec F s n (F.framePass s (k + 1)) a a' w) * rprodRev F s n k J a' =
        rprodRev F s n k J a * rightMulM m w
  | 0, J, a, w, hw => by
    simp only [rprodRev, passVec_framePass_one']
    rw [← rightImage_slide F s n full (J 0) hw (a 0)]
    exact Fintype.sum_equiv (oneCodeIndex (F.X s)) _ _ fun a' => by
      rw [show (oneCodeIndex (F.X s)) a' = a' 0 from rfl]
  | k + 1, J, a, w, hw => by
    obtain ⟨⟨u, t⟩, rfl⟩ := (Fin.appendEquiv (k + 1) 1).surjective a
    have e1 : ∀ u' t', rprodRev F s n (k + 1) J (Fin.appendEquiv (k + 1) 1 (u', t')) =
        rprodRev F s n k (fun i => J (Fin.castSucc i)) u' *
          rightImage F s n (t' 0) (J (Fin.last (k + 1))) := by
      intro u' t'
      simp only [rprodRev, append_castSucc, numAppend_last]
    have inner : ∀ t' : Fin 1 → F.X s, ∑ u', rightMulM m (passVec F s n (F.framePass s (k + 1)) u u'
          (passVec F s n (F.cross s s) (t 0) (t' 0) w)) *
        rprodRev F s n k (fun i => J (Fin.castSucc i)) u' =
        rprodRev F s n k (fun i => J (Fin.castSucc i)) u *
          rightMulM m (passVec F s n (F.cross s s) (t 0) (t' 0) w) := fun t' =>
      rprodRev_slide full k _ u (passVec_inN' F s n (regPass_of F s n _ (F.magic s s) (F.braid s s s)) _ _ w)
    rw [← (Fin.appendEquiv (k + 1) 1).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e1, passVec_framePass_append F s n k _ _ _ _ hw]
    have step : ∀ t' : Fin 1 → F.X s, ∑ u', rightMulM m (passVec F s n (F.framePass s (k + 1)) u u'
          (passVec F s n (F.cross s s) (t 0) (t' 0) w)) *
        (rprodRev F s n k (fun i => J (Fin.castSucc i)) u' *
          rightImage F s n (t' 0) (J (Fin.last (k + 1)))) =
        rprodRev F s n k (fun i => J (Fin.castSucc i)) u *
          (rightMulM m (passVec F s n (F.cross s s) (t 0) (t' 0) w) *
            rightImage F s n (t' 0) (J (Fin.last (k + 1)))) := by
      intro t'
      simp only [← Matrix.mul_assoc]
      rw [← Matrix.sum_mul, inner t']
    rw [Finset.sum_congr rfl fun t' _ => step t', ← Matrix.mul_sum, Matrix.mul_assoc]
    refine congrArg (fun M => rprodRev F s n k (fun i => J (Fin.castSucc i)) u * M) ?_
    refine (Fintype.sum_equiv (oneCodeIndex (F.X s)) _ _ fun t' => ?_).trans
      (rightImage_slide F s n full _ hw (t 0))
    rw [show (oneCodeIndex (F.X s)) t' = t' 0 from rfl]

theorem rprod_leftMulM : ∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (a : Lw F s k) (w : H → ℂ),
    rprod F s n k J a * leftMulM m w = leftMulM m w * rprod F s n k J a
  | 0, J, a, w => rightMulM_leftMulM F s n w _
  | k + 1, J, a, w => by
    rw [rprod, Matrix.mul_assoc, rprod_leftMulM k, ← Matrix.mul_assoc, rightImage,
      rightMulM_leftMulM, Matrix.mul_assoc]

theorem rprodRev_leftMulM : ∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (a : Lw F s k) (w : H → ℂ),
    rprodRev F s n k J a * leftMulM m w = leftMulM m w * rprodRev F s n k J a
  | 0, J, a, w => rightMulM_leftMulM F s n w _
  | k + 1, J, a, w => by
    rw [rprodRev, Matrix.mul_assoc, rightImage, rightMulM_leftMulM, ← Matrix.mul_assoc,
      rprodRev_leftMulM k, Matrix.mul_assoc]

theorem rowBlock_betaWord (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (a : Lw F s k) :
    rowBlock (betaWord F s n k J) a = rprod F s n k J a := by
  ext b η; rfl

theorem colBlock_betaWord_adjoint (k : ℕ) (J : Fin (k + 1) → Fin (n + 2))
    (adj : ∀ η a b, (betaWord F s n k J)ᴴ (η, a) b = rprodRev F s n k J a η b) (a : Lw F s k) :
    colBlock (betaWord F s n k J)ᴴ a = rprodRev F s n k J a := by
  ext η b; exact adj η a b

/-- **Lemma 13.20(a)**: `β_{j_1 ⋯ j_k}` and its adjoint commute with both actions of `N`, the right
action on `N ⊗ L^k` being taken through the passage of `L` through `L^k`. -/
theorem betaWord_actions (full : Fintype.card (F.X s) = n + 2) (k : ℕ)
    (J : Fin (k + 1) → Fin (n + 2)) (w : H → ℂ) (hw : InN F s n w) :
    betaWord F s n k J * leftAct F s n w = leftMulM m w * betaWord F s n k J ∧
      betaWord F s n k J * rightAct F s n (F.framePass s (k + 1)) w =
        rightMulM m w * betaWord F s n k J ∧
      leftAct F s n w * (betaWord F s n k J)ᴴ = (betaWord F s n k J)ᴴ * leftMulM m w ∧
      rightAct F s n (F.framePass s (k + 1)) w * (betaWord F s n k J)ᴴ =
        (betaWord F s n k J)ᴴ * rightMulM m w := by
  have adj : ∀ η a b, (betaWord F s n k J)ᴴ (η, a) b = rprodRev F s n k J a η b := by
    intro η a b
    rw [← rprod_adjoint, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine rowBlock_ext fun a => ?_
    refine (rowBlock_mul_kron _ _ a).trans (Eq.trans ?_ (rowBlock_mul_left _ _ a).symm)
    rw [rowBlock_betaWord, rprod_leftMulM]
  · refine rowBlock_ext fun a => ?_
    refine (rowBlock_mul _ _ a).trans (Eq.trans ?_ (rowBlock_mul_left _ _ a).symm)
    simp only [rowBlock_betaWord]
    have hb : ∀ a', (Matrix.of fun p q => rightAct F s n (F.framePass s (k + 1)) w (p, a') (q, a)) =
        rightMulM m (passVec F s n (F.framePass s (k + 1)) a' a w) := fun a' => block_rightAct F s n _ w a' a
    simp only [hb]
    exact rprod_slide F s n full k J a hw
  · refine colBlock_ext fun a => ?_
    refine (colBlock_kron_mul _ _ a).trans (Eq.trans ?_ (colBlock_mul_right _ _ a).symm)
    rw [colBlock_betaWord_adjoint F s n k J adj, rprodRev_leftMulM]
  · refine colBlock_ext fun a => ?_
    refine (colBlock_mul _ _ a).trans (Eq.trans ?_ (colBlock_mul_right _ _ a).symm)
    simp only [colBlock_betaWord_adjoint F s n k J adj]
    have hb : ∀ a', (Matrix.of fun p q => rightAct F s n (F.framePass s (k + 1)) w (p, a) (q, a')) =
        rightMulM m (passVec F s n (F.framePass s (k + 1)) a a' w) := fun a' => block_rightAct F s n _ w a a'
    simp only [hb]
    exact rprodRev_slide F s n full k J a hw

/-- The formula of Lemma 13.20(a) for the adjoint:
`β^*(η) = ∑_{a} η γ_{j_k}(e_{a_k}) ⋯ γ_{j_1}(e_{a_1}) ⊗ e_{a_1} ⊗ ⋯ ⊗ e_{a_k}`, the coefficient of
`e_η ⊗ e_a` in `β^*(e_b)` being that of `e_η` in `e_b γ_{j_k}(e_{a_k}) ⋯ γ_{j_1}(e_{a_1})`. -/
theorem betaWord_adjoint_apply (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (η : H) (a : Lw F s k)
    (b : H) : (betaWord F s n k J)ᴴ (η, a) b = rprodRev F s n k J a η b := by
  rw [← rprod_adjoint, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  rfl

/-- **The map `t` with the wire numbered `j_i` at its `i`th label leg**:
`t_{j_1 ⋯ j_k} = (1 ⊗ t) (β_{j_1 ⋯ j_k}^* ⊗ 1) : N ⊗ X → N ⊗ Y`. -/
def numberedMap {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) (J : Fin (k + 1) → Fin (n + 2))
    (t : Matrix Y (Lw F s k × X) ℂ) : Matrix (H × Y) (H × X) ℂ :=
  Matrix.of fun p q => ∑ a : Lw F s k, t p.2 (a, q.2) * (betaWord F s n k J)ᴴ (p.1, a) q.1

/-- **Lemma 13.19(d) for passages of `L`**: a map `f : Y → Y'` with `P_{LY'} (1 ⊗ f) = (f ⊗ 1) P_{LY}`
commutes, tensored with the identity of `N`, with the right actions. -/
theorem passMap_rightAct {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (p : Matrix (Y₁ × F.X s) (F.X s × Y₁) ℂ) (q : Matrix (Y₂ × F.X s) (F.X s × Y₂) ℂ)
    (up : pᴴ * p = 1 ∧ p * pᴴ = 1) (uq : qᴴ * q = 1 ∧ q * qᴴ = 1) (f : Matrix Y₂ Y₁ ℂ)
    (natural : q * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * p)
    (w : H → ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ f) * rightAct F s n p w = rightAct F s n q w * ((1 : Matrix H H ℂ) ⊗ₖ f) := by
  refine SymPlGH.Paper.AdjoiningNumbering.rightActM_carrierMap _ _ _ f ?_ w
  have cable : orderedCablePassage q (n + 2) * ((1 : Matrix H H ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix H H ℂ)) * orderedCablePassage p (n + 2) :=
    orderedCablePassage_carrierNaturality p q f natural (n + 2)
  have uP := orderedCablePassage_unitary p up.1 up.2 (n + 2)
  have uQ := orderedCablePassage_unitary q uq.1 uq.2 (n + 2)
  have inv : (orderedCablePassage q (n + 2))ᴴ * (f ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ f) * (orderedCablePassage p (n + 2))ᴴ :=
    matrixCarrierNaturality_inverse _ _ f cable uP.2 uQ.1
  have commO : ((1 : Matrix Y₂ Y₂ ℂ) ⊗ₖ O) * (f ⊗ₖ (1 : Matrix H H ℂ)) =
      (f ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ O) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have adjO : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ O)ᴴ = (1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ O := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, F.regularProjection_adjoint]
  have adjO' : ((1 : Matrix Y₂ Y₂ ℂ) ⊗ₖ O)ᴴ = (1 : Matrix Y₂ Y₂ ℂ) ⊗ₖ O := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, F.regularProjection_adjoint]
  unfold numPass projectedMatrixPassage
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, adjO, adjO', ← Matrix.mul_assoc, ← inv,
    Matrix.mul_assoc, Matrix.mul_assoc, commO]

theorem regularProjection_rprodRev : ∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (a : Lw F s k),
    O * rprodRev F s n k J a = rprodRev F s n k J a ∧ rprodRev F s n k J a * O = rprodRev F s n k J a
  | 0, J, a => ⟨regularProjection_rightMulM F s n _, rightMulM_regularProjection F s n _⟩
  | k + 1, J, a => by
    obtain ⟨h₁, h₂⟩ := regularProjection_rprodRev k (fun i => J (Fin.castSucc i))
      (fun i => a (Fin.castSucc i))
    refine ⟨?_, ?_⟩
    · rw [rprodRev, ← Matrix.mul_assoc, h₁]
    · rw [rprodRev, Matrix.mul_assoc, rightImage, rightMulM_regularProjection]

theorem blk_numberedMap {X : Type} [Fintype X] [DecidableEq X] (k : ℕ)
    (J : Fin (k + 1) → Fin (n + 2)) (t : Matrix Y (Lw F s k × X) ℂ) (y : Y) (x : X) :
    (Matrix.of fun p q => numberedMap F s n k J t (p, y) (q, x)) =
      ∑ a, t y (a, x) • rprodRev F s n k J a := by
  ext p q
  simp only [numberedMap, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    betaWord_adjoint_apply]

/-- **Lemma 13.20(b)**: for a map `t : L^k ⊗ X → Y` that commutes with the passages of `L`, the map
`t_{j_1 ⋯ j_k}` commutes with both actions of `N`. -/
theorem numberedMap_actions (full : Fintype.card (F.X s) = n + 2) {X : Type} [Fintype X]
    [DecidableEq X] (P : F.Carrier X) (Q : F.Carrier Y)
    (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)) (t : Matrix Y (Lw F s k × X) ℂ)
    (ht : PassesMap F s (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) (Q.pass s) t) :
    CommutesBoth F s n (P.pass s) (Q.pass s) (numberedMap F s n k J t) := by
  have nat := passMap_rightAct F s n _ (Q.pass s)
    (successiveCarrierPassage_unitary _ _ (F.framePass_unitary s (k + 1)).1
      (F.framePass_unitary s (k + 1)).2 (P.unitary s).1 (P.unitary s).2) (Q.unitary s) t
    ((matrixCarrierNaturality_iff_block _ _ _).2 ht)
  refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · refine blk_ext fun y x => ?_
    refine (blk_kron_mul _ _ y x).trans ?_
    rw [blk_numberedMap, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.mul_smul, (regularProjection_rprodRev F s n k J a).1]
  · refine blk_ext fun y x => ?_
    refine (blk_mul_kron _ _ y x).trans ?_
    rw [blk_numberedMap, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.smul_mul, (regularProjection_rprodRev F s n k J a).2]
  · refine blk_ext fun y x => ?_
    refine (blk_mul_kron _ _ y x).trans (Eq.trans ?_ (blk_kron_mul _ _ y x).symm)
    rw [blk_numberedMap, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.smul_mul, Matrix.mul_smul, rprodRev_leftMulM]
  · have natB : ∀ (y : Y) (q : Lw F s k × X), ∑ c : Lw F s k × X, t y c •
        rightMulM m (passVec F s n (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) c q w) =
        ∑ c, t c q • rightMulM m (passVec F s n (Q.pass s) y c w) := by
      intro y q
      have e := congrArg (fun M => Matrix.of fun p r => M (p, y) (r, q)) (nat w)
      simp only [numBlk_mul] at e
      have b1 : ∀ c, (Matrix.of fun p r => ((1 : Matrix H H ℂ) ⊗ₖ t) (p, y) (r, c)) =
          t y c • (1 : Matrix H H ℂ) := fun c => block_one_kron F s n t y c
      have b2 : ∀ c, (Matrix.of fun p r => ((1 : Matrix H H ℂ) ⊗ₖ t) (p, c) (r, q)) =
          t c q • (1 : Matrix H H ℂ) := fun c => block_one_kron F s n t c q
      have b3 : ∀ c, (Matrix.of fun p r => rightAct F s n
          (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) w (p, c) (r, q)) =
          rightMulM m (passVec F s n (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) c q w) :=
        fun c => block_rightAct F s n _ w c q
      have b4 : ∀ c, (Matrix.of fun p r => rightAct F s n (Q.pass s) w (p, y) (r, c)) =
          rightMulM m (passVec F s n (Q.pass s) y c w) := fun c => block_rightAct F s n _ w y c
      simp only [b1, b2, b3, b4, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at e
      exact e
    refine blk_ext fun y x => ?_
    refine (numBlk_mul _ _ y x).trans (Eq.trans ?_ (numBlk_mul _ _ y x).symm)
    have b5 : ∀ c, (Matrix.of fun p r => rightAct F s n (P.pass s) w (p, c) (r, x)) =
        rightMulM m (passVec F s n (P.pass s) c x w) := fun c => block_rightAct F s n _ w c x
    have b6 : ∀ c, (Matrix.of fun p r => rightAct F s n (Q.pass s) w (p, y) (r, c)) =
        rightMulM m (passVec F s n (Q.pass s) y c w) := fun c => block_rightAct F s n _ w y c
    simp only [b5, b6, blk_numberedMap, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul]
    calc ∑ x', ∑ a, t y (a, x') • (rprodRev F s n k J a * rightMulM m (passVec F s n (P.pass s) x' x w))
        = ∑ x', ∑ a, t y (a, x') • ∑ a', rightMulM m (passVec F s n
            (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) (a, x') (a', x) w) *
              rprodRev F s n k J a' := by
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← rprodRev_slide F s n full k J a (passVec_inN F s n P x' x w)]
          simp only [passVec_successive F s n _ _ (regPass_carrier F s n P) _ _ _ _ hw]
      _ = ∑ a', (∑ c : Lw F s k × X, t y c • rightMulM m (passVec F s n
            (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) c (a', x) w)) *
              rprodRev F s n k J a' := by
          simp only [Fintype.sum_prod_type, Matrix.sum_mul, Finset.smul_sum, Matrix.smul_mul]
          exact sum3_swap13_gen _
      _ = ∑ a', (∑ c, t c (a', x) • rightMulM m (passVec F s n (Q.pass s) y c w)) *
              rprodRev F s n k J a' := by simp only [natB]
      _ = _ := by
          simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
          exact Finset.sum_comm

/-- **Lemma 13.20(b), linearity**: `t ↦ t_{j_1 ⋯ j_k}` is linear, so an equation `t = t'` between
two such maps gives `t_{j_1 ⋯ j_k} = t'_{j_1 ⋯ j_k}` for all numbers. -/
theorem numberedMap_linear {X : Type} [Fintype X] [DecidableEq X] (k : ℕ)
    (J : Fin (k + 1) → Fin (n + 2)) (c : ℂ) (t t' : Matrix Y (Lw F s k × X) ℂ) :
    numberedMap F s n k J (c • t + t') = c • numberedMap F s n k J t + numberedMap F s n k J t' := by
  ext p q
  simp only [numberedMap, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- **Lemma 13.20(c)** (Lemma 13.19(b)): a label leg led across a wire by the passage before its
numbered wire is taken gives the same map as when the numbered wire is taken first and then led
across: `P_{NY} (γ_i ⊗ 1) = (1 ⊗ γ_i) P_{LY}`. -/
theorem numPass_slotMat (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (i : Fin (n + 2)) :
    numPass F s n (P.pass s) * (slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ slotMat F s n i) * P.pass s := by
  have hne : Nonempty (F.X s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  have h : orderedCablePassage (P.pass s) (n + 2) * (slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ slotMat F s n i) * P.pass s :=
    CodeFamily.opening_slotPassage F s n full p P i
  unfold numPass projectedMatrixPassage
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    regularProjection_slotMat]

/-! ### The step "Numbered parts" and Lemma 13.21 -/

/-- **A decomposition of `Y` by the label wire**: a map `θ : L ⊗ Y → Y` that commutes with the
passages of `L` and for which the operators `Q_a = θ(e_a ⊗ ·)` are projections with sum `1`. -/
structure Decomposition (P : F.Carrier Y) where
  θ : Matrix Y (F.X s × Y) ℂ
  passes : PassesMap F s (successiveCarrierPassage (F.cross s s) (P.pass s)) (P.pass s) θ
  herm : ∀ a, (Matrix.of fun y y' => θ y (a, y')).IsHermitian
  idem : ∀ a, (Matrix.of fun y y' => θ y (a, y')) * (Matrix.of fun y y' => θ y (a, y')) =
    Matrix.of fun y y' => θ y (a, y')
  sum : ∑ a, (Matrix.of fun y y' => θ y (a, y')) = 1

/-- The projection `Q_a = θ(e_a ⊗ ·)` of a decomposition. -/
def Decomposition.Q {P : F.Carrier Y} (D : Decomposition F s P) (a : F.X s) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => D.θ y (a, y')

/-- **The decomposition at the wire numbered `i`**:
`Θ_i (η ⊗ y) = ∑_a η γ_i(e_a) ⊗ Q_a y`. -/
def Theta {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) :
    Matrix (H × Y) (H × Y) ℂ :=
  ∑ a, rightImage F s n a i ⊗ₖ D.Q F s a

/-- The right multiplications by the images of one label at two numbers. -/
theorem rightImage_mul_same (full : Fintype.card (F.X s) = n + 2) (a : F.X s) (i j : Fin (n + 2)) :
    rightImage F s n a i * rightImage F s n a j = if i = j then rightImage F s n a i else 0 := by
  rw [rightImage_mul]
  have e : (fun t => ∑ x, ∑ y, m t (x, y) * F.slotImage s n j a x () * F.slotImage s n i a y ()) =
      if j = i then (fun t => F.slotImage s n j a t ()) else 0 := by
    funext t
    rw [slotImage_point_product F s n full]
    split_ifs <;> rfl
  rw [e]
  by_cases h : i = j
  · subst h; simp only [ite_true]; rfl
  · simp only [h, Ne.symm h, ite_false]; exact rightMulM_zero F s n m

/-- Two maps of `N ⊗ Y` with the same blocks are equal. -/
theorem block_ext {T U : Matrix (H × Y') (H × Y) ℂ} (h : ∀ a b, numBlock F s n T a b = numBlock F s n U a b) :
    T = U := by
  ext ⟨k', a⟩ ⟨k, b⟩
  exact congrFun (congrFun (h a b) k') k

theorem block_Theta {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) (a b : Y) :
    numBlock F s n (Theta F s n D i) a b = ∑ c, D.θ a (c, b) • rightImage F s n c i := by
  ext k' k
  simp [numBlock, Theta, Decomposition.Q, Matrix.sum_apply, mul_comm]

/-- **`Θ_i` commutes with the right action.** It is the map `θ` with the wire numbered `i` at its
label leg (Lemma 13.20): the relation of Lemma 13.19 for `β_i^*` and that of Lemma 13.19(d) for
`1 ⊗ θ`, read in the blocks of `Y`. -/
theorem theta_rightAct (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y)
    (D : Decomposition F s P) (i : Fin (n + 2)) (w : H → ℂ) (hw : InN F s n w) :
    Theta F s n D i * rightAct F s n (P.pass s) w = rightAct F s n (P.pass s) w * Theta F s n D i := by
  -- Lemma 13.19(d) for `θ : L ⊗ Y → Y`
  have nat := (SymPlGH.Paper.AdjoiningNumbering.numbering_carrierMap F s n
    ((F.lineCarrier s).tensor P) P D.θ
    ((matrixCarrierNaturality_iff_block _ _ _).2 D.passes) w).2
  have natB : ∀ y' (q : F.X s × Y), ∑ c : F.X s × Y, D.θ y' c •
      rightMulM m (passVec F s n (((F.lineCarrier s).tensor P).pass s) c q w) =
      ∑ c, D.θ c q • rightMulM m (passVec F s n (P.pass s) y' c w) := by
    intro y' q
    have e := congrArg (fun M => numBlock F s n M y' q) nat
    simp only [block_mul] at e
    change ∑ c, numBlock F s n ((1 : Matrix H H ℂ) ⊗ₖ D.θ) y' c *
        numBlock F s n (rightAct F s n (((F.lineCarrier s).tensor P).pass s) w) c q =
      ∑ c, numBlock F s n (rightAct F s n (P.pass s) w) y' c *
        numBlock F s n ((1 : Matrix H H ℂ) ⊗ₖ D.θ) c q at e
    simp only [block_one_kron, block_rightAct, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at e
    exact e
  refine block_ext F s n fun y' y => ?_
  rw [block_mul, block_mul]
  simp only [block_Theta, block_rightAct, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  calc ∑ c, ∑ a, D.θ y' (a, c) • (rightImage F s n a i *
        rightMulM m (passVec F s n (P.pass s) c y w))
      = ∑ c, ∑ a, D.θ y' (a, c) • ∑ a', rightMulM m (passVec F s n (F.cross s s) a a'
          (passVec F s n (P.pass s) c y w)) * rightImage F s n a' i := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        rw [rightImage_slide F s n full i (passVec_inN F s n P c y w)]
    _ = ∑ a', (∑ q : F.X s × Y, D.θ y' q • rightMulM m
          (passVec F s n (((F.lineCarrier s).tensor P).pass s) q (a', y) w)) * rightImage F s n a' i := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum, Matrix.smul_mul,
          passVec_tensor F s n (F.lineCarrier s) P _ _ _ _ hw, CodeFamily.lineCarrier_pass]
        rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a', (∑ c, D.θ c (a', y) • rightMulM m (passVec F s n (P.pass s) y' c w)) *
          rightImage F s n a' i := by simp only [natB]
    _ = _ := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
        exact Finset.sum_comm

/-- **Numbered parts**: `Θ_i` is the map `θ` with the wire numbered `i` at its label leg, it commutes
with both actions, and the `Θ_i` are projections, pairwise orthogonal, with sum `p ⊗ 1`; the
numbered parts of `Y` are their ranges. -/
theorem theta_numberedParts (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y)
    (D : Decomposition F s P) :
    (∀ i, CommutesBoth F s n (P.pass s) (P.pass s) (Theta F s n D i)) ∧
      (∀ i, (Theta F s n D i)ᴴ = Theta F s n D i) ∧
      (∀ i j, Theta F s n D i * Theta F s n D j = if i = j then Theta F s n D i else 0) ∧
      ∑ i, Theta F s n D i = O ⊗ₖ (1 : Matrix Y Y ℂ) := by
  have hQ : ∀ a, D.Q F s a = Matrix.of fun y y' => D.θ y (a, y') := fun a => rfl
  have qherm : ∀ a, (D.Q F s a)ᴴ = D.Q F s a := fun a => (D.herm a).eq
  have qprod := product_eq_of_projection_sum (D.Q F s) D.herm
    (fun a => (D.idem a : _)) D.sum
  have ρdef : ∀ a i, rightImage F s n a i = rightMulM m (fun k => F.slotImage s n i a k ()) :=
    fun _ _ => rfl
  refine ⟨fun i => ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩, fun i => ?_, fun i j => ?_, ?_⟩
  · -- support on the left
    rw [Theta, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ρdef, regularProjection_rightMulM]
  · -- support on the right
    rw [Theta, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ρdef, rightMulM_regularProjection]
  · -- the left action
    refine block_ext F s n fun a b => ?_
    refine ((block_leftAct_mul F s n (Theta F s n D i) w a b).1).trans
      (Eq.trans ?_ ((block_leftAct_mul F s n (Theta F s n D i) w a b).2).symm)
    rw [block_Theta, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ρdef, rightMulM_leftMulM]
  · -- the right action, through the blocks
    exact theta_rightAct F s n full P D i w hw
  · rw [Theta, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_kronecker, rightImage_hermitian, qherm]
  · have e : ∀ a, (∑ b, (rightImage F s n a i * rightImage F s n b j) ⊗ₖ
        (D.Q F s a * D.Q F s b)) = (if i = j then rightImage F s n a i else 0) ⊗ₖ D.Q F s a := by
      intro a
      simp only [qprod]
      rw [Finset.sum_eq_single a]
      · simp [rightImage_mul_same F s n full]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [Theta, Theta, Matrix.sum_mul]
    simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, e]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  · simp only [Theta]
    rw [Finset.sum_comm]
    simp only [← numSum_kron]
    have e : ∀ a, ∑ i, rightImage F s n a i = O := by
      intro a
      have sum := F.sum_slotImage_point s n full a
      rw [← rightMulM_unit_eq F s n]
      simp only [ρdef]
      rw [← rightMulM_sum]
      congr 1
      funext t
      rw [← sum]
      simp only [Finset.sum_apply, Matrix.sum_apply]
    simp only [e, ← numKron_sum]
    rw [show (∑ a, D.Q F s a) = 1 from D.sum]

/-- **A carried decomposition**: the decomposition is carried by projections `Q'_a` on `Y` with sum
`1` if for each number `i` there are elements `h'_{ia}` of `N`, equal to their squares and with sum
`1_N`, such that `P_{NY} Θ_i P_{NY}^{-1} = ∑_a Q'_a ⊗ lm_{h'_{ia}}` on `Y ⊗ N`. -/
def IsCarried (P : F.Carrier Y) (D : Decomposition F s P) (Q' : F.X s → Matrix Y Y ℂ) : Prop :=
  (∀ a, (Q' a)ᴴ = Q' a ∧ Q' a * Q' a = Q' a) ∧ ∑ a, Q' a = 1 ∧
    ∀ i, ∃ h : F.X s → H → ℂ, (∀ a, InN F s n (h a) ∧ prod F s n (h a) (h a) = h a) ∧
      ∑ a, h a = F.regularUnit s n ∧
      numPass F s n (P.pass s) * Theta F s n D i * (numPass F s n (P.pass s))ᴴ =
        ∑ a, Q' a ⊗ₖ (leftMulM m (h a) * O)

/-! ### Lemma 13.23: the closed value and the trace -/

/-- The cup `∑_b e_b ⊗ e_b` of a wire `Y` with an orthonormal basis, as a column. -/
def cupY : Matrix (Y × Y) Unit ℂ := Matrix.of fun q _ => if q.1 = q.2 then 1 else 0

/-- **The passage of `N` through `Y ⊗ Y` carries the cup of `Y` and its adjoint across.** The list
wire passes `Y ⊗ Y` one factor after the other, so the inverse passage of `N` through `Y ⊗ Y` has the
entries `∑_h P⁻¹(t, y₁)(y₁', h) P⁻¹(h, y₂)(y₂', b)`; the two conditions say that it carries
`cp 1 ⊗ η` to `η ⊗ cp 1` and that `(1 ⊗ (cp 1)^*) P⁻¹ = (cp 1)^* ⊗ 1`, for `η ∈ N`. -/
def CupPasses (P : F.Carrier Y) : Prop :=
  (∀ t b y₁ y₂, ∑ y, ∑ h, (numPass F s n (P.pass s))ᴴ (t, y₁) (y, h) *
      (numPass F s n (P.pass s))ᴴ (h, y₂) (y, b) = if y₁ = y₂ then O t b else 0) ∧
  (∀ t b y₁ y₂, ∑ y, ∑ h, (numPass F s n (P.pass s))ᴴ (t, y) (y₁, h) *
      (numPass F s n (P.pass s))ᴴ (h, y) (y₂, b) = if y₁ = y₂ then O t b else 0)

/-- **The closed value** `cl(T) = cup_Y^* (T ⊗ 1) cup_Y` of a map `T` of `N ⊗ Y`: in the basis of `Y`,
`cl(T) = ∑_b (1 ⊗ e_b^*) T (1 ⊗ e_b)`. -/
def closedValue (T : Matrix (H × Y) (H × Y) ℂ) : Matrix H H ℂ :=
  Matrix.of fun a b => ∑ y, T (a, y) (b, y)

/-- The closed value is the composite `cup_Y^* (T ⊗ 1) cup_Y`. -/
theorem closedValue_eq_cups (T : Matrix (H × Y) (H × Y) ℂ) (a b : H) :
    closedValue F s n T a b =
      ∑ y₁, ∑ y₂, ∑ y₃, star (cupY (y₁, y₃) ()) * T (a, y₁) (b, y₂) * cupY (y₂, y₃) () := by
  simp only [closedValue, cupY, Matrix.of_apply, apply_ite star, star_one, star_zero, mul_ite,
    ite_mul, one_mul, zero_mul, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_eq_single y₁]
  · simp
  · intro y₂ _ h
    refine Finset.sum_eq_zero fun y₃ _ => ?_
    by_cases e : y₂ = y₃
    · subst e; simp [Ne.symm h]
    · simp [e]
  · simp

theorem closedValue_eq_sum_block (T : Matrix (H × Y) (H × Y) ℂ) :
    closedValue F s n T = ∑ a, numBlock F s n T a a := by
  ext k' k
  simp [closedValue, numBlock, Matrix.sum_apply]

theorem closedValue_mul_kron (T : Matrix (H × Y) (H × Y) ℂ) (A : Matrix H H ℂ) :
    closedValue F s n (T * (A ⊗ₖ (1 : Matrix Y Y ℂ))) = closedValue F s n T * A ∧
      closedValue F s n ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * T) = A * closedValue F s n T := by
  constructor
  · ext a b
    simp only [closedValue, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · ext a b
    simp only [closedValue, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem trace_closedValue (T : Matrix (H × Y) (H × Y) ℂ) :
    (closedValue F s n T).trace = T.trace := by
  simp [closedValue, Matrix.trace, Fintype.sum_prod_type]

/-- `ρ_w 1 = w` for `w ∈ N`. -/
theorem rightMulM_unit {w : H → ℂ} (hw : InN F s n w) :
    rightMulM m w *ᵥ F.regularUnit s n = w := by
  funext k
  have hk := congrFun hw k
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply] at hk ⊢
  rw [← hk]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← numUnit_left_apply F s n k b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The cup relations, read on vectors of `N`. -/
theorem cup_vec (P : F.Carrier Y) (hcup : CupPasses F s n P) {w : H → ℂ} (hw : InN F s n w)
    (y₁ y₂ : Y) :
    ∑ y, passVec F s n (P.pass s) y₁ y (passVec F s n (P.pass s) y₂ y w) =
        (if y₁ = y₂ then w else 0) ∧
      ∑ y, passVec F s n (P.pass s) y y₁ (passVec F s n (P.pass s) y y₂ w) =
        (if y₁ = y₂ then w else 0) := by
  have hw' := fun b => congrFun hw b
  simp only [Matrix.mulVec, dotProduct] at hw'
  constructor
  · funext t
    rw [Finset.sum_apply]
    simp only [passVec, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, (numPass F s n (P.pass s))ᴴ (t, y₁) (y, h) *
        ((numPass F s n (P.pass s))ᴴ (h, y₂) (y, b) * w b) =
        ∑ b, (∑ h, (numPass F s n (P.pass s))ᴴ (t, y₁) (y, h) *
          (numPass F s n (P.pass s))ᴴ (h, y₂) (y, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.1]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]
  · funext t
    rw [Finset.sum_apply]
    simp only [passVec, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, (numPass F s n (P.pass s))ᴴ (t, y) (y₁, h) *
        ((numPass F s n (P.pass s))ᴴ (h, y) (y₂, b) * w b) =
        ∑ b, (∑ h, (numPass F s n (P.pass s))ᴴ (t, y) (y₁, h) *
          (numPass F s n (P.pass s))ᴴ (h, y) (y₂, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.2]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]

theorem rightMulM_ite (p : Prop) [Decidable p] (w : H → ℂ) :
    rightMulM m (if p then w else 0) = if p then rightMulM m w else 0 := by
  split_ifs
  · rfl
  · exact rightMulM_zero F s n m

/-- **The closed value commutes with the right multiplications**: the cup of `Y` and its adjoint
are carried across by the passage of `N`. -/
theorem closedValue_rightMulM (P : F.Carrier Y) (hcup : CupPasses F s n P)
    (T : Matrix (H × Y) (H × Y) ℂ) (hT : CommutesBoth F s n (P.pass s) (P.pass s) T)
    {w : H → ℂ} (hw : InN F s n w) :
    closedValue F s n T * rightMulM m w = rightMulM m w * closedValue F s n T := by
  have star : ∀ v, InN F s n v → ∀ a b, ∑ c, numBlock F s n T a c *
      rightMulM m (passVec F s n (P.pass s) c b v) =
      ∑ c, rightMulM m (passVec F s n (P.pass s) a c v) * numBlock F s n T c b := by
    intro v hv a b
    have e := congrArg (fun M => numBlock F s n M a b) (hT.2 v hv).2
    simp only [block_mul, block_rightAct] at e
    exact e
  rw [closedValue_eq_sum_block]
  calc (∑ a, numBlock F s n T a a) * rightMulM m w
      = ∑ a, ∑ y₁, numBlock F s n T a y₁ * rightMulM m (∑ y, passVec F s n (P.pass s) y₁ y
          (passVec F s n (P.pass s) a y w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [(cup_vec F s n P hcup hw _ a).1, rightMulM_ite, mul_ite, Matrix.mul_zero]
        simp
    _ = ∑ a, ∑ y, ∑ y₁, numBlock F s n T a y₁ * rightMulM m (passVec F s n (P.pass s) y₁ y
          (passVec F s n (P.pass s) a y w)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [rightMulM_sum, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ c, rightMulM m (passVec F s n (P.pass s) a c
          (passVec F s n (P.pass s) a y w)) * numBlock F s n T c y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
        exact star _ (passVec_inN F s n P a y w) a y
    _ = ∑ c, ∑ y, rightMulM m (∑ a, passVec F s n (P.pass s) a c
          (passVec F s n (P.pass s) a y w)) * numBlock F s n T c y := by
        simp only [rightMulM_sum, Matrix.sum_mul]
        exact sum3_swap13_gen _
    _ = rightMulM m w * ∑ c, numBlock F s n T c c := by
        simp only [(cup_vec F s n P hcup hw _ _).2, rightMulM_ite, ite_mul, Matrix.zero_mul]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp

/-- **Closure and trace (Lemma 13.23)**. Let `Y` be a wire that `L` passes, with a basis whose cup
the passage of `N` through `Y ⊗ Y` carries across, and let `T` be a map of `N ⊗ Y` that commutes
with both actions. Then the closed value `cl(T)` is the multiplication by the central element
`z = cl(T) 1_N`, and `tr(T lm_k) = tr_N(lm_{k z})` for every central `k`. -/
theorem closure (P : F.Carrier Y) (hcup : CupPasses F s n P) (T : Matrix (H × Y) (H × Y) ℂ)
    (hT : CommutesBoth F s n (P.pass s) (P.pass s) T) :
    IsCentral F s n (closedValue F s n T *ᵥ F.regularUnit s n) ∧
      closedValue F s n T = leftMulM m (closedValue F s n T *ᵥ F.regularUnit s n) * O ∧
      ∀ k, IsCentral F s n k →
        (T * leftAct F s n k).trace =
          (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace := by
  set V := closedValue F s n T with hVdef
  set z := V *ᵥ F.regularUnit s n with hz
  have hVO : V * O = V := by
    rw [hVdef, ← (closedValue_mul_kron F s n T O).1, hT.1.2]
  have hOV : O * V = V := by
    rw [hVdef, ← (closedValue_mul_kron F s n T O).2, hT.1.1]
  have hVl : ∀ x, InN F s n x → V * leftMulM m x = leftMulM m x * V := by
    intro x hx
    rw [hVdef, ← (closedValue_mul_kron F s n T _).1, ← (closedValue_mul_kron F s n T _).2]
    exact congrArg (closedValue F s n) (hT.2 x hx).1
  have hVρ : V = rightMulM m z := eq_rightMulM_of_commute F s n hVO hVl
  have hzN : InN F s n z := by
    change O *ᵥ (V *ᵥ F.regularUnit s n) = V *ᵥ F.regularUnit s n
    rw [Matrix.mulVec_mulVec, hOV]
  have hcent : IsCentral F s n z := by
    refine ⟨hzN, fun w hw => ?_⟩
    have c := closedValue_rightMulM F s n P hcup T hT hw
    rw [← hVdef, hVρ] at c
    have e := congrArg (fun M => M *ᵥ F.regularUnit s n) c
    simp only [← Matrix.mulVec_mulVec, rightMulM_unit F s n hw, rightMulM_unit F s n hzN] at e
    rw [← leftMulM_mulVec_eq, ← leftMulM_mulVec_eq, leftMulM_mulVec_eq_prod,
      leftMulM_mulVec_eq_prod] at e
    exact e.symm
  have hVl' : V = leftMulM m z * O := hVρ.trans (rightMulM_eq_leftMulM_of_central F s n hcent)
  refine ⟨hcent, hVl', fun k hk => ?_⟩
  rw [← trace_closedValue F s n, leftAct, (closedValue_mul_kron F s n T _).1, ← hVdef, hVl',
    Matrix.mul_assoc, regularProjection_leftMulM, leftMulM_mul, hcent.2 k hk.1,
    leftMulM_regularProjection]

/-- The inverse of the cable of a crossing, read as the passage of the code `t` through the cable. -/
theorem cableAdj_succ (t : σ) (q : ℕ) :
    (orderedCablePassage (F.cross s t) (q + 1))ᴴ = reindexCarrierPassage (Fin.appendEquiv q 1).symm
      (successiveCarrierPassage (orderedCablePassage (F.cross s t) q)ᴴ
        (orderedCablePassage (F.cross s t) 1)ᴴ) := by
  rw [orderedCablePassage_append, reindexMatrixPassage_conjTranspose]
  congr 1
  simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]

theorem cableAdj_magic (t : σ) :
    ∀ q : ℕ, CheckerboardBlockProjections (orderedCablePassage (F.cross s t) (q + 1))ᴴ
  | 0 => by
    rw [orderedCablePassage_one, reindexMatrixPassage_conjTranspose, ← F.opposite s t]
    exact checkerboard_reindexCarrier _ (F.magic t s)
  | q + 1 => by
    rw [cableAdj_succ]
    refine checkerboard_reindexCarrier _ ((cableAdj_magic t q).successiveCarrier ?_)
    rw [orderedCablePassage_one, reindexMatrixPassage_conjTranspose, ← F.opposite s t]
    exact checkerboard_reindexCarrier _ (F.magic t s)

/-- **Lemma 13.23 for a label wire `Y`**: when `Y` is the code `t` of the family, passed by `L`
through the passage `cross s t` between label wires, the passage of `N` through `Y ⊗ Y` carries the
cup of `Y` across. -/
theorem cupPasses_lineCarrier (t : σ) : CupPasses F s n (F.lineCarrier t) := by
  set c := orderedCablePassage (F.cross s t) (n + 2) with hc
  have magic : CheckerboardBlockProjections cᴴ := cableAdj_magic F s t (n + 1)
  have hO : (O ⊗ₖ (1 : Matrix (F.X t) (F.X t) ℂ)) * cᴴ = cᴴ * ((1 : Matrix (F.X t) (F.X t) ℂ) ⊗ₖ O) := by
    have r := congrArg Matrix.conjTranspose (regPass_carrier F s n (F.lineCarrier t))
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      F.regularProjection_adjoint s n] at r
    exact r
  have comm : ∀ a b, O * passageBlock cᴴ a b = passageBlock cᴴ a b * O := by
    intro a b
    ext i j
    have e := congrFun (congrFun hO (i, a)) (b, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
    simp only [passageBlock, Matrix.mul_apply]
    convert e using 1
    · rw [Finset.sum_comm]; rw [Finset.sum_eq_single a]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c' _ hc'; refine Finset.sum_eq_zero fun x _ => ?_; simp [hc']
      · simp
  have cinv : ∀ (i : H) (a y : F.X t) (h : H), (numPass F s n ((F.lineCarrier t).pass s))ᴴ (i, a) (y, h) =
      (passageBlock cᴴ a y * O) i h := by
    intro i a y h
    rw [numPass_adjoint_apply, Matrix.mul_apply]
    rfl
  have idem := F.regularProjection_idem s n
  refine ⟨fun i b y₁ y₂ => ?_, fun i b y₁ y₂ => ?_⟩
  · simp only [cinv]
    have : ∀ y, ∑ h, (passageBlock cᴴ y₁ y * O) i h * (passageBlock cᴴ y₂ y * O) h b =
        (passageBlock cᴴ y₁ y * passageBlock cᴴ y₂ y * O) i b := by
      intro y
      rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc O, comm, Matrix.mul_assoc, idem,
        ← Matrix.mul_assoc]
    simp only [this, magic.columnProduct]
    rw [← Matrix.sum_apply]
    by_cases h : y₁ = y₂
    · subst h; simp only [ite_true]; rw [← Matrix.sum_mul, magic.rowSum, Matrix.one_mul]
    · simp [h]
  · simp only [cinv]
    have : ∀ y, ∑ h, (passageBlock cᴴ y y₁ * O) i h * (passageBlock cᴴ y y₂ * O) h b =
        (passageBlock cᴴ y y₁ * passageBlock cᴴ y y₂ * O) i b := by
      intro y
      rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc O, comm, Matrix.mul_assoc, idem,
        ← Matrix.mul_assoc]
    simp only [this, magic.rowProduct]
    rw [← Matrix.sum_apply]
    by_cases h : y₁ = y₂
    · subst h; simp only [ite_true]; rw [← Matrix.sum_mul, magic.columnSum, Matrix.one_mul]
    · simp [h]

/-! ### The proof of Lemma 13.21 -/

-- The product of matrices is the matrix product, ahead of the product of `CStarMatrix`, which is
-- also a default instance; products whose type is not yet known are then elaborated as matrix products.
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The left and the right action commute. -/
theorem leftAct_rightAct (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (x w : H → ℂ) :
    leftAct F s n x * rightAct F s n pass w = rightAct F s n pass w * leftAct F s n x := by
  have hc : ∀ k' k s', ∑ j, leftMulM m x k' j * m j (k, s') = ∑ j, m k' (j, s') * leftMulM m x j k := by
    intro k' k s'
    have e := congrFun (congrFun (rightMulM_leftMulM F s n x (fun t => if t = s' then 1 else 0)) k') k
    simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    exact e.symm
  ext ⟨k', y'⟩ ⟨k, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have l : ∀ j, ∑ y'', leftAct F s n x (k', y') (j, y'') * rightAct F s n pass w (j, y'') (k, y) =
      leftMulM m x k' j * rightAct F s n pass w (j, y') (k, y) := by
    intro j
    rw [Finset.sum_eq_single y']
    · simp [leftAct]
    · intro b _ hb; simp [leftAct, Ne.symm hb]
    · simp
  have r : ∀ j, ∑ y'', rightAct F s n pass w (k', y') (j, y'') * leftAct F s n x (j, y'') (k, y) =
      rightAct F s n pass w (k', y') (j, y) * leftMulM m x j k := by
    intro j
    rw [Finset.sum_eq_single y]
    · simp [leftAct]
    · intro b _ hb; simp [leftAct, hb]
    · simp
  rw [Finset.sum_congr rfl fun j _ => l j, Finset.sum_congr rfl fun j _ => r j]
  have key : ∀ B : H → ℂ, ∑ j, leftMulM m x k' j * ∑ s', m j (k, s') * B s' =
      ∑ j, (∑ s', m k' (j, s') * B s') * leftMulM m x j k := by
    intro B
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have h := hc k' k s'
    calc ∑ j, leftMulM m x k' j * (m j (k, s') * B s') = (∑ j, leftMulM m x k' j * m j (k, s')) * B s' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ j, m k' (j, s') * leftMulM m x j k) * B s' := by rw [h]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [rightAct, rightActM, Matrix.of_apply]
  exact key (fun s' => ∑ b, (numPass F s n pass)ᴴ (s', y') (y, b) * w b)

/-- The vector `x ⊗ z` of `N ⊗ Y`. -/
def vecNY (x : H → ℂ) (z : Y → ℂ) : H × Y → ℂ := fun p => x p.1 * z p.2

/-- The vector `z ⊗ w` of `Y ⊗ N`. -/
def vecYN (z : Y → ℂ) (w : H → ℂ) : Y × H → ℂ := fun q => z q.1 * w q.2

/-- **The inverse passage at the unit**: `P⁻¹(z ⊗ w) = (1 ⊗ z) · w`. -/
theorem numPass_adjoint_vec (P : F.Carrier Y) (z : Y → ℂ) (w : H → ℂ) :
    (numPass F s n (P.pass s))ᴴ *ᵥ vecYN F s n z w =
      rightAct F s n (P.pass s) w *ᵥ vecNY F s n (F.regularUnit s n) z := by
  funext ⟨t, a⟩
  have hpv := fun y => congrFun (passVec_inN F s n P a y w) t
  simp only [Matrix.mulVec, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, vecYN, vecNY] at hpv ⊢
  simp only [rightAct, rightActM, Matrix.of_apply]
  have step : ∀ y, ∑ k, (∑ x₂, m t (k, x₂) * passVec F s n (P.pass s) a y w x₂) *
      (F.regularUnit s n k * z y) = z y * passVec F s n (P.pass s) a y w t := by
    intro y
    rw [← hpv y]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← numUnit_left_apply F s n t j, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_comm (f := fun x y => _ * (F.regularUnit s n x * z y))]
  simp only [passVec] at step
  rw [Finset.sum_congr rfl fun y _ => step y]
  simp only [passVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem leftAct_vec {x : H → ℂ} (hx : InN F s n x) (z : Y → ℂ) :
    leftAct F s n x *ᵥ vecNY F s n (F.regularUnit s n) z = vecNY F s n x z := by
  funext ⟨k, y⟩
  have e := congrFun (leftMulM_unit F s n hx) k
  simp only [Matrix.mulVec, dotProduct] at e
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, leftAct, vecNY, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single y]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem slotImage_inN (i : Fin (n + 2)) (a : F.X s) : InN F s n (fun k => F.slotImage s n i a k ()) := by
  funext k
  have h := congrFun (congrFun (slotImage_supported F s n i a) k) ()
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

/-- `Θ_i (1 ⊗ z) = ∑_a γ_i(e_a) ⊗ Q_a z`. -/
theorem theta_vec {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) (z : Y → ℂ) :
    Theta F s n D i *ᵥ vecNY F s n (F.regularUnit s n) z =
      ∑ a, vecNY F s n (fun k => F.slotImage s n i a k ()) (D.Q F s a *ᵥ z) := by
  rw [Theta, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := rightMulM_unit F s n (slotImage_inN F s n i a)
  funext ⟨k, y⟩
  have ek := congrFun e k
  simp only [Matrix.mulVec, dotProduct] at ek
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecNY, kroneckerMap_apply]
  rw [← ek]
  simp only [rightImage, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_one_vecYN (Q : Matrix Y Y ℂ) (z : Y → ℂ) (w : H → ℂ) :
    (Q ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ vecYN F s n z w = vecYN F s n (Q *ᵥ z) w := by
  funext ⟨y, h⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecYN, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single h]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem vecNY_sum {ι : Type} [Fintype ι] (x : H → ℂ) (z : ι → Y → ℂ) :
    vecNY F s n x (∑ i, z i) = ∑ i, vecNY F s n x (z i) := by
  funext p; simp [vecNY, Finset.mul_sum, Finset.sum_apply]

/-- **The first step of Lemma 13.21**: `Θ_i P_{NY}⁻¹ = ∑_a (lm_{γ_i(e_a)} ⊗ 1) P_{NY}⁻¹ (Q_a ⊗ 1)`,
on vectors `z ⊗ w`. -/
theorem theta_numPass_vec (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (D : Decomposition F s P) (i : Fin (n + 2)) (z : Y → ℂ)
    {w : H → ℂ} (hw : InN F s n w) :
    (Theta F s n D i * (numPass F s n (P.pass s))ᴴ) *ᵥ vecYN F s n z w =
      (∑ a, ((leftAct F s n (fun k => F.slotImage s n i a k ()) *
        (numPass F s n (P.pass s))ᴴ : Matrix (H × Y) (Y × H) ℂ) *
        (D.Q F s a ⊗ₖ (1 : Matrix H H ℂ)) : Matrix (H × Y) (Y × H) ℂ)) *ᵥ vecYN F s n z w := by
  have comm := (((theta_numberedParts F s n full P D).1 i).2 w hw).2
  rw [← Matrix.mulVec_mulVec, numPass_adjoint_vec, Matrix.mulVec_mulVec, comm, ← Matrix.mulVec_mulVec,
    theta_vec, Matrix.sum_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc rightAct F s n (P.pass s) w *ᵥ vecNY F s n (fun k => F.slotImage s n i a k ()) (D.Q F s a *ᵥ z)
      = leftAct F s n (fun k => F.slotImage s n i a k ()) *ᵥ (rightAct F s n (P.pass s) w *ᵥ
          vecNY F s n (F.regularUnit s n) (D.Q F s a *ᵥ z)) := by
        rw [Matrix.mulVec_mulVec, leftAct_rightAct, ← Matrix.mulVec_mulVec,
          leftAct_vec F s n (slotImage_inN F s n i a)]
    _ = leftAct F s n (fun k => F.slotImage s n i a k ()) *ᵥ ((numPass F s n (P.pass s))ᴴ *ᵥ
          ((D.Q F s a ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ vecYN F s n z w)) := by
        rw [kron_one_vecYN, numPass_adjoint_vec]
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem numSum4_rev {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  rw [sum4_cycle, sum4_cycle, sum4_cycle]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum3_swap13']


section PassageBlocks

variable {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]

theorem passageBlock_mul_kron (M : Matrix (Z × U) (U × Z) ℂ) (A : Matrix U U ℂ) (v u : U) :
    passageBlock (M * (A ⊗ₖ (1 : Matrix Z Z ℂ))) v u = ∑ w, A w u • passageBlock M v w := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem passageBlock_kron_mul (M : Matrix (Z × U) (U × Z) ℂ) (B : Matrix Z Z ℂ) (C : Matrix U U ℂ)
    (v u : U) :
    passageBlock ((B ⊗ₖ C) * M) v u = ∑ w, C v w • (B * passageBlock M w u) := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem passageBlock_ext {M M' : Matrix (Z × U) (U × Z) ℂ}
    (h : ∀ v u, passageBlock M v u = passageBlock M' v u) : M = M' := by
  ext ⟨y, v⟩ ⟨u, z⟩
  exact congrFun (congrFun (h v u) y) z

end PassageBlocks

/-- **Lemma 13.19(a,b) together**: the passage of `N` through `Y` carries the left multiplication by
`γ_i(e_a)` to `∑_b P_{ba} ⊗ lm_{γ_i(e_b)}`, since `γ_i(e_a)` passes `Y` as `e_a` does. -/
theorem numPass_leftAct_slot (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (i : Fin (n + 2))
    (a : F.X s) :
    numPass F s n (P.pass s) * leftAct F s n (fun k => F.slotImage s n i a k ()) =
      ∑ b, (passageBlock (P.pass s) b a ⊗ₖ leftMulM m (fun k => F.slotImage s n i b k ())) *
        numPass F s n (P.pass s) := by
  have prod := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P).2.2.2.2
  rw [matrixPassNatural_iff_block] at prod
  have slot := (matrixPassNatural_iff_block _ _ _).1 (numPass_slotMat F s n full P i)
  set Pn := numPass F s n (P.pass s) with hPn
  have prodE : ∀ (v u₁ u₂ : H) (y' y : Y), ∑ w, m w (u₁, u₂) * Pn (y', v) (w, y) =
      ∑ w₁, ∑ w₂, m v (w₁, w₂) * ∑ y'', Pn (y', w₁) (u₁, y'') * Pn (y'', w₂) (u₂, y) := by
    intro v u₁ u₂ y' y
    have e := congrFun (congrFun (prod v (u₁, u₂)) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock_successiveCablePassage,
      Fintype.sum_prod_type, passageBlock, Matrix.mul_apply] at e
    exact e
  have slotE : ∀ (v : H) (x : F.X s) (y' y : Y), ∑ w, slotMat F s n i w x * Pn (y', v) (w, y) =
      ∑ x', slotMat F s n i v x' * P.pass s (y', x') (x, y) := by
    intro v x y' y
    have e := congrFun (congrFun (slot v x) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock] at e
    exact e
  ext ⟨y', v⟩ ⟨u, y⟩
  erw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Matrix.sum_apply]
  have l : ∀ w, ∑ y'', Pn (y', v) (w, y'') * leftAct F s n (fun k => F.slotImage s n i a k ()) (w, y'') (u, y) =
      Pn (y', v) (w, y) * ∑ j, m w (j, u) * slotMat F s n i j a := by
    intro w
    rw [Finset.sum_eq_single y]
    · simp [leftAct, leftMulM, slotMat]
    · intro b _ hb; simp [leftAct, hb]
    · simp
  rw [Finset.sum_congr rfl fun w _ => l w]
  have r : ∀ b, ((passageBlock (P.pass s) b a ⊗ₖ leftMulM m (fun k => F.slotImage s n i b k ())) * Pn)
      (y', v) (u, y) = ∑ y'', ∑ w, P.pass s (y', b) (a, y'') *
        (∑ w₁, m v (w₁, w) * slotMat F s n i w₁ b) * Pn (y'', w) (u, y) := by
    intro b
    erw [Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    simp [passageBlock, leftMulM, slotMat, kroneckerMap_apply]
  rw [Finset.sum_congr rfl fun b _ => r b]
  calc ∑ w, Pn (y', v) (w, y) * ∑ j, m w (j, u) * slotMat F s n i j a
      = ∑ j, slotMat F s n i j a * ∑ w, m w (j, u) * Pn (y', v) (w, y) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, slotMat F s n i j a * ∑ w₁, ∑ w₂, m v (w₁, w₂) *
          ∑ y'', Pn (y', w₁) (j, y'') * Pn (y'', w₂) (u, y) := by simp only [prodE]
    _ = ∑ j, ∑ w₁, ∑ w₂, ∑ y'', slotMat F s n i j a * Pn (y', w₁) (j, y'') *
          (m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w₁, ∑ w₂, ∑ y'', (∑ j, slotMat F s n i j a * Pn (y', w₁) (j, y'')) *
          (m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by
        rw [sum4_cycle]
        simp only [Finset.sum_mul]
    _ = ∑ w₁, ∑ w₂, ∑ y'', (∑ x', slotMat F s n i w₁ x' * P.pass s (y', x') (a, y'')) *
          (m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by simp only [slotE]
    _ = ∑ w₁, ∑ w₂, ∑ y'', ∑ x', P.pass s (y', x') (a, y'') *
          (m v (w₁, w₂) * slotMat F s n i w₁ x') * Pn (y'', w₂) (u, y) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [numSum4_rev]
        simp only [Finset.sum_mul, Finset.mul_sum]

theorem numPass_adjoint_proj (P : F.Carrier Y) :
    (numPass F s n (P.pass s))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ O) = (numPass F s n (P.pass s))ᴴ := by
  unfold numPass projectedMatrixPassage
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    F.regularProjection_adjoint s n, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    F.regularProjection_idem s n]

theorem numPass_mul_adjoint (P : F.Carrier Y) :
    numPass F s n (P.pass s) * (numPass F s n (P.pass s))ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O :=
  (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P).2.2.1

/-- Two maps of `Y ⊗ N` supported on `N` agree if they agree on the vectors `z ⊗ w`, `w ∈ N`. -/
theorem eq_of_vecYN {Z : Type} {M M' : Matrix Z (Y × H) ℂ}
    (hM : M * ((1 : Matrix Y Y ℂ) ⊗ₖ O) = M) (hM' : M' * ((1 : Matrix Y Y ℂ) ⊗ₖ O) = M')
    (h : ∀ (z : Y → ℂ) (w : H → ℂ), InN F s n w → M *ᵥ vecYN F s n z w = M' *ᵥ vecYN F s n z w) :
    M = M' := by
  rw [← hM, ← hM']
  ext p ⟨y, k⟩
  have e := congrFun (h (fun y' => if y' = y then 1 else 0) (fun j => O j k) (inN_column F s n k)) p
  simp only [Matrix.mulVec, dotProduct, vecYN, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  convert e using 2 <;> simp [mul_comm]

/-- **A criterion for a carried decomposition (Lemma 13.21)**: let `θ' : Y ⊗ L → Y` commute with the
passages of `L`, with `Q'_a = θ'(· ⊗ e_a)` projections of sum `1`, and `θ = θ' P_{LY}`. Then the
decomposition is carried by the projections `Q'_a`, with `h'_{ia} = γ_i(e_a)`. -/
theorem criterion (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (D : Decomposition F s P)
    (θ' : Matrix Y (Y × F.X s) ℂ)
    (passes' : ∀ a b, passageBlock (P.pass s) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b)
    (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian)
    (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) =
      Matrix.of fun y y' => θ' y (y', a))
    (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1)
    (hθ : D.θ = θ' * P.pass s) :
    IsCarried F s n P D (fun a => Matrix.of fun y y' => θ' y (y', a)) ∧
      ∀ i, numPass F s n (P.pass s) * Theta F s n D i * (numPass F s n (P.pass s))ᴴ =
        ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ
          (leftMulM m (fun k => F.slotImage s n i a k ()) * O) := by
  set Q' : F.X s → Matrix Y Y ℂ := fun a => Matrix.of fun y y' => θ' y (y', a) with hQ'
  set Pn := numPass F s n (P.pass s) with hPn
  -- the projections of the decomposition through those of `θ'`
  have hQ : ∀ a, D.Q F s a = ∑ x, Q' x * passageBlock (P.pass s) x a := by
    intro a
    ext y y'
    simp only [Decomposition.Q, hθ, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, passageBlock, hQ']
    rw [Finset.sum_comm]
  -- `∑_a P_{ba} Q_a = Q'_b`
  have magic := P.magic s
  have pQ : ∀ b a x, passageBlock (P.pass s) b a * Q' x =
      ∑ h, ∑ c, passageBlock (F.cross s s) b h c x • (Q' c * passageBlock (P.pass s) h a) := by
    intro b a x
    ext y' y
    have e := congrFun (congrFun (passes' b a) y') (y, x)
    rw [passageBlock_successiveCarrierPassage] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply] at e
    simp only [hQ', Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [e]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum3_swap13']
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have fix : ∀ b x c, passageBlock (F.cross s s) b x c x = if c = b ∧ b = x then 1 else 0 := by
    intro b x c
    have e := congrFun (congrFun (F.fixesCopy s) (c, b)) x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x] at e
    · rw [Finset.sum_eq_single x] at e
      · simp only [copyMatrix, and_self, ite_true, mul_one] at e
        show F.cross s s (c, b) (x, x) = _
        rw [e]
        by_cases h1 : c = x <;> by_cases h2 : b = x <;> simp [h1, h2]
      · intro c' _ hc'; simp [copyMatrix, hc']
      · simp
    · intro c' _ hc'; refine Finset.sum_eq_zero fun d _ => ?_; simp [copyMatrix, hc']
    · simp
  have hS : ∀ b, ∑ a, passageBlock (P.pass s) b a * D.Q F s a = Q' b := by
    intro b
    simp only [hQ, Matrix.mul_sum, ← Matrix.mul_assoc, pQ, Matrix.sum_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, magic.columnProduct, mul_ite, Matrix.mul_zero, smul_ite, smul_zero]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, fix, ite_smul, one_smul, zero_smul]
    simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Matrix.mul_sum, magic.rowSum, Matrix.mul_one]

  have main : ∀ i, Pn * Theta F s n D i * Pnᴴ = ∑ a, Q' a ⊗ₖ (leftMulM m (fun k => F.slotImage s n i a k ()) * O) := by
    intro i
    have c1 : Theta F s n D i * Pnᴴ = ∑ a, ((leftAct F s n (fun k => F.slotImage s n i a k ()) * Pnᴴ :
        Matrix (H × Y) (Y × H) ℂ) * (D.Q F s a ⊗ₖ (1 : Matrix H H ℂ)) : Matrix (H × Y) (Y × H) ℂ) := by
      refine eq_of_vecYN F s n ?_ ?_ fun z w hw => theta_numPass_vec F s n full P D i z hw
      · rw [Matrix.mul_assoc, numPass_adjoint_proj F s n P]
      · rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have kc : (D.Q F s a ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ O) =
            ((1 : Matrix Y Y ℂ) ⊗ₖ O) * (D.Q F s a ⊗ₖ (1 : Matrix H H ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
        have hproj : Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ O) = Pnᴴ := numPass_adjoint_proj F s n P
        simp only [Matrix.mul_assoc, kc]
        simp only [← Matrix.mul_assoc Pnᴴ, hproj]
    have hpp : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O := numPass_mul_adjoint F s n P
    rw [Matrix.mul_assoc, c1, Matrix.mul_sum]
    calc ∑ a, Pn * (leftAct (Y := Y) F s n (fun k => F.slotImage s n i a k ()) * Pnᴴ *
          (D.Q F s a ⊗ₖ (1 : Matrix H H ℂ)))
        = ∑ a, ∑ b, (passageBlock (P.pass s) b a * D.Q F s a) ⊗ₖ
            (leftMulM m (fun k => F.slotImage s n i b k ()) * O) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, numPass_leftAct_slot F s n full P i a,
            Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_assoc _ Pn, hpp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_one, Matrix.one_mul]
      _ = ∑ b, (∑ a, passageBlock (P.pass s) b a * D.Q F s a) ⊗ₖ
            (leftMulM m (fun k => F.slotImage s n i b k ()) * O) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (numSum_kron _ _).symm
      _ = _ := by simp only [hS]
  refine ⟨⟨fun a => ⟨(herm' a).eq, idem' a⟩, sum', fun i => ⟨fun a k => F.slotImage s n i a k (),
    fun a => ⟨slotImage_inN F s n i a, ?_⟩, ?_, main i⟩⟩, main⟩
  · funext t
    have e := slotImage_slot_product F s n a a i t
    simp only [ite_true] at e
    simpa only [prod] using e
  · funext k
    have e := congrFun (congrFun (F.sum_slotImage s n i) k) ()
    simp only [Matrix.sum_apply] at e
    simpa only [Finset.sum_apply, CodeFamily.regularUnit] using e


end SymPlGH.Paper.StepsNumbering
