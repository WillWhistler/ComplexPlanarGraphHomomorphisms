module

public import SymPlGH.Evaluation.Odd.Record.Loop
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLabelMoves

@[expose] public section

attribute [local simp] Function.swap

/-!
# The terms of the record moved by a slot permutation (Lemma 13.27)

Lemma 13.27 (the slot permutations act on the regular summand by algebra automorphisms
`α_g`; the passages intertwine them; a reader moves by the slot permutation, `W_g (1 ⊗ Θ_i) = (Θ_{g(i)} ⊗ 1) W_g`),
Lemma 13.25.

A map `E F(Y) → F(V)` of the reference tree is moved by a slot permutation `g` by `α_g` on the reference of its
output and `α_g⁻¹ ⊗ α_g⁻¹` on the reference pair of its input (`RecordDatum.moveRef`); a map `F(Y) → F(V)` by `α_g`
and `α_g⁻¹` (`RecordDatum.moveRef₁`). The completions of maps of the letters are kept (`moveRef_completion`, the
passages being natural); the composition and tensor rules and the left extension commute with the moves
(`moveRef_compNode`, `moveRef_tensorNode`, `moveRef_leftExtend`); a resolution is carried to the resolution
conjugated by `α_g ⊗ α_g` (`moveRef_resolve`), which is the resolution of the conjugate permutation
(`resolution_conj`), and a reader of slot `i` to the reader of slot `g(i)` (`wordReader_slotMove`). Hence the term of
an expression with its labels conjugated by `g` and its reader slots moved by `g` is the term moved by `g`
(`termOf_movedLabels`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

section Move

variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- **A map `E F(Y) → F(V)` moved by a slot permutation** (Lemma 13.27): `α_g` on the reference of the output,
`α_g⁻¹ ⊗ α_g⁻¹` on the reference pair of the input. -/
def moveRef (g : R.Perms) (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K :=
  (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * M *
    ((R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) ⊗ₖ (1 : Matrix Y Y L.K))

/-- **A map `F(Y) → F(V)` moved by a slot permutation**: `α_g` on the reference of the output, `α_g⁻¹` on the
reference of the input. -/
def moveRef₁ (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Matrix (R.Reg × V) (R.Reg × Y) L.K :=
  (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * X * (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K))

variable {R}

/-- **A resolution is carried to the resolution conjugated by `α_g ⊗ α_g`.** -/
theorem moveRef_resolve (laws : R.Laws) (g : R.Perms) (Pi : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    R.moveRef g (Expr.resolve Pi M) =
      Expr.resolve ((R.slotAction g ⊗ₖ R.slotAction g) * Pi * (R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹))
        (R.moveRef g M) := by
  have h1 : (R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) * (R.slotAction g ⊗ₖ R.slotAction g) = 1 := by
    rw [← Matrix.mul_kronecker_mul, R.slotAction_inv_mul laws, Matrix.one_kronecker_one]
  have h2 : ((R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) ⊗ₖ (1 : Matrix Y Y L.K)) *
      (((R.slotAction g ⊗ₖ R.slotAction g) * (Pi * (R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹))) ⊗ₖ
        (1 : Matrix Y Y L.K)) =
      (Pi ⊗ₖ (1 : Matrix Y Y L.K)) * ((R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) ⊗ₖ (1 : Matrix Y Y L.K)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) (R.slotAction g ⊗ₖ R.slotAction g), h1,
      Matrix.one_mul]
  simp only [moveRef, Expr.resolve, Matrix.mul_assoc, h2]

/-- **The conjugate of a map of the letters through natural passages is kept by the slot moves.** -/
theorem moveRef₁_conjugate (laws : R.Laws) {PY : RefPassage R.Reg Y L.K} {PV : RefPassage R.Reg V L.K}
    (hY : R.SlotNatural PY) (hV : R.SlotNatural PV) (g : R.Perms) (f : Matrix V Y L.K) :
    R.moveRef₁ g (conjugate PY PV f) = conjugate PY PV f := by
  have hf : ((1 : Matrix V V L.K) ⊗ₖ R.slotAction g) * (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) =
      (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have hinv : (R.slotAction g ⊗ₖ (1 : Matrix Y Y L.K)) * (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, R.slotAction_mul_inv laws, Matrix.mul_one, Matrix.one_kronecker_one]
  calc R.moveRef₁ g (conjugate PY PV f)
      = ((R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * PV.cinv) * (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * PY.c *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) := by
        simp only [moveRef₁, conjugate, Matrix.mul_assoc]
    _ = PV.cinv * (((1 : Matrix V V L.K) ⊗ₖ R.slotAction g) * (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) * PY.c *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) := by
        rw [hV.cinv g]
        simp only [Matrix.mul_assoc]
    _ = PV.cinv * (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) * PY.c) *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) := by
        rw [hf]
        simp only [Matrix.mul_assoc]
    _ = PV.cinv * (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * PY.c *
          ((R.slotAction g ⊗ₖ (1 : Matrix Y Y L.K)) * (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K))) := by
        rw [← hY g]
        simp only [Matrix.mul_assoc]
    _ = conjugate PY PV f := by
        rw [hinv, Matrix.mul_one]
        rfl

/-- The `(g, g⁻¹)`-conjugate of the product: `∑ α_g(i, a) m(a; b, t) α_g⁻¹(b, c) = ∑ m(i; c, s) α_g(s, t)`. -/
theorem sum_slotAction_mul_inv (laws : R.Laws) (g : R.Perms) (i t c : R.Reg) :
    ∑ a, ∑ b, R.slotAction g i a * R.mul a (b, t) * R.slotAction g⁻¹ b c =
      ∑ s, R.mul i (c, s) * R.slotAction g s t := by
  have hd : ∀ s, ∑ b, R.slotAction g s b * R.slotAction g⁻¹ b c = if s = c then 1 else 0 := fun s => by
    have e := congrFun (congrFun (R.slotAction_mul_inv laws g) s) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using e
  calc ∑ a, ∑ b, R.slotAction g i a * R.mul a (b, t) * R.slotAction g⁻¹ b c
      = ∑ b, (∑ a, R.slotAction g i a * R.mul a (b, t)) * R.slotAction g⁻¹ b c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    _ = ∑ b, (∑ s, ∑ s', R.mul i (s, s') * R.slotAction g s b * R.slotAction g s' t) * R.slotAction g⁻¹ b c := by
        exact Finset.sum_congr rfl fun b _ => by rw [laws.slotAction_mul_hom g i b t]
    _ = ∑ s, ∑ s', R.mul i (s, s') * R.slotAction g s' t * ∑ b, R.slotAction g s b * R.slotAction g⁻¹ b c := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ s, R.mul i (c, s) * R.slotAction g s t := by
        simp only [hd, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        simp

/-- Three sums taken in the reverse order. -/
theorem sum_three_rev {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → L.K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_comm

/-- Three sums with the first taken last. -/
theorem sum_three_rot {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → L.K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The left extension commutes with the slot moves.** -/
theorem moveRef_leftExtend (laws : R.Laws) (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.moveRef g (leftExtend (R.regAlgebra laws) X) = leftExtend (R.regAlgebra laws) (R.moveRef₁ g X) := by
  ext ⟨p1, p2⟩ ⟨⟨q11, q12⟩, q2⟩
  simp only [moveRef, moveRef₁, leftExtend, regAlgebra, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hL : ∑ x, ∑ x1, (∑ x2, R.slotAction g p1 x2 * ∑ x3, R.mul x2 (x, x3) * X (x3, p2) (x1, q2)) *
      (R.slotAction g⁻¹ x q11 * R.slotAction g⁻¹ x1 q12) =
      ∑ x1, ∑ x3, (∑ a, ∑ b, R.slotAction g p1 a * R.mul a (b, x3) * R.slotAction g⁻¹ b q11) *
        (X (x3, p2) (x1, q2) * R.slotAction g⁻¹ x1 q12) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [sum_three_rev]
    refine Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hR : ∑ x, R.mul p1 (q11, x) *
      ∑ x1, (∑ x2, R.slotAction g x x2 * X (x2, p2) (x1, q2)) * R.slotAction g⁻¹ x1 q12 =
      ∑ x1, ∑ x3, (∑ s, R.mul p1 (q11, s) * R.slotAction g s x3) *
        (X (x3, p2) (x1, q2) * R.slotAction g⁻¹ x1 q12) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_three_rot]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x3 _ => ?_
  rw [R.sum_slotAction_mul_inv laws g p1 x3 q11]

/-- **The completion of a map of the letters through natural passages is kept by the slot moves.** -/
theorem moveRef_completion (laws : R.Laws) {PY : RefPassage R.Reg Y L.K} {PV : RefPassage R.Reg V L.K}
    (hY : R.SlotNatural PY) (hV : R.SlotNatural PV) (g : R.Perms) (f : Matrix V Y L.K) :
    R.moveRef g (completion (R.regAlgebra laws) PY PV f) = completion (R.regAlgebra laws) PY PV f := by
  rw [completion_eq_leftExtend, moveRef_leftExtend, moveRef₁_conjugate laws hY hV]

/-- **The unit of `α_g⁻¹`**: `∑ α_g⁻¹(b, u) η(u) = η(b)`. -/
theorem sum_slotAction_unit (laws : R.Laws) (g : R.Perms) (b : R.Reg) :
    ∑ u, R.slotAction g b u * R.unit u = R.unit b :=
  congrFun (laws.slotAction_unit g) b

/-- **The value at the unit commutes with the slot moves.** -/
theorem atUnit_moveRef (laws : R.Laws) (g : R.Perms) (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    atUnit (R.regAlgebra laws) (R.moveRef g M) = R.moveRef₁ g (atUnit (R.regAlgebra laws) M) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [atUnit, moveRef, moveRef₁, regAlgebra, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc _ = ∑ c, ∑ a, ∑ b, (R.slotAction g p1 a * M (a, p2) ((b, c), q2) * R.slotAction g⁻¹ c q1) *
          ∑ u, R.slotAction g⁻¹ b u * R.unit u := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [RecordDatum.sum_four_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => by ring
    _ = _ := by
        simp only [R.sum_slotAction_unit laws g⁻¹, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          ring

/-- **The composition rule with the second map read at the unit**: `compNode Z X = compRef Z (atUnit X)`. -/
def compRef {W : Type} (Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K) (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    Matrix (R.Reg × W) ((R.Reg × R.Reg) × Y) L.K :=
  Matrix.of fun p q => ∑ t, ∑ v, Z p ((q.1.1, t), v) * U (t, v) (q.1.2, q.2)

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] in
/-- The node composite is the reference composite of the unit reading. -/
theorem compNode_eq_compRef (laws : R.Laws) {W : Type} (Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K)
    (X : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    compNode (R.regAlgebra laws) Z X = R.compRef Z (atUnit (R.regAlgebra laws) X) :=
  rfl

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] in
/-- A multiplication on the reference of the output passes through `compRef`. -/
theorem compRef_left {W : Type} [Fintype W] [DecidableEq W] (A : Matrix R.Reg R.Reg L.K)
    (Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K) (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.compRef ((A ⊗ₖ (1 : Matrix W W L.K)) * Z) U = (A ⊗ₖ (1 : Matrix W W L.K)) * R.compRef Z U := by
  ext ⟨p1, p2⟩ ⟨⟨q11, q12⟩, q2⟩
  simp only [compRef, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_three_rot]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A multiplication on the input reference pair of the first map: the second factor passes to the second map. -/
theorem compRef_right {W : Type} [Fintype W] [DecidableEq W] (B B' : Matrix R.Reg R.Reg L.K)
    (Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K) (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.compRef (Z * ((B ⊗ₖ B') ⊗ₖ (1 : Matrix V V L.K))) U =
      R.compRef Z ((B' ⊗ₖ (1 : Matrix V V L.K)) * U) * ((B ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) ⊗ₖ
        (1 : Matrix Y Y L.K)) := by
  ext ⟨p1, p2⟩ ⟨⟨q11, q12⟩, q2⟩
  simp only [compRef, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [RecordDatum.sum_four_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
/-- A multiplication on the input reference of the second map becomes one on the second input reference. -/
theorem compRef_inner {W : Type} [Fintype W] [DecidableEq W] (B : Matrix R.Reg R.Reg L.K)
    (Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K) (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.compRef Z (U * (B ⊗ₖ (1 : Matrix Y Y L.K))) =
      R.compRef Z U * (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y L.K)) := by
  ext ⟨p1, p2⟩ ⟨⟨q11, q12⟩, q2⟩
  simp only [compRef, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_three_rot]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The composition rule commutes with the slot moves.** -/
theorem moveRef_compNode (laws : R.Laws) (g : R.Perms) {W : Type} [Fintype W] [DecidableEq W]
    (Z : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K) (X : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    R.moveRef g (compNode (R.regAlgebra laws) Z X) =
      compNode (R.regAlgebra laws) (R.moveRef g Z) (R.moveRef g X) := by
  rw [compNode_eq_compRef, compNode_eq_compRef, atUnit_moveRef]
  generalize atUnit (R.regAlgebra laws) X = U
  have h1 : (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix V V L.K)) * ((R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * U *
      (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K))) = U * (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, R.slotAction_inv_mul laws,
      Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul]
  have h2 : (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g⁻¹) ⊗ₖ (1 : Matrix Y Y L.K)) *
      ((R.slotAction g⁻¹ ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) ⊗ₖ (1 : Matrix Y Y L.K)) =
      (R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) ⊗ₖ (1 : Matrix Y Y L.K) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  simp only [moveRef, moveRef₁]
  rw [Matrix.mul_assoc (R.slotAction g ⊗ₖ (1 : Matrix W W L.K)) Z, compRef_left, compRef_right, h1, compRef_inner,
    Matrix.mul_assoc (R.compRef Z U), h2, Matrix.mul_assoc]

/-- **The tensor rule with the first map read at the unit and passed back**: `tensorConj Z X = tensorRef P
(atUnit Z * P.cinv) (atUnit X)`. -/
def tensorRef {V' Y' : Type} (P : RefPassage R.Reg Y L.K) (N : Matrix (R.Reg × V) (Y × R.Reg) L.K)
    (U : Matrix (R.Reg × V') (R.Reg × Y') L.K) : Matrix (R.Reg × (V × V')) (R.Reg × (Y × Y')) L.K :=
  Matrix.of fun p q => ∑ y₁, ∑ s, ∑ s₂, N (p.1, p.2.1) (y₁, s₂) * U (s₂, p.2.2) (s, q.2.2) * P.c (y₁, s) (q.1, q.2.1)

omit [Fintype V] [DecidableEq V] in
/-- The tensor conjugation is the reference tensor of the unit reading. -/
theorem tensorConj_eq_tensorRef (laws : R.Laws) {V' Y' : Type} (P : RefPassage R.Reg Y L.K)
    (Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K) :
    tensorConj (R.regAlgebra laws) P Z X =
      R.tensorRef P (atUnit (R.regAlgebra laws) Z * P.cinv) (atUnit (R.regAlgebra laws) X) :=
  rfl

/-- Four sums with the last taken first. -/
theorem sum_four_last {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → L.K) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d :=
        Finset.sum_congr rfl fun a _ => (sum_three_rot fun d b c => F a b c d).symm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm

/-- The reference tensor absorbs left multiplications on the left. -/
theorem tensorRef_left {V' Y' : Type} [Fintype V'] [DecidableEq V'] (P : RefPassage R.Reg Y L.K)
    (A : Matrix R.Reg R.Reg L.K) (N : Matrix (R.Reg × V) (Y × R.Reg) L.K) (U : Matrix (R.Reg × V') (R.Reg × Y') L.K) :
    R.tensorRef P ((A ⊗ₖ (1 : Matrix V V L.K)) * N) U =
      (A ⊗ₖ (1 : Matrix (V × V') (V × V') L.K)) * R.tensorRef P N U := by
  rw [← Matrix.one_kronecker_one]
  ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
  simp only [tensorRef, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_four_last]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- The reference tensor moves a middle multiplication into its argument. -/
theorem tensorRef_mid {V' Y' : Type} [Fintype V'] [DecidableEq V'] [Fintype Y'] (P : RefPassage R.Reg Y L.K)
    (B : Matrix R.Reg R.Reg L.K) (N : Matrix (R.Reg × V) (Y × R.Reg) L.K) (U : Matrix (R.Reg × V') (R.Reg × Y') L.K) :
    R.tensorRef P (N * ((1 : Matrix Y Y L.K) ⊗ₖ B)) U = R.tensorRef P N ((B ⊗ₖ (1 : Matrix V' V' L.K)) * U) := by
  ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
  simp only [tensorRef, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- When the passage commutes `B ⊗ 1` to `1 ⊗ B`, the reference tensor absorbs right multiplication
    by `B ⊗ 1`. -/
theorem tensorRef_right {V' Y' : Type} [Fintype V'] [DecidableEq V'] [Fintype Y'] [DecidableEq Y']
    (P : RefPassage R.Reg Y L.K) (B : Matrix R.Reg R.Reg L.K)
    (hP : P.c * (B ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ B) * P.c)
    (N : Matrix (R.Reg × V) (Y × R.Reg) L.K) (U : Matrix (R.Reg × V') (R.Reg × Y') L.K) :
    R.tensorRef P N (U * (B ⊗ₖ (1 : Matrix Y' Y' L.K))) =
      R.tensorRef P N U * (B ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') L.K)) := by
  ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
  have h := fun y s => congrFun (congrFun hP (y, s)) (q1, q21)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  simp only [tensorRef, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc _ = ∑ y₁, ∑ s₂, ∑ t, (N (p1, p21) (y₁, s₂) * U (s₂, p22) (t, q22)) *
          ∑ s, B t s * P.c (y₁, s) (q1, q21) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [sum_three_rot]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁, ∑ s₂, ∑ t, (N (p1, p21) (y₁, s₂) * U (s₂, p22) (t, q22)) *
          ∑ x, P.c (y₁, t) (x, q21) * B x q1 := by
        simp only [h]
    _ = _ := by
        symm
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [sum_three_rev]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The tensor rule commutes with the slot moves**, through a natural passage of the first input. -/
theorem moveRef_tensorNode (laws : R.Laws) (g : R.Perms) {V' Y' : Type} [Fintype V'] [DecidableEq V'] [Fintype Y']
    [DecidableEq Y'] {P : RefPassage R.Reg Y L.K} (hP : R.SlotNatural P)
    (Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K) :
    R.moveRef g (tensorNode (R.regAlgebra laws) P Z X) =
      tensorNode (R.regAlgebra laws) P (R.moveRef g Z) (R.moveRef g X) := by
  rw [tensorNode, tensorNode, moveRef_leftExtend]
  congr 1
  rw [tensorConj_eq_tensorRef, tensorConj_eq_tensorRef, atUnit_moveRef, atUnit_moveRef]
  generalize atUnit (R.regAlgebra laws) Z = Uz
  generalize atUnit (R.regAlgebra laws) X = Ux
  have hN : R.moveRef₁ g Uz * P.cinv = (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) *
      (Uz * P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g⁻¹)) := by
    simp only [moveRef₁, Matrix.mul_assoc]
    rw [hP.cinv g⁻¹]
  have hU : (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix V' V' L.K)) * R.moveRef₁ g Ux =
      Ux * (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y' Y' L.K)) := by
    simp only [moveRef₁]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, R.slotAction_inv_mul laws, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hN, tensorRef_left, tensorRef_mid, hU, tensorRef_right P (R.slotAction g⁻¹) (hP g⁻¹)]
  simp only [moveRef₁, Matrix.mul_assoc]

/-- The slot moves commute with reindexing the letters. -/
theorem moveRef_submatrix {V₂ Y₂ : Type} [Fintype V₂] [DecidableEq V₂] [Fintype Y₂] [DecidableEq Y₂] (g : R.Perms)
    (e : V₂ ≃ V) (f : Y₂ ≃ Y) (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    R.moveRef g (M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) f)) =
      (R.moveRef g M).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e)
        (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) f) := by
  ext ⟨p1, p2⟩ ⟨⟨q11, q12⟩, q2⟩
  simp only [moveRef, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The slot moves of maps `F(Y) → F(V)` commute with reindexing the letters. -/
theorem moveRef₁_submatrix {V₂ Y₂ : Type} [Fintype V₂] [DecidableEq V₂] [Fintype Y₂] [DecidableEq Y₂] (g : R.Perms)
    (e : V₂ ≃ V) (f : Y₂ ≃ Y) (M : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.moveRef₁ g (M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) f)) =
      (R.moveRef₁ g M).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) f) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [moveRef₁, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (R) in
/-- `π_φ = m (I ⊗ φ)` as a product of matrices. -/
theorem listPi_eq_mul (φ : Matrix R.Reg R.Reg L.K) :
    R.listPi φ = R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ φ) := by
  ext i ⟨a, b⟩
  simp only [listPi, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`π_{x h x⁻¹} = α_x π_h (α_x⁻¹ ⊗ α_x⁻¹)`.** -/
theorem pi_conj (laws : R.Laws) (x h : R.Perms) :
    R.pi (x * h * x⁻¹) = R.slotAction x * R.pi h * (R.slotAction x⁻¹ ⊗ₖ R.slotAction x⁻¹) := by
  rw [pi_eq_listPi, pi_eq_listPi, listPi_eq_mul, listPi_eq_mul, ← Matrix.mul_assoc (R.slotAction x) R.mul,
    R.slotAction_mul_eq laws, Matrix.mul_assoc R.mul, Matrix.mul_assoc R.mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, R.slotAction_mul_inv laws, laws.slotAction_mul, laws.slotAction_mul]

/-- **The resolution of a conjugate permutation is the conjugate resolution**:
`Π_{x h x⁻¹} = (α_x ⊗ α_x) Π_h (α_x⁻¹ ⊗ α_x⁻¹)`. -/
theorem resolution_conj (laws : R.Laws) (x h : R.Perms) :
    R.resolution (x * h * x⁻¹) =
      (R.slotAction x ⊗ₖ R.slotAction x) * R.resolution h * (R.slotAction x⁻¹ ⊗ₖ R.slotAction x⁻¹) := by
  have hadj : R.adj (R.pi (x * h * x⁻¹)) =
      (R.slotAction x ⊗ₖ R.slotAction x) * R.adj (R.pi h) * R.slotAction x⁻¹ := by
    rw [R.pi_conj laws, R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_slotAction laws, R.adj_slotAction laws, inv_inv,
      Matrix.mul_assoc]
  rw [resolution, resolution, hadj, R.pi_conj laws]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.slotAction x⁻¹) (R.slotAction x), R.slotAction_inv_mul laws, Matrix.one_mul]

/-- **A reader moves by the slot permutation** (Lemma 13.27 in the datum): `Θ_{x(i)} = (α_x ⊗ 1) Θ_i (α_x⁻¹ ⊗ 1)`. -/
theorem reader_slotMove (laws : R.Laws) (x : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.reader a (R.readerAct x a i) = R.moveRef₁ x (R.reader a i) := by
  have hinv : (R.slotAction x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *
      (R.slotAction x⁻¹ ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, R.slotAction_mul_inv laws, Matrix.mul_one, Matrix.one_kronecker_one]
  calc R.reader a (R.readerAct x a i)
      = R.reader a (R.readerAct x a i) *
          ((R.slotAction x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *
            (R.slotAction x⁻¹ ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))) := by
        rw [hinv, Matrix.mul_one]
    _ = R.moveRef₁ x (R.reader a i) := by
        rw [← Matrix.mul_assoc, ← laws.reader_slotAction a i x]
        rfl

/-- **A reader of a one-letter word moves by the slot permutation.** -/
theorem wordReader_slotMove (laws : R.Laws) (x : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.wordReader a (R.readerAct x a i) = R.moveRef₁ x (R.wordReader a i) := by
  rw [wordReader, wordReader, R.reader_slotMove laws, moveRef₁_submatrix]

end Move

/-- **The term of an expression with its labels moved by a slot permutation is the term moved by it**
(Lemma 13.27): conjugating every slot label by `x` and moving every reader slot by `x` moves the term by `α_x` on
the reference of its output and `α_x⁻¹ ⊗ α_x⁻¹` on the reference pair of its input. The completed coupons and
identities are kept (the passages intertwine the slot actions), the readers move with their slots, the resolutions
of the conjugate labels are the conjugate resolutions, and the two rules of the reference tree commute with the
moves. -/
theorem termOf_movedLabels (laws : R.Laws) (x : R.Perms) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      termOf R laws e (VerificationInput.movedLabels x e ℓ) = R.moveRef x (termOf R laws e ℓ)
  | _, _, .coupon k, h => by
    show Expr.resolve (R.resolution (x * h * x⁻¹)) (completion (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) (R.signature.input k)) (wordPassage (R.refPassage laws) (R.signature.output k))
        (R.signatureMat k)) =
      R.moveRef x (Expr.resolve (R.resolution h) (completion (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) (R.signature.input k)) (wordPassage (R.refPassage laws) (R.signature.output k))
        (R.signatureMat k)))
    rw [moveRef_resolve laws, resolution_conj laws,
      moveRef_completion laws (slotNatural_wordPassage R laws _) (slotNatural_wordPassage R laws _)]
  | _, _, .id w, h => by
    show Expr.resolve (R.resolution (x * h * x⁻¹)) (completion (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) w) (wordPassage (R.refPassage laws) w) 1) =
      R.moveRef x (Expr.resolve (R.resolution h) (completion (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) w) (wordPassage (R.refPassage laws) w) 1))
    rw [moveRef_resolve laws, resolution_conj laws,
      moveRef_completion laws (slotNatural_wordPassage R laws _) (slotNatural_wordPassage R laws _)]
  | _, _, .read a, ℓ => by
    show Expr.resolve (R.resolution (x * ℓ.1 * x⁻¹))
        (leftExtend (R.regAlgebra laws) (R.wordReader a (R.readerAct x a ℓ.2))) =
      R.moveRef x (Expr.resolve (R.resolution ℓ.1) (leftExtend (R.regAlgebra laws) (R.wordReader a ℓ.2)))
    rw [wordReader_slotMove laws, ← moveRef_leftExtend laws, moveRef_resolve laws, resolution_conj laws]
  | _, _, .comp f g, ℓ => by
    show Expr.resolve (R.resolution (x * ℓ.1 * x⁻¹)) (compNode (R.regAlgebra laws)
        (termOf R laws g (VerificationInput.movedLabels x g ℓ.2.2))
        (termOf R laws f (VerificationInput.movedLabels x f ℓ.2.1))) =
      R.moveRef x (Expr.resolve (R.resolution ℓ.1) (compNode (R.regAlgebra laws) (termOf R laws g ℓ.2.2)
        (termOf R laws f ℓ.2.1)))
    rw [termOf_movedLabels laws x g, termOf_movedLabels laws x f, ← moveRef_compNode laws, moveRef_resolve laws,
      resolution_conj laws]
  | _, _, @Expr.tensor _ _ u v u' v' f g, ℓ => by
    show Expr.resolve (R.resolution (x * ℓ.1 * x⁻¹)) ((tensorNode (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) u) (termOf R laws f (VerificationInput.movedLabels x f ℓ.2.1))
        (termOf R laws g (VerificationInput.movedLabels x g ℓ.2.2))).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v'))
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim u u'))) =
      R.moveRef x (Expr.resolve (R.resolution ℓ.1) ((tensorNode (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) u) (termOf R laws f ℓ.2.1) (termOf R laws g ℓ.2.2)).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v'))
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim u u'))))
    rw [termOf_movedLabels laws x f, termOf_movedLabels laws x g,
      ← moveRef_tensorNode laws x (slotNatural_wordPassage R laws u), ← moveRef_submatrix, moveRef_resolve laws,
      resolution_conj laws]


end RecordDatum

end SymPlGH.Evaluation.Odd.Record
