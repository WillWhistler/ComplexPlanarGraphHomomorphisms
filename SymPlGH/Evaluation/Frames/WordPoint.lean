module

public import SymPlGH.Evaluation.Frames.WordGenerators
public import SymPlGH.Core.Physical.PhysicalRegularPointReadout
public import SymPlGH.Core.OneWireCopyPointBasis
public import SymPlGH.Core.Physical.PhysicalRegularOpenedPointProjections
public import SymPlGH.Core.FrobeniusRegularLeftAction

/-!
# The opening of a pointed code

See Lemma 13.19: on each slot the opened point acts by right
multiplication by the slot image of the point (`physicalRegularSlotPoint_rightRead`).
Read on the one-wire opening, the opening of the basis vector `e_c` at slot `i` is right
multiplication by `z_i(e_c)` (`WordOpening.oneWire_eq_rightMul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

namespace WordOpening

variable {n : ℕ} (R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

/-- Right multiplication by an element of the regular algebra. -/
def rightMul (w : Matrix (Fin (n + 2) → Fin (n + 2)) Unit ℂ) :
    Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ :=
  m * insertRightUnit w

include flip in
/-- The one-wire opening as right multiplication by the slot points. -/
theorem oneWire_eq_rightMul (i : Fin (n + 2)) (x y : Fin (n + 2) → Fin (n + 2)) (c : Fin (n + 2)) :
    oneWire R square braid self fix natural (i, x) (y, c) =
      rightMul R square braid self fix natural (z (oneWireBasisPoint (fun _ => c)) i) x y := by
  have h := congrFun (congrFun (physicalRegularSlotPoint_rightRead (n := n) R square braid self fix
    natural flip (oneWireBasisPoint (fun _ => c)) i) x) y
  rw [rightMul, ← h, Matrix.mul_apply, ← Equiv.sum_comp (Fin.appendEquiv (n + 2) 1),
    Fintype.sum_prod_type]
  simp only [appendCodePointMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kronecker_apply, Matrix.one_apply, oneWireBasisPoint, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single (fun _ => c) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rfl

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- The multiplicity of a named point: right multiplication by the slot image of the point at a
chosen slot. -/
def pointMultiplicity (a₀ x₀ : Fin (n + 2)) :
    Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ :=
  rightMul R square braid self fix natural (z (oneWireBasisPoint (fun _ => a₀)) x₀)

include flip in
/-- The point multiplicity of a pointed code is a self-adjoint idempotent compatible with the
    opening projection. -/
theorem pointMultiplicity_laws (a₀ x₀ : Fin (n + 2)) :
    (pointMultiplicity R square braid self fix natural a₀ x₀)ᴴ =
        pointMultiplicity R square braid self fix natural a₀ x₀ ∧
      pointMultiplicity R square braid self fix natural a₀ x₀ *
          pointMultiplicity R square braid self fix natural a₀ x₀ =
        pointMultiplicity R square braid self fix natural a₀ x₀ ∧
      O * pointMultiplicity R square braid self fix natural a₀ x₀ =
        pointMultiplicity R square braid self fix natural a₀ x₀ ∧
      pointMultiplicity R square braid self fix natural a₀ x₀ * O =
        pointMultiplicity R square braid self fix natural a₀ x₀ := by
  obtain ⟨herm, orth, sum⟩ := physicalRegularPoint_readers (n := n) R square braid self fix natural
    flip (by simp) (oneWireBasisPoint (fun _ => a₀)) (oneWireBasisPoint_copyPoint _)
  unfold pointMultiplicity rightMul
  refine ⟨herm x₀, by simp only [orth x₀ x₀, ↓reduceIte], ?_, ?_⟩
  · rw [← sum, Finset.sum_mul, Finset.sum_eq_single x₀ (fun j _ hj => by simp [orth j x₀, hj])
      (by simp)]
    simp only [orth x₀ x₀, ↓reduceIte]
  · rw [← sum, Finset.mul_sum, Finset.sum_eq_single x₀ (fun j _ hj => by
      simp [orth x₀ j, Ne.symm hj]) (by simp)]
    simp only [orth x₀ x₀, ↓reduceIte]

/-- Inserting a vector on the right commutes with a map on the other factor. -/
theorem insertRightUnit_comm (L : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ)
    (w : Matrix (Fin (n + 2) → Fin (n + 2)) Unit ℂ) :
    (L ⊗ₖ (1 : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ)) * insertRightUnit w =
      insertRightUnit w * L := by
  ext ⟨a, b⟩ c
  simp [insertRightUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  ring

include flip in
/-- Right multiplications commute with right multiplication by a central element. -/
theorem rightMul_comm_central (w c : Matrix (Fin (n + 2) → Fin (n + 2)) Unit ℂ)
    (central : m * insertLeftUnit c = m * insertRightUnit c) :
    rightMul R square braid self fix natural w * rightMul R square braid self fix natural c =
      rightMul R square braid self fix natural c * rightMul R square braid self fix natural w := by
  have laws := physicalRegularProduct_specialDaggerFrobenius (n := n) R square braid self fix natural
    flip
  have inter := frobeniusLeftAction_intertwines m c laws.assoc
  change (m * insertLeftUnit c) * m = m * ((m * insertLeftUnit c) ⊗ₖ _) at inter
  unfold rightMul
  rw [← central]
  calc m * insertRightUnit w * (m * insertLeftUnit c)
      = m * (insertRightUnit w * (m * insertLeftUnit c)) := Matrix.mul_assoc _ _ _
    _ = m * (((m * insertLeftUnit c) ⊗ₖ (1 : Matrix (Fin (n + 2) → Fin (n + 2))
          (Fin (n + 2) → Fin (n + 2)) ℂ)) * insertRightUnit w) := by rw [insertRightUnit_comm]
    _ = m * insertLeftUnit c * (m * insertRightUnit w) := by
        rw [← Matrix.mul_assoc, ← inter, Matrix.mul_assoc]

include flip in
/-- If the named point is central for the multiplication, the point multiplicity commutes with the
    self-passage in the sense of `QComm`. -/
theorem qcomm_point (a₀ x₀ : Fin (n + 2))
    (central : m * insertLeftUnit (z (oneWireBasisPoint (fun _ => a₀)) x₀) =
      m * insertRightUnit (z (oneWireBasisPoint (fun _ => a₀)) x₀)) :
    QComm R square braid self fix natural (pointMultiplicity R square braid self fix natural a₀ x₀) := by
  obtain ⟨_, _, left, right⟩ := pointMultiplicity_laws R square braid self fix natural flip a₀ x₀
  set Q := pointMultiplicity R square braid self fix natural a₀ x₀
  suffices h : ∀ w : Word Bool, Intertwines R square braid self fix natural Q
      (1 : Matrix (Word.Index (fun _ : Bool => n + 2) w) _ ℂ) 1 from fun w => (h w).symm
  intro w
  induction w with
  | empty =>
    unfold Intertwines
    ext ⟨u, x⟩ ⟨y, u'⟩
    simp only [wordOpen, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.of_apply]
    have e1 := congrFun (congrFun left x) y
    have e2 := congrFun (congrFun right x) y
    simp only [Matrix.mul_apply] at e1 e2
    simp [e1, e2]
  | letter b =>
    unfold Intertwines
    change ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) ⊗ₖ Q) * oneWire R square braid self fix natural =
      oneWire R square braid self fix natural * (Q ⊗ₖ (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ))
    ext ⟨i, x⟩ ⟨y, c⟩
    rw [one_kronecker_mul_apply]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      oneWire_eq_rightMul R square braid self fix natural flip]
    have comm' : rightMul R square braid self fix natural (z (oneWireBasisPoint (fun _ => c)) i) * Q =
        Q * rightMul R square braid self fix natural (z (oneWireBasisPoint (fun _ => c)) i) :=
      rightMul_comm_central R square braid self fix natural flip _ _ central
    have comm := congrFun (congrFun comm' x) y
    simp only [Matrix.mul_apply] at comm
    rw [← comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp
  | tensor X Z hX hZ =>
    have h := hX.tensor hZ
    convert h using 1 <;> exact Matrix.one_kronecker_one.symm

/-- The literal point at a coordinate. -/
def litPoint (x : Fin (n + 2)) : Matrix (Fin (n + 2)) Unit ℂ := Matrix.of fun i _ => if i = x then 1 else 0

include flip in
/-- **The named point is intertwined**: the literal point at the slot `x₀` and the physical point
`e_{a₀}`, with the point multiplicity. -/
theorem intertwines_point (a₀ x₀ : Fin (n + 2)) (b : Bool) :
    Intertwines R square braid self fix natural (pointMultiplicity R square braid self fix natural a₀ x₀)
      (X := .empty) (Y := .letter b) (litPoint (n := n) x₀) (litPoint (n := n) a₀) := by
  obtain ⟨_, orth, _⟩ := physicalRegularPoint_readers (n := n) R square braid self fix natural
    flip (by simp) (oneWireBasisPoint (fun _ => a₀)) (oneWireBasisPoint_copyPoint _)
  obtain ⟨_, _, _, right⟩ := pointMultiplicity_laws R square braid self fix natural flip a₀ x₀
  unfold Intertwines
  change (litPoint (n := n) x₀ ⊗ₖ pointMultiplicity R square braid self fix natural a₀ x₀) *
      wordOpen R square braid self fix natural .empty =
    oneWire R square braid self fix natural *
      (pointMultiplicity R square braid self fix natural a₀ x₀ ⊗ₖ litPoint (n := n) a₀)
  ext ⟨i, x⟩ ⟨y, u⟩
  have e1 := congrFun (congrFun right x) y
  have e2 := congrFun (congrFun (orth i x₀) x) y
  simp only [Matrix.mul_apply] at e1
  simp only [wordOpen, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, litPoint,
    Matrix.of_apply, oneWire_eq_rightMul R square braid self fix natural flip]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  have lhs : ∑ y₁, (if i = x₀ then (1 : ℂ) else 0) *
      pointMultiplicity R square braid self fix natural a₀ x₀ x y₁ * O y₁ y =
      (if i = x₀ then 1 else 0) * pointMultiplicity R square braid self fix natural a₀ x₀ x y := by
    rw [← e1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have rhs : ∑ x₁, ∑ y₁, rightMul R square braid self fix natural
        (z (oneWireBasisPoint fun _ => y₁) i) x x₁ *
        (pointMultiplicity R square braid self fix natural a₀ x₀ x₁ y * if y₁ = a₀ then 1 else 0) =
      ∑ x₁, rightMul R square braid self fix natural (z (oneWireBasisPoint fun _ => a₀) i) x x₁ *
        pointMultiplicity R square braid self fix natural a₀ x₀ x₁ y := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [lhs, rhs]
  change _ = ∑ x₁, (m * insertRightUnit (z (oneWireBasisPoint fun _ => a₀) i)) x x₁ *
    (m * insertRightUnit (z (oneWireBasisPoint fun _ => a₀) x₀)) x₁ y
  rw [← Matrix.mul_apply, e2]
  by_cases h : i = x₀
  · subst h; simp only [↓reduceIte, one_mul]; rfl
  · simp [h]

end WordOpening

end SymPlGH.Evaluation.Frames
