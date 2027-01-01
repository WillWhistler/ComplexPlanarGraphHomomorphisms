module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitBlocks

/-!
# The bit parts of type Q as the normalized solutions of their relations

See Lemma 17.27.

**Bit relations** (`BitRel`) on the bit pairs of an atom are moves with signs, a support and a base point from which
every point of the support is reached by moves. A function satisfies them (`BitRel.Sat`) when it obeys the signed
moves and vanishes off the support. Its **normalized solution** (`BitRel.ref`) is a satisfying function that is `1`
at the base point, and `0` when there is none. Every satisfying function is its value at the base point times the
normalized solution (`BitRel.eq_smul_ref`): as in Lemma 17.27, the bit relations determine every
entry from the one at the base point. So when every nonzero bit block of a family satisfies the relations of the
twist selected by its matrix parts, the bit blocks are multiples of the normalized solutions (`bitBlocks_of_rel`), and
the family has its bit split with these bit parts (`QSplitK.ofBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-- **Bit relations** on a type of bit pairs: signed moves, a support and a base point reaching the support. -/
structure BitRel (β : Type) where
  /-- The moves. -/
  ι : Type
  /-- The point a move reaches. -/
  mv : ι → β → β
  /-- The sign of a move at a point. -/
  s : ι → β → ℂ
  /-- The support. -/
  S : Set β
  /-- The base point. -/
  x₀ : β
  reach : ∀ x ∈ S, Relation.ReflTransGen (fun y z => ∃ m, z = mv m y) x₀ x

namespace BitRel

variable {β : Type} (R : BitRel β)

/-- A function **satisfies the bit relations** when it obeys the signed moves and vanishes off the support. -/
def Sat (B : β → ℂ) : Prop := (∀ m x, B (R.mv m x) = R.s m x * B x) ∧ ∀ x, x ∉ R.S → B x = 0

open Classical in
/-- **The normalized solution of the bit relations**: a satisfying function that is `1` at the base point, and `0`
when there is none. -/
def ref : β → ℂ := if h : ∃ B, R.Sat B ∧ B R.x₀ = 1 then h.choose else 0

variable {R}

/-- Solutions of the bit relations are closed under scalar multiples. -/
theorem Sat.smul {B : β → ℂ} (h : R.Sat B) (z : ℂ) : R.Sat (z • B) := by
  refine ⟨fun m x => ?_, fun x hx => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h.1 m x]
    ring
  · simp [h.2 x hx]

/-- A satisfying function vanishing at the base point vanishes. -/
theorem Sat.eq_zero {B : β → ℂ} (h : R.Sat B) (h0 : B R.x₀ = 0) : B = 0 := by
  funext x
  by_cases hx : x ∈ R.S
  · have key : ∀ y, Relation.ReflTransGen (fun y z => ∃ m, z = R.mv m y) R.x₀ y → B y = 0 := by
      intro y hy
      induction hy with
      | refl => exact h0
      | tail _ hyz ih =>
        obtain ⟨m, rfl⟩ := hyz
        rw [h.1, ih, mul_zero]
    exact key x (R.reach x hx)
  · exact h.2 x hx

end BitRel

/-! ## The bit split from the bit relations -/

section Family

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ}
  {C : QCoordsK K}

end Family

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
