module

public import SymPlGH.Core.RectangularCornerMultiplicationEquiv
public import Mathlib.Data.Matrix.Basis

/-!
# Common coordinates for rectangular corner registers

Each port index embeds in a fixed finite register. Padding
a rectangle by zero preserves composition when the two
middle indices use the same register embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix

variable {F D U V W : Type*} [Field F] [Fintype D] [DecidableEq D]

/-- The inclusion matrix of a port in the fixed register. -/
def cornerRegisterEmbedding {X : Type*} (e : X ↪ D) : Matrix D X F :=
  Matrix.of fun i j => if i = e j then 1 else 0

variable [Fintype U] [Fintype V] [Fintype W]

/-- Restricting a zero-padded register recovers its exact
port coordinates. -/
theorem cornerRegisterEmbedding_transpose_mul {X : Type*} [DecidableEq X] (e : X ↪ D) :
    (cornerRegisterEmbedding (F := F) e).transpose * cornerRegisterEmbedding (F := F) e = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · by_cases same : x = y
    · subst y
      simp [cornerRegisterEmbedding]
    · simp [cornerRegisterEmbedding, same, e.injective.ne same]
  · intro i _ other
    simp [cornerRegisterEmbedding, other]
  · simp

section Rows

variable {Label : Type*} {A B C : Label → Type*}
variable [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
variable [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
variable [∀ l, Fintype (C l)] [∀ l, DecidableEq (C l)]

end Rows

end SymPlGH.CopyPartition
