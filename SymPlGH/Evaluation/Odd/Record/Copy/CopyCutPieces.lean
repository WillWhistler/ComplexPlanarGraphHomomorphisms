module

public import SymPlGH.Evaluation.Odd.Record.PinCentreOwnPoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.PinCentreCopyCentral
/-!
# The piece as the sum of its copies, each read by the central cut of its own copy (Section 15)

Section 15: in `F_R` the operation sends the `c` copy of the input to the `c` summand
of the output, and its `c` component is the corresponding operation on `S_c^v ⊗_(z_c R) S_c`, zero on the other middle
positions.

The middle positions are the pin blocks `P_c` (orthogonal idempotents summing to one). The piece `Θ = K D Λ` is the sum
of its copies `Θ_c = K D (1 ⊗ P_c) Λ`, the `c` component having the middle cut `z_c = P_c`. Each copy lies under the
pin `c` alone and reads one point there, so it is read by the central cut of its own copy (`CopyCentralRead`). Hence
the piece is a sum of pieces each read by the central cut of its own copy (`CopyCentralReads`), which is all the
commutation of the pins with the centre images needs (`CopyCentralReads.comm`). No term of one copy has to be killed
by the cut of another: the whole piece is in general not under one pin, since the centre slices at a nonzero pin
block always sum to one (`pinSlices_scalars_sum`).

`copyCentralReads_of_copyCuts` assembles this from the data of `copyCentralRead_of_leaves`, the pin blocks being
orthogonal idempotents with sum one; the one-point leaf at each pin follows from the centre slices being orthogonal
idempotents with sum one (`slices_one_point_at_pin`, `copyCentralReads_of_copyCuts_slices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y T W Z : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  [Fintype W] [DecidableEq W]

/-- **A sum of pieces each read by the central cut of its own copy** (Section 15): `Θ = Σ_i Θ_i`, finitely many
pieces, every `Θ_i` read by the central cut of its copy (several pieces can lie under one pin). -/
def CopyCentralReads {H : Type} (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ) (Θ : Matrix (r × Y) Z ℂ) : Prop :=
  ∃ (n : ℕ) (Θs : Fin n → Matrix (r × Y) Z ℂ), Θ = ∑ i, Θs i ∧ ∀ i, CopyCentralRead F R (Θs i)

/-- **A finite family of pieces each read by the central cut of its own copy gives `CopyCentralReads`.** -/
theorem CopyCentralReads.of_family {H ι : Type} [Fintype ι] {F : T → Matrix r r ℂ} {R : H → Matrix r r ℂ}
    {Θ : Matrix (r × Y) Z ℂ} (Θs : ι → Matrix (r × Y) Z ℂ) (he : Θ = ∑ i, Θs i)
    (hs : ∀ i, CopyCentralRead F R (Θs i)) : CopyCentralReads F R Θ :=
  ⟨Fintype.card ι, fun i => Θs ((Fintype.equivFin ι).symm i),
    he.trans (Equiv.sum_comp (Fintype.equivFin ι).symm Θs).symm, fun _ => hs _⟩

/-- **On a sum of pieces read by the central cuts of their copies the pins and the centre images commute**
(Section 15). -/
theorem CopyCentralReads.comm {H : Type} {F : T → Matrix r r ℂ} {R : H → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ}
    (hO : CopyCentralReads F R Θ) (t : T) (h : H) :
    (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) =
      (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * ((F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) := by
  obtain ⟨n, Θs, rfl, hs⟩ := hO
  simp only [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun c _ => (hs c).comm t h

/-- The zero piece is read by the central cut of any copy. -/
theorem copyCentralRead_zero {H : Type} (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ) (u : T) :
    CopyCentralRead F R (0 : Matrix (r × Y) Z ℂ) :=
  ⟨u, fun _ => 0, fun t => by simp, fun h => by simp, fun t h => by simp⟩

/-- A piece read by the central cut of its copy is a sum of such pieces. -/
theorem CopyCentralRead.reads {H : Type} {F : T → Matrix r r ℂ} {R : H → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ}
    (hO : CopyCentralRead F R Θ) : CopyCentralReads F R Θ := by
  obtain ⟨u, _⟩ := id hO
  refine CopyCentralReads.of_family (fun c => if c = u then Θ else 0) (by simp) fun c => ?_
  by_cases hc : c = u
  · simp only [hc, ite_true]
    exact hO
  · simp only [hc, ite_false]
    exact copyCentralRead_zero F R u

/-- A map beside the identity of the pin factor commutes with every map beside the identity of the other factor. -/
theorem kron_one_comm_one_kron_beside {Y' : Type} [Fintype Y'] [DecidableEq Y'] (A : Matrix r r ℂ) (M : Matrix Y' Y ℂ) :
    (A ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix r r ℂ) ⊗ₖ M) =
      ((1 : Matrix r r ℂ) ⊗ₖ M) * (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **The reading by the central cut of a copy is kept by a map beside the identity of the other factor.** -/
theorem CopyCentralRead.one_kron_mul {H Y' : Type} [Fintype Y'] [DecidableEq Y'] {F : T → Matrix r r ℂ}
    {R : H → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ} (hO : CopyCentralRead F R Θ) (M : Matrix Y' Y ℂ) :
    CopyCentralRead F R (((1 : Matrix r r ℂ) ⊗ₖ M) * Θ) := by
  obtain ⟨u, Zc, h1, h2, h3⟩ := hO
  refine ⟨u, Zc, fun t => ?_, fun h => ?_, h3⟩
  · rw [← Matrix.mul_assoc, kron_one_comm_one_kron_beside, Matrix.mul_assoc, h1 t]
    by_cases ht : t = u
    · simp only [ht, ite_true]
    · simp only [ht, ite_false, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, kron_one_comm_one_kron_beside, Matrix.mul_assoc, h2 h, ← Matrix.mul_assoc,
      ← kron_one_comm_one_kron_beside, Matrix.mul_assoc]

/-- **A sum of pieces read by the central cuts of their copies is kept by a map beside the identity of the other
factor.** -/
theorem CopyCentralReads.one_kron_mul {H Y' : Type} [Fintype Y'] [DecidableEq Y'] {F : T → Matrix r r ℂ}
    {R : H → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ} (hO : CopyCentralReads F R Θ) (M : Matrix Y' Y ℂ) :
    CopyCentralReads F R (((1 : Matrix r r ℂ) ⊗ₖ M) * Θ) := by
  obtain ⟨n, Θs, rfl, hs⟩ := hO
  exact ⟨n, fun c => ((1 : Matrix r r ℂ) ⊗ₖ M) * Θs c, Matrix.mul_sum _ _ _, fun c => (hs c).one_kron_mul M⟩

end SymPlGH.Evaluation.Odd.Record
