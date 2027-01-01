module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSupportStates
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio
public import SymPlGH.Problem.Native.NativeSandwichCongruence

/-!
# The cap rule facts of the odd support witness from one closed family

Lemmas 13.1, 15.19 and 15.23, Section 12. The squared norms and kernels of Lemma 15.23 are records of
doubled diagrams: a state composed with its mirror through the genuine cups and caps. Suppose that, at
every arc of the cap order, three functions of the tuples lie in one closed record family with finitely
many rays at the square arity, up to nonzero scalars (`CapKernelsInFamily`):

* the squared norm `Tr M_z` of the state before the cap;
* the squared norm `Tr(M_z G)` of the state after the cap, passed through the letters on its left;
* the kernel `Tr(M_z M_w)` on doubled tuples.

Then (Lemma 12.7) the kernel has one nonzero value, since its values are nonnegative
and its nonzero values differ by roots of unity (`capR1`, Lemma 13.1). The common Mal'tsev operation
of the family Lemma 12.1 preserves `Σ_j` and `Σ_{j+1}`, and equality of the reduced operators is a
congruence on `Σ_j` (`capClasses`, the sandwich test). So the fields (b) and (c) of
`supportWitness_of_capOrder` follow (`supportWitness_of_capFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

/-- A Gram matrix has zero trace iff it is zero. -/
theorem trace_eq_zero_iff_of_isGram {n : Type} [Fintype n] {M : Matrix n n ℂ} (h : IsGram M) :
    M.trace = 0 ↔ M = 0 := by
  obtain ⟨k, X, rfl⟩ := h
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.conjTranspose_mul_self_eq_zero]

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

variable (family : ClosedRecordFamily (L.toMatrixValuePresentation d))
  (finite : (projectiveRay (L.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite)

/-- The common Mal'tsev operation of the scaled family. -/
def capOp : Fin d → Fin d → Fin d → Fin d :=
  Classical.choose (ClosedRecordFamily.exists_commonMalTsev (L.toMatrixValuePresentation d)
    family.scaled (ClosedRecordFamily.finite_scaledFrame family finite))

/-- The cap operation is a Mal'tsev operation preserving every function of the scaled family. -/
theorem capOp_spec : IsMalTsev (capOp family finite) ∧
    ∀ n (f : (Fin n → Fin d) → L.K), f ∈ family.scaled.functions n →
      PreservesRelation (capOp family finite) (fun a => f a ≠ 0) := by
  have h := Classical.choose_spec (ClosedRecordFamily.exists_commonMalTsev
    (L.toMatrixValuePresentation d) family.scaled (ClosedRecordFamily.finite_scaledFrame family finite))
  exact ⟨h.1, h.2.1⟩

/-- The complex embedding of `x` is nonzero iff `x` is. -/
theorem embedding_ne_zero_iff (x : L.K) : L.complexEmbedding x ≠ 0 ↔ x ≠ 0 :=
  not_congr (map_eq_zero_iff _ L.complexEmbedding.injective)

end RecordDatum

open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

end SymPlGH.Evaluation.Odd.Record
