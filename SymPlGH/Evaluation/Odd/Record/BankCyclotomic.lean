module

public import SymPlGH.Decision.Even.Bound.Cyclotomic
public import SymPlGH.Evaluation.Odd.Fine.ScaledBank

/-!
# The banks of the local palette of a cyclic datum are cyclotomic (Sections 41 and 44)

Section 41 (cyclic data and the neutral pair: the unnormalized tensors of `Loc(D)` belong to `K`, with
`K = ℚ(ζ_N)` at `N = h`), Section 44 (the single joins and the insertion have representatives over
`ℚ(ζ_h)`) and Section 41 (the field representatives up to scale over one number field).

At a cyclic presentation of a framed product datum, every entry of the block is a root of unity of the entry period
and every field value is zero or a root of unity of the tag period, which the entry period divides; a table of a marked
operator of the local palette is a sum of products of these entries (`table_mem`). So:

* `localPalette_table_mem`: **the tables of the marked operators of the local palette are read in `ℚ(ζ_h)`**
  (`cycField`, `h` the tag period);
* `exists_map_eq_of_mem`: a complex matrix with entries in a subfield is the image of a matrix over the subfield;
* `bank_scaled_mem`: **a member of the bank of the local palette between two charts is, read through the charts, a
  nonzero multiple of a matrix over `ℚ(ζ_h)`**: `B M Aᴴ = s⁻¹ · table`; so is a member up to a nonzero complex scalar
  (`scaledMem_scaled_mem`). The square roots `√n` of the charts enter only through `A` and `B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Decision.Arithmetic SymPlGH.Decision.Even.Bound
open scoped Matrix

variable {k : ℕ} {P : Presentation k k} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}

/-- **The tables of the marked operators of the local palette are read in `ℚ(ζ_h)`** (Section 41: the
unnormalized tensors of `Loc(D)` belong to `K`), `h` the tag period: the blocks are roots of unity of the entry
period, which divides `h`, and the fields are zero or roots of unity of `h`. -/
theorem localPalette_table_mem (C : FramedCyclicPresentation D period) {a b : ℕ} {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    (G : MarkedRectangularOperator (FramedCyclicPresentation.localPalette D period) u v p p')
    (y : Fin b → Fin k ⊕ Fin k) (x : Fin a → Fin k ⊕ Fin k) :
    D.presentation.field.complexEmbedding (G.table y x) ∈ cycField C.tagPeriod := by
  have hN := C.tag_period_positive
  let S : Subsemiring D.presentation.field.K :=
    (cycField C.tagPeriod).toSubalgebra.toSubsemiring.comap D.presentation.field.complexEmbedding
  have root : ∀ z : D.presentation.field.K, z = 0 ∨ z ^ C.tagPeriod = 1 → z ∈ S := by
    rintro z (h | h)
    · rw [h]; exact S.zero_mem
    · show D.presentation.field.complexEmbedding z ∈ cycField C.tagPeriod
      exact mem_cycField hN (by rw [← map_pow, h, map_one])
  have hb : ∀ i j, D.presentation.block i j ∈ S := fun i j => by
    obtain ⟨m, hm⟩ := C.entryDivides
    exact root _ (Or.inr (by rw [hm, pow_mul, C.entryPeriodic, one_pow]))
  exact table_mem S hb (fun μ x => root _ (C.leftRoots μ x)) (fun μ y => root _ (C.rightRoots μ y)) G y x

/-- A complex matrix with entries in a subfield is the image of a matrix over the subfield. -/
theorem exists_map_eq_of_mem {m n : Type*} (T : IntermediateField ℚ ℂ) {M : Matrix m n ℂ} (hM : ∀ i j, M i j ∈ T) :
    ∃ W : Matrix m n T, M = W.map (algebraMap T ℂ) :=
  ⟨Matrix.of fun i j => ⟨M i j, hM i j⟩, by ext i j; rfl⟩

/-- **A member of the bank of the local palette between two charts is, read through the charts, a nonzero multiple of
a matrix over `ℚ(ζ_h)`** (Section 41): `B M Aᴴ` is the table of a marked operator divided by its nonzero
field scalar. -/
theorem bank_scaled_mem (C : FramedCyclicPresentation D period) {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {A : Matrix (Fin a → Fin k ⊕ Fin k) I ℂ} {B : Matrix (Fin b → Fin k ⊕ Fin k) J ℂ} {M : Matrix J I ℂ}
    (hM : M ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v p p' A B) :
    ∃ (c : ℂ) (W : Matrix (Fin b → Fin k ⊕ Fin k) (Fin a → Fin k ⊕ Fin k) (cycField C.tagPeriod)),
      c ≠ 0 ∧ B * M * Aᴴ = c • W.map (algebraMap (cycField C.tagPeriod) ℂ) := by
  obtain ⟨G, s, hs, hread⟩ := hM
  have hs' : D.presentation.field.complexEmbedding s ≠ 0 := (map_ne_zero _).2 hs
  obtain ⟨W, hW⟩ := exists_map_eq_of_mem (cycField C.tagPeriod)
    (M := G.table.map D.presentation.field.complexEmbedding) fun i j => localPalette_table_mem C G i j
  refine ⟨(D.presentation.field.complexEmbedding s)⁻¹, W, inv_ne_zero hs', ?_⟩
  rw [← hW, hread, smul_smul, inv_mul_cancel₀ hs', one_smul]

end SymPlGH.Evaluation.Odd.Record
