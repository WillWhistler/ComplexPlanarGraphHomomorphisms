module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Fine.PlacedColumns

/-!
# The reading at the last two slots of a compressed frame matrix (Lemma 15.17 of the base change)

Lemma 15.17 (the realization `F_B(f)` at the last pair of slots), Lemma 15.17 (the states of the
opened words read in the coordinates of the codes).

`pairRead` reads a map of opened words through its transport. The same reading applies to any matrix on the regular
range of the frame that is the compression of a regular matrix `F_B(f)` (`CmpReads`; no membership of a bank is
needed), in particular to the values of opened record maps that are not transports of maps of words:

* `CmpReads.unique`: the reading is unique (at least as many points of every code as slots of its sort, the last two
  slots of different sorts);
* `CmpReads.comp`, `CmpReads.adjoint`, `CmpReads.one`, `CmpReads.smul`, `CmpReads.add`, `CmpReads.sum`: readings
  compose, take adjoints to adjoints, the identity reads as the identity, and readings are linear; `cmpRead` is the
  reading, with `cmpRead_eq`, `cmpRead_mul`, `cmpRead_adjoint`;
* `CmpReads.of_pairReads`: a map of opened words reading as `f` has its compressed transport reading as `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}

/-- **A compressed frame matrix read at the last two slots**: the compression of a regular matrix `F_B(f)`. -/
def CmpReads {u v : Word L}
    (g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ)
    (f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ) : Prop :=
  ∃ M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ, PairOpened sort M f ∧
    FrameBank.Regular (R := R) M ∧ g = FrameBank.cmp (R := R) M

variable {R}

/-- **The reading of a compressed frame matrix is unique.** -/
theorem CmpReads.unique (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) {u v : Word L}
    {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    {f f' : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : CmpReads R g f) (h' : CmpReads R g f') : f = f' := by
  obtain ⟨M, hM, rM, hgM⟩ := h
  obtain ⟨M', hM', rM', hgM'⟩ := h'
  have hQ : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (M - M') = 0 := by
    rw [Matrix.mul_sub, ← regular_cmp M rM, ← regular_cmp M' rM', ← hgM, ← hgM', sub_self]
  exact sub_eq_zero.mp ((hM.sub hM').eq_zero_of_regular hcard hA hQ)

/-- **Readings of compressed frame matrices compose.** -/
theorem CmpReads.comp {u v w : Word L} {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    {g' : Matrix (Fin k × wordTy Y w) (Fin k × wordTy Y v) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    {f' : Matrix (F.Tup (lastTwo sort) × wordTy Y w) (F.Tup (lastTwo sort) × wordTy Y v) ℂ}
    (h : CmpReads R g f) (h' : CmpReads R g' f') : CmpReads R (g' * g) (f' * f) := by
  obtain ⟨M, hf, rM, hgM⟩ := h
  obtain ⟨N, hf', rN, hgN⟩ := h'
  refine ⟨N * M, hf.mul hf', FrameBank.regular_mul rM rN, ?_⟩
  rw [hgM, hgN, FrameBank.cmp_mul rM]

/-- **The reading of the adjoint of a compressed frame matrix is the adjoint of the reading.** -/
theorem CmpReads.adjoint {u v : Word L} {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : CmpReads R g f) : CmpReads R gᴴ fᴴ := by
  obtain ⟨M, hf, rM, hgM⟩ := h
  exact ⟨Mᴴ, hf.adjoint, FrameBank.regular_adjoint rM, by rw [hgM, FrameBank.cmp_adjoint]⟩

/-- The identity reads as the identity. -/
theorem CmpReads.one (u : Word L) :
    CmpReads R (1 : Matrix (Fin k × wordTy Y u) (Fin k × wordTy Y u) ℂ) 1 := by
  refine ⟨1, pairOpened_one sort, ?_, ?_⟩
  · unfold FrameBank.Regular
    rw [Matrix.mul_one, Matrix.one_mul]
  · rw [FrameBank.cmp, Matrix.mul_one, ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one]

/-- Readings of compressed frame matrices are closed under scalar multiples. -/
theorem CmpReads.smul (c : ℂ) {u v : Word L} {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : CmpReads R g f) : CmpReads R (c • g) (c • f) := by
  obtain ⟨M, hf, rM, hgM⟩ := h
  refine ⟨c • M, hf.smul c, ?_, ?_⟩
  · unfold FrameBank.Regular at *
    rw [Matrix.smul_mul, Matrix.mul_smul, rM]
  · rw [hgM, FrameBank.cmp, FrameBank.cmp, Matrix.mul_smul, Matrix.smul_mul]

/-- Readings of compressed frame matrices are closed under sums. -/
theorem CmpReads.add {u v : Word L} {g g' : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    {f f' : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : CmpReads R g f) (h' : CmpReads R g' f') : CmpReads R (g + g') (f + f') := by
  obtain ⟨M, hf, rM, hgM⟩ := h
  obtain ⟨M', hf', rM', hgM'⟩ := h'
  refine ⟨M + M', hf.add hf', ?_, ?_⟩
  · unfold FrameBank.Regular at *
    rw [Matrix.add_mul, Matrix.mul_add, rM, rM']
  · rw [hgM, hgM', FrameBank.cmp, FrameBank.cmp, FrameBank.cmp, Matrix.mul_add, Matrix.add_mul]

/-- Readings of compressed frame matrices are closed under finite sums. -/
theorem CmpReads.sum {ι : Type} (s : Finset ι) {u v : Word L}
    {g : ι → Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    {f : ι → Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : ∀ i ∈ s, CmpReads R (g i) (f i)) : CmpReads R (∑ i ∈ s, g i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_, ?_⟩
    · exact PairOpened.zero sort
    · unfold FrameBank.Regular
      rw [Matrix.zero_mul, Matrix.mul_zero]
    · rw [Finset.sum_empty, FrameBank.cmp, Matrix.mul_zero, Matrix.zero_mul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)

include hcard hA

end SymPlGH.Evaluation.Odd.Fine
