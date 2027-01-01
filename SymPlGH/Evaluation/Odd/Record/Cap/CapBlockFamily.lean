module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapBlockStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootStates
public import SymPlGH.Evaluation.Odd.Record.RawCodeLegs
public import SymPlGH.Evaluation.Summation.Marginal

/-!
# The cap rule on blocks of code legs from the family of the code legs

See Section 15. For code legs `CL` with values in `Fin q`, the cap order at the
root read on tuples of legs (`capMB`) satisfies the cap rule (`capR1B`, `capPreservesB`, `capSurvivorsB`,
`capClassesB`) when at every arc the norms and the kernel lie in one closed family over `Fin q` with finitely
many rays at `q * q` (`CapKernelsInFamilyB`); then the block record of every compiled record has a support
witness (`supportWitness_blockRecord_of_capFamilyB`).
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

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

variable (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
  (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' family.functions (q * q)).Finite)

/-! ### Doubled records on legs -/

section Doubled

open Classical in
/-- The inversion of permutation codes: `code g ↦ code g⁻¹`, other values fixed. -/
def invCode (c : Fin d) : Fin d :=
  match Expr.decodePerm code c with
  | some g => code g⁻¹
  | none => c

open Classical in
/-- **The masked record on legs** of a closed expression: the block record of the record on tuples with the
codes of the masked positions inverted (the mirror half of a doubled diagram, Lemma 15.23). -/
def maskedLegRecord (D : Expr R.signature [] []) (mask : Fin (Expr.arity D) → Bool) :
    (Fin (R.legArity laws CL D) → Fin q) → L.K :=
  blockRecord (CL.termWidth D) (CL.termBlocks code D)
    (fun z => Expr.tupleRecord code (R.recordOf laws D) (fun i => if mask i then R.invCode code (z i) else z i))

/-- **The masked records of closed expressions lie in the family** (Lemmas 15.23 and 15.19): for every
closed expression and every mask of permutation positions, the masked record on legs is zero or a member of
the scaled family. At the family of the code legs with the reversed resolution, the masked positions are read
through it (a slot edge reversed by the new gap uses its inverse twist, and identified variables of the copies
are joined at the exterior, Lemma 15.23). -/
def MaskedRecordsInFamily (family : ClosedRecordFamily (L.toMatrixValuePresentation q)) : Prop :=
  ∀ (D : Expr R.signature [] []) (mask : Fin (Expr.arity D) → Bool),
    (∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) →
      R.maskedLegRecord laws code CL D mask = 0 ∨
        R.maskedLegRecord laws code CL D mask ∈ family.scaled.functions (R.legArity laws CL D)

/-- **A doubled record on legs**: the complex value of a nonzero multiple of a masked record on legs of a
closed expression `D` (a mask of permutation positions), each leg of `D` read at a leg of the tuple or summed
(Lemma 15.23: the variables of the copies identified at the exterior, the bending nodes summed). -/
def DoubledRecordB {n : ℕ} (F : (Fin n → Fin q) → ℂ) : Prop :=
  ∃ (D : Expr R.signature [] []) (mask : Fin (Expr.arity D) → Bool)
    (_ : ∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) (k : ℕ)
    (σ : Fin (R.legArity laws CL D) → Fin n ⊕ Fin k) (c : L.K), c ≠ 0 ∧
    ∀ t, L.complexEmbedding (c * ∑ w : Fin k → Fin q,
      R.maskedLegRecord laws code CL D mask (fun i => Sum.elim t w (σ i))) = F t

variable {R laws CL}

/-- **A doubled record on legs lies in the scaled family with zero adjoined.** -/
theorem exists_mem_withZero_of_doubledB {family : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    (masked : R.MaskedRecordsInFamily laws code CL family) {n : ℕ} {F : (Fin n → Fin q) → ℂ}
    (h : R.DoubledRecordB laws code CL F) :
    ∃ f ∈ family.withZero.scaled.functions n, ∀ t, L.complexEmbedding (f t) = F t := by
  obtain ⟨D, mask, hmask, k, σ, c, hc, hF⟩ := h
  have hD := ClosedRecordFamily.mem_withZero_scaled family (masked D mask hmask)
  let τ : Fin (R.legArity laws CL D) → Fin (n + k) := fun i => Sum.elim (Fin.castAdd k) (Fin.natAdd n) (σ i)
  have hre := family.withZero.scaled.reindex hD τ
  have hsum := sum_append_mem family.withZero.scaled k hre
  obtain ⟨c', hc', f₀, hf₀, heq⟩ := hsum
  let g : (Fin n → Fin q) → L.K := fun t => ∑ w : Fin k → Fin q,
    R.maskedLegRecord laws code CL D mask (fun i => Sum.elim t w (σ i))
  have hg : ∀ t, g t = (c' • f₀) t := by
    intro t
    refine Eq.trans ?_ (congrFun heq t)
    refine Finset.sum_congr rfl fun w _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    funext i
    simp only [Function.comp, τ]
    rcases σ i with a | b
    · simp
    · simp
  refine ⟨fun t => c * g t, ⟨@HMul.hMul L.K L.K L.K _ c c', @mul_ne_zero L.K _ _ _ c c' hc hc', f₀, hf₀, ?_⟩, hF⟩
  funext t
  rw [hg]
  exact (mul_assoc (G := L.K) c c' (f₀ t)).symm

end Doubled

end RecordDatum

open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

end SymPlGH.Evaluation.Odd.Record
