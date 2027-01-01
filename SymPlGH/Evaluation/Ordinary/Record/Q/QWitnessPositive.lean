module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QRecordParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FamilySteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapSteps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap rule facts of a type Q record from positive prefix states

See Lemma 17.26 and Lemma 12.8 (including the cap rule) and Lemma 12.1 (the table lemma). The
support algorithm is the same for
type Q as for type M: each step tests two closed diagrams, the comparison kernel and the next norm, and Lemma 17.27
evaluates each of them at complete tuples, at every exterior label, as the phase sum of its own bit system times the
strand value of its coded template; the tests sum over the exterior labels (`qValueSumL`).

* `QPositiveStep`: one step from positive matrices `M_z` of the prefix states and the key of the step (`keyOf`, the
  letters at its raw positions). The norm before the step vanishes exactly where `M_z` does, the norm after the step
  is a function of the key and `M_z` and implies the norm before it, the trace kernel `Tr(M_a M_b)` is the image of a
  member of the scaled family, and the summed Q templates of the step decide the kernel on the pairs of the
  support with equal keys and the next norm on the support. The classes are the pairs `(key, M_z)` (Lemma 12.8).
* `classUnion_of_qPositiveStep`: such a step satisfies the class union hypotheses of the cap rule for the common
  Mal'tsev operation of the family, when both norms are members of the scaled family.
* `qPositiveStep_of_redOp`: a positive step from the reduced operators of the coefficients of the prefix states, a
  group matrix depending only on the key, and the identities of the two norms and of the kernel as traces.
* `qWitnessFacts_of_positive`: norms in the scaled family starting at a relation framed by the start frame, ending at
  the support of the record, with a positive step between consecutive norms, give the field `witness_facts` of
  `CapWitnessData` for the Q cap steps.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix PlanarCounting.Statement SymPlGH.Core SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.Overlap SymPlGH.Algorithm.BlockFrame SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped ComplexOrder

namespace Strand

variable {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (T : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (κ : L.K →+* ℂ)

/-- **One positive step of a Q record** between the norm `nrm` of the prefix before it and the norm `nrm'` after it:
positive matrices `M_z` on `ι` coordinates vanishing exactly where `nrm` does, the next norm a function of the key
and of `M_z` that implies the norm before it, the trace kernel the image of a member of the scaled family, the classes
`(key, M_z)` at most `r`, and the Q templates of the step deciding the kernel on the pairs of the support with equal
keys and the next norm on the support. -/
def QPositiveStep (e : QCapStepL m R nA nC Bq) {n : ℕ} (nrm nrm' : (Fin n → Fin D) → L.K) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : (Fin n → Fin D) → Matrix ι ι ℂ)
    (ker : (Fin (n + n) → Fin D) → L.K),
    (∀ z, IsGram (M z)) ∧
    D ^ e.1.length * Fintype.card ι ≤ r ∧
    (∀ z, nrm z ≠ 0 ↔ M z ≠ 0) ∧
    (∀ a b, keyOf e.1 a = keyOf e.1 b → M a = M b → (nrm' a ≠ 0 ↔ nrm' b ≠ 0)) ∧
    (∀ z, nrm' z ≠ 0 → nrm z ≠ 0) ∧
    ker ∈ family.scaled.functions (n + n) ∧
    (∀ a b, κ (ker (Fin.append a b)) = (M a * M b).trace) ∧
    (∀ a b, nrm a ≠ 0 → nrm b ≠ 0 → keyOf e.1 a = keyOf e.1 b →
      (qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn b) e.2.1 ≠ 0 ↔ (M a * M b).trace ≠ 0)) ∧
    (∀ a, nrm a ≠ 0 →
      (qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn a) e.2.2 ≠ 0 ↔ nrm' a ≠ 0))

/-- **A positive step from the reduced operators of the prefix states** (Lemmas 17.26 and 12.8): reduced operators
`A z = redOpK σ (c z)` of the coefficients of the prefix states on the input interval of the group, a group matrix
depending only on the key, the norm before the step the trace of `A z`, the norm after it the trace of `P A P*`, the
trace kernel `Tr(A_a A_b)` the image of a member of the scaled family, and the Q templates of the step deciding the
kernel and the next norm on the support. -/
theorem qPositiveStep_of_redOp (σ : L.K →+* L.K) (hκσ : ∀ x, κ (σ x) = star (κ x)) (e : QCapStepL m R nA nC Bq)
    {n : ℕ} {ιA ιB ιC ιO : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [Fintype ιO]
    (c : (Fin n → Fin D) → ιA × ιB × ιC → L.K) (Pm : (Fin n → Fin D) → Matrix ιO ιB L.K)
    (hPm : ∀ a b, keyOf e.1 a = keyOf e.1 b → Pm a = Pm b)
    (nrm nrm' : (Fin n → Fin D) → L.K) (hnrm : ∀ z, nrm z = (redOpK σ (c z)).trace)
    (hnrm' : ∀ z, nrm' z = (Pm z * redOpK σ (c z) * ((Pm z).map σ)ᵀ).trace)
    (ker : (Fin (n + n) → Fin D) → L.K) (hker : ker ∈ family.scaled.functions (n + n))
    (hkerA : ∀ a b, ker (Fin.append a b) = (redOpK σ (c a) * redOpK σ (c b)).trace)
    (r : ℕ) (hr : D ^ e.1.length * Fintype.card ιB ≤ r)
    (cmp : ∀ a b, nrm a ≠ 0 → nrm b ≠ 0 → keyOf e.1 a = keyOf e.1 b →
      (qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn b) e.2.1 ≠ 0 ↔
        (redOpK σ (c a) * redOpK σ (c b)).trace ≠ 0))
    (test : ∀ a, nrm a ≠ 0 →
      (qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn a) e.2.2 ≠ 0 ↔ nrm' a ≠ 0)) :
    QPositiveStep codeLetter L par T bq tabP qBitL family κ e nrm nrm' r := by
  classical
  have hne : ∀ x : L.K, κ x ≠ 0 ↔ x ≠ 0 := fun x =>
    ⟨fun h e => h (by rw [e, map_zero]), fun h e => h (κ.injective (by rw [e, map_zero]))⟩
  have hA0 : ∀ z, (redOpK σ (c z)).trace = 0 → redOpK σ (c z) = 0 := fun z h =>
    eq_zero_of_map_eq_zero κ ((map_redOpK_eq_zero_iff σ κ hκσ (c z)).mpr h)
  refine ⟨ιB, inferInstance, inferInstance, fun z => (redOpK σ (c z)).map κ, ker,
    fun z => isGram_map_redOpK σ κ hκσ (c z), hr, ?_, ?_, ?_, hker, ?_, ?_, test⟩
  · intro z
    rw [hnrm z, Ne, Ne, map_redOpK_eq_zero_iff σ κ hκσ]
  · intro a b hk hM
    have hA : redOpK σ (c a) = redOpK σ (c b) := by
      ext u v
      exact κ.injective (congrFun (congrFun hM u) v)
    rw [hnrm' a, hnrm' b, hA, hPm a b hk]
  · intro z h h0
    apply h
    rw [hnrm' z, hA0 z (by rw [← hnrm z]; exact h0), Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  · intro a b
    rw [hkerA, trace_map_mul_map]
  · intro a b ha hb hk
    rw [cmp a b ha hb hk, trace_map_mul_map, hne]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
