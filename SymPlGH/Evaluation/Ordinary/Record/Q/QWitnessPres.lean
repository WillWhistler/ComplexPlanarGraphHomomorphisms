module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLastStep

/-!
# The cap rule facts of a type Q record from preserved supports

Lemma 17.26, with Lemma 12.8 (including the cap rule).

The class union hypotheses of a positive step use the norms before and after the step only through the preservation of
their supports by the common Mal'tsev operation of the family. So the chain of norms of the prefix witness may start at
the unit and end at the record itself, whose support is preserved since it is zero or a member of the scaled family:

* `classUnion_of_qPositiveStep_pres`, `qWitnessFacts_of_pres`: the class union hypotheses and the field
  `witness_facts` of `CapWitnessData` from positive steps between norms with preserved supports;
* `preserves_of_member`: a function that is zero or a member of the scaled family has a preserved support;
* `qPositiveStep_congr_next`: a positive step only sees the support of the next norm;
* `qPositiveStep_unit`: the step from the unit (Lemma 12.8), with the matrix `1` on one
  coordinate, when the next norm is decided by the key and the comparison template never vanishes.
-/

@[expose] public section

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

/-- **A positive step satisfies the class union hypotheses** of the cap rule for the common Mal'tsev operation of the
family, when that operation preserves the supports of both norms. -/
theorem classUnion_of_qPositiveStep_pres (e : QCapStepL m R nA nC Bq) {n : ℕ} (nrm nrm' : (Fin n → Fin D) → L.K)
    (r : ℕ) (positive : 0 < r)
    (hstep : QPositiveStep codeLetter L par T bq tabP qBitL family κ e nrm nrm' r)
    (hp : PreservesRelation (Ribbon.commonOp L family hfin) fun z => nrm z ≠ 0)
    (hp' : PreservesRelation (Ribbon.commonOp L family hfin) fun z => nrm' z ≠ 0) :
    ∃ cls : (Fin n → Fin D) → Fin r,
      ClassUnionHypotheses (qCapStepLBits m R nA nC bq) (qStepSameL codeLetter L par T bq tabP qBitL)
        (qStepKeepL codeLetter L par T bq tabP qBitL) r (Ribbon.commonOp L family hfin) e
        (fun z => nrm z ≠ 0) cls (fun z => nrm' z ≠ 0) := by
  classical
  obtain ⟨ι, _, _, M, ker, pos, card, hsupp, passM, mono, hker, hkerM, cmp, test⟩ := hstep
  have spec := Ribbon.commonOp_spec L family hfin
  have R1 : OneNonzeroValue fun a b => (M a * M b).trace :=
    oneNonzeroValue_of_mem family hfin κ M pos ker hker hkerM
  have hunion : PreservesRelation (Ribbon.commonOp L family hfin)
      (fun z : Fin n → Fin D => nrm z ≠ 0 ∧ nrm' z ≠ 0) := by
    have e' : (fun z : Fin n → Fin D => nrm z ≠ 0 ∧ nrm' z ≠ 0) = fun z => nrm' z ≠ 0 :=
      funext fun z => propext ⟨fun h => h.2, fun h => ⟨mono z h, h⟩⟩
    rw [e']
    exact hp'
  exact classUnion_of_prefixStep (qCapStepLBits m R nA nC bq)
    (qStepSameL codeLetter L par T bq tabP qBitL) (qStepKeepL codeLetter L par T bq tabP qBitL) r
    (Ribbon.commonOp L family hfin) e (support := fun z => nrm z ≠ 0) (pass := fun z => nrm' z ≠ 0)
    M (keyOf e.1) pos R1 hsupp (fun a b _ _ hk hm => passM a b hk hm)
    (by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne D))
        (length_keyPosAt_le e.1 n))) card)
    positive spec.1 hp hunion (keyOf_labelCongruence e.1 _ _)
    (labelCongruence_of_mem (P := L.toMatrixValuePresentation D) κ (Ribbon.commonOp L family hfin) M pos R1 ker
      (spec.2 _ ker hker) hkerM _ hsupp)
    (fun a b ha hb => by
      rw [qStepSameL_run codeLetter L par T bq tabP qBitL e, ← keyOf_eq_iff]
      exact and_congr_right (cmp a b ha hb))
    (fun a ha => by rw [qStepKeepL_run codeLetter L par T bq tabP qBitL e]; exact test a ha)

/-- **The cap rule facts of a Q record from preserved supports** (the field `witness_facts` of `CapWitnessData`):
norms whose supports the common Mal'tsev operation preserves, the first vanishing exactly off a relation framed by the
start frame and the last exactly off the support of the record, with a positive step between consecutive norms at
every printed step. -/
theorem qWitnessFacts_of_pres {n : ℕ} (start : RecordFrameCode D)
    (steps : List (QCapStepL m R nA nC Bq)) (record : (Fin n → Fin D) → L.K) (r : ℕ) (positive : 0 < r)
    (nrm : ℕ → (Fin n → Fin D) → L.K)
    (hpres : ∀ j ≤ steps.length, PreservesRelation (Ribbon.commonOp L family hfin) fun z => nrm j z ≠ 0)
    (hstep : ∀ j (h : j < steps.length),
      QPositiveStep codeLetter L par T bq tabP qBitL family κ steps[j] (nrm j) (nrm (j + 1)) r)
    (hstart : RecordFrameFor (fun z => nrm 0 z ≠ 0) start) (hend : ∀ z, nrm steps.length z ≠ 0 ↔ record z ≠ 0) :
    ∃ (support : ℕ → (Fin n → Fin D) → Prop) (cls : ℕ → (Fin n → Fin D) → Fin r)
      (pass : ℕ → (Fin n → Fin D) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < steps.length), ClassUnionHypotheses (qCapStepLBits m R nA nC bq)
        (qStepSameL codeLetter L par T bq tabP qBitL) (qStepKeepL codeLetter L par T bq tabP qBitL) r
        (Ribbon.commonOp L family hfin) steps[j] (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) start ∧
      support steps.length = fun z => record z ≠ 0 := by
  classical
  set N := steps.length with hN
  have hfacts : ∀ j (h : j < N), ∃ cls : (Fin n → Fin D) → Fin r,
      ClassUnionHypotheses (qCapStepLBits m R nA nC bq) (qStepSameL codeLetter L par T bq tabP qBitL)
        (qStepKeepL codeLetter L par T bq tabP qBitL) r (Ribbon.commonOp L family hfin) steps[j]
        (fun z => nrm j z ≠ 0) cls (fun z => nrm (j + 1) z ≠ 0) :=
    fun j h => classUnion_of_qPositiveStep_pres codeLetter L par T bq tabP qBitL family hfin κ steps[j] (nrm j)
      (nrm (j + 1)) r positive (hstep j h) (hpres j h.le) (hpres (j + 1) h)
  refine ⟨fun j z => nrm (min j N) z ≠ 0,
    fun j => if h : j < N then Classical.choose (hfacts j h) else fun _ => ⟨0, positive⟩,
    fun j z => if j < N then nrm (j + 1) z ≠ 0 else True, ?_, ?_, ?_, ?_⟩
  · intro j
    funext z
    beta_reduce
    by_cases h : j < N
    · obtain ⟨ι, _, _, M, ker, -, -, -, -, mono, -⟩ := hstep j h
      rw [Nat.min_eq_left (show j + 1 ≤ N by omega), Nat.min_eq_left h.le]
      simp only [h, ↓reduceIte]
      exact propext ⟨fun h' => ⟨mono z h', h'⟩, fun h' => h'.2⟩
    · rw [Nat.min_eq_right (show N ≤ j + 1 by omega), Nat.min_eq_right (show N ≤ j by omega)]
      simp only [h, ↓reduceIte, and_true]
  · intro j h
    have e1 : (fun z => nrm (min j N) z ≠ 0) = fun z => nrm j z ≠ 0 := by rw [Nat.min_eq_left h.le]
    simp only [e1, show j < N from h, ↓reduceDIte]
    exact Classical.choose_spec (hfacts j h)
  · simpa using hstart
  · funext z
    beta_reduce
    rw [← hN, Nat.min_self]
    exact propext (hend z)

/-- **A function that is zero or a member of the scaled family has a support preserved** by the common Mal'tsev
operation of the family. -/
theorem preserves_of_member {n : ℕ} (f : (Fin n → Fin D) → L.K) (hf : f = 0 ∨ f ∈ family.scaled.functions n) :
    PreservesRelation (Ribbon.commonOp L family hfin) fun z => f z ≠ 0 := by
  rcases hf with rfl | hf
  · intro a _ _ ha
    exact absurd rfl ha
  · exact (Ribbon.commonOp_spec L family hfin).2 n f hf

/-- **A positive step only sees the support of the next norm.** -/
theorem qPositiveStep_congr_next (e : QCapStepL m R nA nC Bq) {n : ℕ} (nrm nrm' nrm'' : (Fin n → Fin D) → L.K)
    (r : ℕ) (hn : ∀ z, nrm' z ≠ 0 ↔ nrm'' z ≠ 0)
    (h : QPositiveStep codeLetter L par T bq tabP qBitL family κ e nrm nrm' r) :
    QPositiveStep codeLetter L par T bq tabP qBitL family κ e nrm nrm'' r := by
  obtain ⟨ι, i1, i2, M, ker, pos, card, hsupp, passM, mono, hker, hkerM, cmp, test⟩ := h
  exact ⟨ι, i1, i2, M, ker, pos, card, hsupp, fun a b hk hm => (hn a).symm.trans ((passM a b hk hm).trans (hn b)),
    fun z h' => mono z ((hn z).mpr h'), hker, hkerM, cmp, fun a ha => (test a ha).trans (hn a)⟩

/-- **The step from the unit is a positive step** (Lemmas 17.26 and 12.8): the
matrix `1` on one coordinate, when the next norm is decided by the key of the step, the comparison template never
vanishes and the test template decides the next norm. -/
theorem qPositiveStep_unit (e : QCapStepL m R nA nC Bq) {n : ℕ} (nrm' : (Fin n → Fin D) → L.K) (r : ℕ)
    (hr : D ^ e.1.length ≤ r) (hpass : ∀ a b, keyOf e.1 a = keyOf e.1 b → (nrm' a ≠ 0 ↔ nrm' b ≠ 0))
    (cmp : ∀ a b : Fin n → Fin D, qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn b) e.2.1 ≠ 0)
    (test : ∀ a : Fin n → Fin D,
      qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn a) e.2.2 ≠ 0 ↔ nrm' a ≠ 0) :
    QPositiveStep codeLetter L par T bq tabP qBitL family κ e (fun _ => 1) nrm' r := by
  have hone : IsGram (1 : Matrix Unit Unit ℂ) :=
    ⟨1, Matrix.of fun _ _ => 1, by
      ext u v
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => 1, fun _ => hone, by simpa using hr,
    fun _ => ⟨fun _ => one_ne_zero, fun _ => one_ne_zero⟩, fun a b hk _ => hpass a b hk, fun _ _ => one_ne_zero,
    family.scaled.one _, fun _ _ => by simp, fun a b _ _ _ => ⟨fun _ => by simp, fun _ => cmp a b⟩,
    fun a _ => test a⟩

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
