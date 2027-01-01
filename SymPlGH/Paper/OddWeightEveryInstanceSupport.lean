module

public import SymPlGH.Paper.OddWeightEveryInstanceEntries
public import SymPlGH.Paper.OddWeightEveryInstanceSupportProduct
public import SymPlGH.Paper.OddWeightEveryInstanceRowsProgram
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram

/-!
# A witness set of the support of the table of every instance (Section 15, Lemma 15.23)

* `witnessProgram`, `witnessProgram_sound` (**Lemma 15.23, for every instance**): a polynomial-time
  program returns, for every instance, a witness set of the support of its table (`everyInstanceTable`)
  with its labels expanded on the letters (the block record of the table). For an admitted instance
  it is the witness of the odd record evaluation. For any other instance it is formed from the
  witnesses of the components (`isSupportWitness_prod`): the markers concatenated and the product
  rows (`productRows`); with no rows when the product of the weights vanishes at some vertex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Core
open scoped BigOperators Classical

/-! ## Tables without labels -/

/-- A support witness of a table without labels: no markers, and the empty row exactly when the
one entry is not zero. -/
theorem isSupportWitness_nullary {L : ExactFieldPresentation} {d D : ℕ} (s : Fin 0 → ℕ)
    (β : ∀ j, Fin D → Option (Fin (s j) → Fin d)) (c : L.K) :
    IsSupportWitness L (blockRecord s β (fun _ => c)) ([], if c = 0 then [] else [[]]) := by
  have h0 : (∑ j, s j) = 0 := by simp
  have hval : ∀ t : Fin (∑ j, s j) → Fin d, blockRecord s β (fun _ => c) t = c := by
    intro t
    unfold blockRecord
    rw [dite_eq_left ⟨Fin.elim0, fun j => j.elim0⟩]
  have hnil : ∀ t : Fin (∑ j, s j) → Fin d, List.ofFn t = [] := fun t =>
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, h0])
  refine ⟨by simp, fun row hrow => ?_, ?_⟩
  · by_cases hc : c = 0
    · simp [hc] at hrow
    · simp only [hc, ite_false, List.mem_singleton] at hrow
      rw [hrow, h0]; rfl
  · by_cases hc : c = 0
    · refine ⟨fun t ht => by simp [hc] at ht, fun t ht => absurd (by rw [hval t]; exact hc) ht,
        fun i => absurd i.isLt (by omega)⟩
    · refine ⟨fun t _ => by rw [hval t]; exact hc, fun t _ => ⟨t, by simp [hc, hnil t]⟩,
        fun i => absurd i.isLt (by omega)⟩

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

abbrev OddWeightEveryInstanceSupport.WB := physicalTypeSearchSourceEncoding E.q
open OddWeightEveryInstanceSupport

/-! ## The witness of a component -/

/-- The value of a component that is not admitted. -/
def notAdmittedPartValue :
    Program {y : Part E // ¬ IsAdmitted E y.val} E.L.K
      (BitEncoding.restrict (partBits E) (fun y => ¬ IsAdmitted E y.val)) (fieldBits E.L) :=
  let pair : Program {y : Part E // ¬ IsAdmitted E y.val} (Part E × Unit)
      (BitEncoding.restrict (partBits E) (fun y => ¬ IsAdmitted E y.val))
      (prodBitEncoding (partBits E) unitBitEncoding) :=
    (Program.eraseSubtype _ _).fanout (constant _ unitBitEncoding ())
  (notAdmittedValueProgram E unitBitEncoding).comp
    (pair.certifyOutput (predicate := fun q => ¬ IsAdmitted E q.1.val) (fun y => y.property))

theorem notAdmittedPartValue_run (y : {y : Part E // ¬ IsAdmitted E y.val}) :
    (notAdmittedPartValue E).run y = instanceValue E y.val.val :=
  notAdmittedValueProgram_run E unitBitEncoding _

/-- The witness of a component that is not admitted. -/
def notAdmittedPartWitness :
    Program {y : Part E // ¬ IsAdmitted E y.val} (List Unit × List (List (Fin E.q)))
      (BitEncoding.restrict (partBits E) (fun y => ¬ IsAdmitted E y.val)) (WB E) :=
  let C := E.L.toValueCodecPresentation
  let nonzero := equal.comp ((C.fieldNonzeroFlagProgram.comp (notAdmittedPartValue E)).fanout
    (constant _ natBitEncoding 1))
  let rows := (selectByBool (listBitEncoding (listBitEncoding (finBitEncoding E.q)))).comp
    (nonzero.fanout ((constant _ _ [[]]).fanout (constant _ _ [])))
  (constant _ (listBitEncoding unitBitEncoding) []).fanout rows

theorem notAdmittedPartWitness_run (y : {y : Part E // ¬ IsAdmitted E y.val}) :
    (notAdmittedPartWitness E).run y =
      ([], if instanceValue E y.val.val = 0 then [] else [[]]) := by
  change (([] : List Unit), if decide (E.L.toValueCodecPresentation.fieldNonzeroFlagProgram.run
    ((notAdmittedPartValue E).run y) = 1) then [[]] else []) = _
  rw [notAdmittedPartValue_run]
  have hf := SymPlGH.Statement.Presentation.fieldNonzeroFlagProgram_run (P := E.L.toValueCodecPresentation)
    (instanceValue E y.val.val)
  erw [hf]
  by_cases h : instanceValue E y.val.val = 0
  · simp [h]
    rfl
  · simp [h]
    exact h

/-- The witness of a component. -/
def partWitnessProgram : Program (Part E) (List Unit × List (List (Fin E.q))) (partBits E) (WB E) :=
  (twoWaySumProgram (E.witness.comp (partContextProgram E)) (notAdmittedPartWitness E)).comp (partTag E)

/-- The witness of a component is a witness set of the support of its table. -/
theorem partWitnessProgram_sound (y : Part E) :
    IsSupportWitness E.L (blockRecord (fun j => E.width ((componentData E y.val).2.2 j))
      (fun j => E.decode ((componentData E y.val).2.2 j)) (componentData E y.val).2.1)
      ((partWitnessProgram E).run y) := by
  by_cases h : IsAdmitted E y.val
  · have hr : (partWitnessProgram E).run y = E.witness.run (admittedContext E y.val h) := by
      change (twoWaySumProgram _ _).run ((partTag E).run y) = _
      rw [partTag_inl E y h, twoWaySumProgram_run_inl]
      rfl
    rw [hr, componentData_of_admitted E y.val h]
    exact E.witness_sound _
  · have hr : (partWitnessProgram E).run y =
        ([], if instanceValue E y.val = 0 then [] else [[]]) := by
      change (twoWaySumProgram _ _).run ((partTag E).run y) = _
      rw [partTag_inr E y h, twoWaySumProgram_run_inr, notAdmittedPartWitness_run]
    rw [hr, componentData_of_not_admitted E y.val h]
    exact isSupportWitness_nullary _ _ _

/-! ## The witness of every instance -/

/-- The witness of an instance that is not admitted, from the witnesses of its components. -/
def notAdmittedWitnessProgram :
    Program {x : Instance E // ¬ IsAdmitted E x} (List Unit × List (List (Fin E.q)))
      (BitEncoding.restrict (instanceBits E) (fun x => ¬ IsAdmitted E x)) (WB E) :=
  let RB := listBitEncoding (listBitEncoding (finBitEncoding E.q))
  let view : Program {x : Instance E // ¬ IsAdmitted E x} (Instance E) _ (instanceBits E) :=
    Program.eraseSubtype _ _
  let ws := (mapFramedList (partWitnessProgram E)).comp ((partsProgram E).comp view)
  let markers := (flattenFramedList unitBitEncoding).comp
    ((mapFramedList (projectFirst (listBitEncoding unitBitEncoding) RB)).comp ws)
  let rows := (productRowsProgram (finBitEncoding E.q)).comp
    ((mapFramedList (projectSecond (listBitEncoding unitBitEncoding) RB)).comp ws)
  let dead := (zeroStateProgram E).comp view
  let finalRows := (selectByBool RB).comp (dead.fanout ((constant _ RB []).fanout rows))
  markers.fanout finalRows

theorem notAdmittedWitnessProgram_run (x : {x : Instance E // ¬ IsAdmitted E x}) :
    (notAdmittedWitnessProgram E).run x =
      ((List.ofFn fun i => ((partWitnessProgram E).run (numberedPart E x.val i)).1).flatten,
        if x.val.val.HasZeroMarkState then []
        else productRows (fun i => ((partWitnessProgram E).run (numberedPart E x.val i)).2)) := by
  simp only [notAdmittedWitnessProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    flattenFramedList_run, selectByBool_run, constant_run, Program.eraseSubtype_run]
  rw [partsProgram_exact, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  erw [productRowsProgram_run]
  by_cases hz : x.val.val.HasZeroMarkState
  · rw [ite_eq_left ((zeroStateProgram_run E x.val).mpr hz), ite_eq_left hz]
    rfl
  · have hz' : (zeroStateProgram E).run x.val = false := by
      by_contra hne; exact hz ((zeroStateProgram_run E x.val).mp (by simpa using hne))
    rw [hz', ite_eq_right hz]
    rfl

/-- The program of the witness sets of the supports of the tables of all instances. -/
def witnessProgram :
    Program (Instance E) (List Unit × List (List (Fin E.q))) (instanceBits E) (WB E) :=
  (twoWaySumProgram (E.witness.comp (contextProgram E)) (notAdmittedWitnessProgram E)).comp
    (checkerboardTaggedProgram (Program.identity (instanceBits E)) (admittedTest E)
      (IsAdmitted E) (fun x => ¬ IsAdmitted E x) (admittedTest_run E) (fun _ => Classical.em _))

/-- **Lemma 15.23 (Support), for every instance**: the program returns a witness set of the support
of the table of the instance, with its labels expanded on the letters. -/
theorem witnessProgram_sound (x : Instance E) :
    IsSupportWitness E.L (blockRecord (fun k => E.width (everyInstanceKind E x k))
      (fun k => E.decode (everyInstanceKind E x k)) (everyInstanceTable E x)) ((witnessProgram E).run x) := by
  unfold everyInstanceTable everyInstanceKind everyInstanceArity
  by_cases h : IsAdmitted E x
  · have hr : (witnessProgram E).run x = E.witness.run (admittedContext E x h) := by
      change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
      erw [checkerboardTaggedProgram_run_inl _ _ _ _ _ _ x ((admittedTest_run E x).mpr h),
        twoWaySumProgram_run_inl]
    rw [hr, everyInstanceTable_of_admitted E x h]
    exact E.witness_sound _
  · rw [everyInstanceTable_of_not_admitted E x h]
    let wit : Fin x.val.graph.completionComponentParts.length → List Unit × List (List (Fin E.q)) :=
      fun i => (partWitnessProgram E).run (numberedPart E x i)
    have hr : (witnessProgram E).run x = ((List.ofFn fun i => (wit i).1).flatten,
        if x.val.HasZeroMarkState then [] else productRows (fun i => (wit i).2)) := by
      change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
      erw [checkerboardTaggedProgram_run_inr _ _ _ _ _ _ x (fun yes => h ((admittedTest_run E x).mp yes)),
        twoWaySumProgram_run_inr]
      exact notAdmittedWitnessProgram_run E ⟨x, h⟩
    rw [hr]
    let n : Fin x.val.graph.completionComponentParts.length → ℕ :=
      fun i => (componentData E (component E x i)).1
    let κ : Fin (∑ i, n i) → Fin E.kinds := (productData E x).2.2
    let F : ∀ i, (Fin (n i) → Fin E.d) → E.L.K := fun i => (componentData E (component E x i)).2.1
    have hk : ∀ i (j : Fin (n i)), κ (finSigmaFinEquiv ⟨i, j⟩) = (componentData E (component E x i)).2.2 j := by
      intro i j
      change (componentData E (component E x (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1)).2.2
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = _
      rw [Equiv.symm_apply_apply]
    have hwit : ∀ i, IsSupportWitness E.L
        (blockRecord (innerW n (fun k => E.width (κ k)) i)
          (fun j => E.decode (κ (finSigmaFinEquiv ⟨i, j⟩))) (F i)) (wit i) := by
      intro i
      have e : (fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) = fun j => (componentData E (component E x i)).2.2 j :=
        funext (hk i)
      have := partWitnessProgram_sound E (numberedPart E x i)
      show IsSupportWitness E.L (blockRecord (fun j => E.width ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j))
        (fun j => E.decode ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j)) (F i)) (wit i)
      rw [e]
      exact this
    have hprod := isSupportWitness_prod n (fun k => E.width (κ k)) (fun k => E.decode (κ k))
      (fun k => E.decode_injective (κ k)) F wit hwit
    by_cases hz : x.val.HasZeroMarkState
    · rw [ite_eq_left hz]
      have e : (productData E x).2.1 = fun _ => 0 := by
        funext z; exact ite_eq_left hz
      change IsSupportWitness E.L (blockRecord (fun k => E.width (κ k)) (fun k => E.decode (κ k))
        (productData E x).2.1) _
      rw [e]
      refine ⟨hprod.arity, fun row hrow => by simp at hrow, ⟨fun t ht => by simp at ht,
        fun t ht => absurd ?_ ht, fun i first _ hf => absurd ?_ hf⟩⟩
      · unfold blockRecord; split_ifs <;> rfl
      · unfold blockRecord; split_ifs <;> rfl
    · rw [ite_eq_right hz]
      have e : (productData E x).2.1 = fun z => ∏ i, F i (fun j => z (finSigmaFinEquiv ⟨i, j⟩)) := by
        funext z; exact ite_eq_right hz
      change IsSupportWitness E.L (blockRecord (fun k => E.width (κ k)) (fun k => E.decode (κ k))
        (productData E x).2.1) _
      rw [e]
      exact hprod

/-- **Lemma 15.23 (Support), for every instance**, as an existence statement: a polynomial-time
program returns a witness set of the support of the table of every instance, with its labels
expanded on the letters. -/
theorem support_polytime_core :
    ∃ program : Program (Instance E) (List Unit × List (List (Fin E.q))) (instanceBits E) (WB E),
      ∀ x, IsSupportWitness E.L (blockRecord (fun k => E.width (everyInstanceKind E x k))
        (fun k => E.decode (everyInstanceKind E x k)) (everyInstanceTable E x)) (program.run x) :=
  ⟨witnessProgram E, witnessProgram_sound E⟩

end SymPlGH.Paper.OddWeightEveryInstance
