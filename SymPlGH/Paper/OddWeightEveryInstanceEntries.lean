module

public import SymPlGH.Paper.OddWeightEveryInstanceParts

/-!
# The entries of the table of every instance (Section 15, Lemma 15.24)

* `entryProgram`, `entryProgram_run` (**Lemma 15.24, for every instance**): a polynomial-time
  procedure returns, for every instance `x` and every complete labelling `z`, the entry `F(z)` of the
  table of `x` (`everyInstanceTable`). For an admitted instance it is the entry program of the odd
  record evaluation; for an instance with a vertex at which the product of the weights vanishes it
  is zero; for any other instance the labelling is split into the blocks of the components, and the
  entries of the tables of the components are multiplied.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open scoped BigOperators Classical

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

abbrev OddWeightEveryInstanceEntries.LB := listBitEncoding (finBitEncoding E.d)
open OddWeightEveryInstanceEntries

/-- The bits of a query of an entry: an instance and a list of labels. -/
abbrev queryBits : BitEncoding (Instance E × List (Fin E.d)) := recordEntryQueryBits (instanceBits E)

theorem zip_ofFn {α β : Type} {m : ℕ} (f : Fin m → α) (g : Fin m → β) :
    List.zip (List.ofFn f) (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- The product of the entries of the components, the labelling split into their blocks. -/
def productEntryProgram :
    Program (Instance E × List (Fin E.d)) E.L.K (queryBits E) (fieldBits E.L) :=
  let parts := (partsProgram E).comp (projectFirst (instanceBits E) (LB E))
  let arities := (mapFramedList (partArityProgram E)).comp parts
  let chunks := (splitLengthsFramedList (finBitEncoding E.d)).comp
    (arities.fanout (projectSecond (instanceBits E) (LB E)))
  let pairs := (zipFramedListsWithDefault (partBits E) (LB E) []).comp (parts.fanout chunks)
  let values := (mapFramedList (partEntryProgram E)).comp pairs
  E.L.toValueCodecPresentation.fieldListProduct.comp values

theorem productEntryProgram_run (x : Instance E)
    (z : Fin (∑ i, (componentData E (component E x i)).1) → Fin E.d) :
    (productEntryProgram E).run (x, List.ofFn z) =
      ∏ i, (componentData E (component E x i)).2.1 (block E x z i) := by
  have hparts := partsProgram_exact E x
  have harity : (List.ofFn (numberedPart E x)).map (partArityProgram E).run =
      List.ofFn fun i => (componentData E (component E x i)).1 := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact partArityProgram_run E (numberedPart E x i)
  have hchunks := splitLengths_ofFn_blocks (n := fun i => (componentData E (component E x i)).1) z
  change E.L.toValueCodecPresentation.fieldListProduct.run
    (((zipFramedListsWithDefault (partBits E) (LB E) []).run ((partsProgram E).run x,
      (((partsProgram E).run x).map (partArityProgram E).run).splitLengths (List.ofFn z))).map
        (partEntryProgram E).run) = _
  rw [hparts, harity, hchunks, zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp),
    zip_ofFn]
  refine (SymPlGH.Statement.Presentation.fieldListProduct_run (P := E.L.toValueCodecPresentation) _).trans ?_
  erw [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact partEntryProgram_run E (numberedPart E x i) (block E x z i)

/-- The tag of a query: the instance is admitted, or not. -/
def queryTag :=
  checkerboardTaggedProgram (Program.identity (queryBits E))
    ((admittedTest E).comp (projectFirst (instanceBits E) (LB E)))
    (fun q : Instance E × List (Fin E.d) => IsAdmitted E q.1) (fun q => ¬ IsAdmitted E q.1)
    (fun q => admittedTest_run E q.1) (fun _ => Classical.em _)

/-- The entry of an instance that is not admitted: zero at a zero state, and otherwise the product
over the components. -/
def notAdmittedEntryProgram :
    Program {q : Instance E × List (Fin E.d) // ¬ IsAdmitted E q.1} E.L.K
      (BitEncoding.restrict (queryBits E) (fun q => ¬ IsAdmitted E q.1)) (fieldBits E.L) :=
  let Q := BitEncoding.restrict (queryBits E) (fun q => ¬ IsAdmitted E q.1)
  let view : Program {q : Instance E × List (Fin E.d) // ¬ IsAdmitted E q.1}
      (Instance E × List (Fin E.d)) Q (queryBits E) := Program.eraseSubtype _ _
  let tag := checkerboardTaggedProgram (Program.identity Q)
    ((zeroStateProgram E).comp ((projectFirst (instanceBits E) (LB E)).comp view))
    (fun q => q.val.1.val.HasZeroMarkState) (fun q => ¬ q.val.1.val.HasZeroMarkState)
    (fun q => zeroStateProgram_run E q.val.1) (fun _ => Classical.em _)
  (twoWaySumProgram (constant _ (fieldBits E.L) 0) ((productEntryProgram E).comp view.restrictInput)).comp tag

/-- The program of the entries of the table of every instance. -/
def entryProgram : Program (Instance E × List (Fin E.d)) E.L.K (queryBits E) (fieldBits E.L) :=
  (twoWaySumProgram (E.entry.comp (contextQueryProgram E (LB E))) (notAdmittedEntryProgram E)).comp
    (queryTag E)

/-- **Lemma 15.24 (Entries), for every instance**: the program returns, for every instance `x` and
every complete labelling `z`, the entry `F(z)` of the table of `x`. -/
theorem entryProgram_run (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d) :
    (entryProgram E).run (x, List.ofFn z) = everyInstanceTable E x z := by
  revert z
  unfold everyInstanceTable everyInstanceArity
  by_cases h : IsAdmitted E x
  · rw [everyInstanceTable_of_admitted E x h]
    intro z
    have tag := checkerboardTaggedProgram_run_inl (Program.identity (queryBits E))
      ((admittedTest E).comp (projectFirst (instanceBits E) (LB E)))
      (fun q : Instance E × List (Fin E.d) => IsAdmitted E q.1) (fun q => ¬ IsAdmitted E q.1)
      (fun q => admittedTest_run E q.1) (fun _ => Classical.em _) (x, List.ofFn z)
      ((admittedTest_run E x).mpr h)
    change (twoWaySumProgram _ _).run ((queryTag E).run _) = _
    erw [tag, twoWaySumProgram_run_inl]
    exact E.entry_eq (admittedContext E x h) z
  · rw [everyInstanceTable_of_not_admitted E x h]
    intro z
    have tag := checkerboardTaggedProgram_run_inr (Program.identity (queryBits E))
      ((admittedTest E).comp (projectFirst (instanceBits E) (LB E)))
      (fun q : Instance E × List (Fin E.d) => IsAdmitted E q.1) (fun q => ¬ IsAdmitted E q.1)
      (fun q => admittedTest_run E q.1) (fun _ => Classical.em _) (x, List.ofFn z)
      (fun yes => h ((admittedTest_run E x).mp yes))
    change (twoWaySumProgram _ _).run ((queryTag E).run _) = _
    erw [tag, twoWaySumProgram_run_inr]
    let Q := BitEncoding.restrict (queryBits E) (fun q => ¬ IsAdmitted E q.1)
    let q : {q : Instance E × List (Fin E.d) // ¬ IsAdmitted E q.1} := ⟨(x, List.ofFn z), h⟩
    let view : Program {q : Instance E × List (Fin E.d) // ¬ IsAdmitted E q.1}
        (Instance E × List (Fin E.d)) Q (queryBits E) := Program.eraseSubtype _ _
    by_cases hz : x.val.HasZeroMarkState
    · have tag2 := checkerboardTaggedProgram_run_inl (Program.identity Q)
        ((zeroStateProgram E).comp ((projectFirst (instanceBits E) (LB E)).comp view))
        (fun q => q.val.1.val.HasZeroMarkState) (fun q => ¬ q.val.1.val.HasZeroMarkState)
        (fun q => zeroStateProgram_run E q.val.1) (fun _ => Classical.em _) q
        ((zeroStateProgram_run E x).mpr hz)
      change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
      erw [tag2, twoWaySumProgram_run_inl]
      simp only [productData, hz, ite_true]
      rfl
    · have tag2 := checkerboardTaggedProgram_run_inr (Program.identity Q)
        ((zeroStateProgram E).comp ((projectFirst (instanceBits E) (LB E)).comp view))
        (fun q => q.val.1.val.HasZeroMarkState) (fun q => ¬ q.val.1.val.HasZeroMarkState)
        (fun q => zeroStateProgram_run E q.val.1) (fun _ => Classical.em _) q
        (fun yes => hz ((zeroStateProgram_run E x).mp yes))
      change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
      erw [tag2, twoWaySumProgram_run_inr]
      simp only [productData, hz, ite_false]
      exact productEntryProgram_run E x z

/-- **Lemma 15.24 (Entries), for every instance**, as a statement of polynomial time: the map from
an instance and a complete labelling to the entry of its table is computed in polynomial time on
the queries of complete labellings. -/
theorem entries_polytime_core :
    ∃ program : Program (Instance E × List (Fin E.d)) E.L.K (queryBits E) (fieldBits E.L),
      ∀ x (z : Fin (everyInstanceArity E x) → Fin E.d),
        program.run (x, List.ofFn z) = everyInstanceTable E x z :=
  ⟨entryProgram E, entryProgram_run E⟩

end SymPlGH.Paper.OddWeightEveryInstance
