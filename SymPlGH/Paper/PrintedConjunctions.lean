module

public import SymPlGH.Paper.PrintedFirstB14Wires
public import SymPlGH.Paper.Section14BaseVectorFormFull
public import SymPlGH.Paper.Section17AtEll
public import SymPlGH.Paper.Section17AtEllLabelled
public import SymPlGH.Paper.Section17AtEllPrinted
public import SymPlGH.Paper.Section17EntriesAtEll
public import SymPlGH.Paper.Section17NumberFieldPrintedStrands
public import SymPlGH.Paper.Section43AnyPeriod

/-!
# Numbered statements printed as one statement with several clauses

Each theorem below is the statement of the paper under its cited name: the conjunction of its clauses,
each proved in its own file.
-/

@[expose] public section

/-- **Lemma 14.20 (the base-vector form).** The printed statement: the conjunction of `SymPlGH.Paper.PrintedFirstB.lemma_14_20_printed_core`, `SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map_full`. -/
theorem SymPlGH.Paper.PrintedFirstB.lemma_14_20_printed :
    (type_of% @SymPlGH.Paper.PrintedFirstB.lemma_14_20_printed_core) ∧
    (type_of% @SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map_full) :=
  ⟨@SymPlGH.Paper.PrintedFirstB.lemma_14_20_printed_core, @SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map_full⟩

/-- **Lemma 17.24 (Family).** The printed statement: the conjunction of `SymPlGH.Paper.Section17AtEll.lemma_17_24_at_period`, `SymPlGH.Paper.Section17AtEll.lemma_17_24_at_period_rowTests`. -/
theorem SymPlGH.Paper.Section17Family.lemma_17_24 :
    (type_of% @SymPlGH.Paper.Section17AtEll.lemma_17_24_at_period) ∧
    (type_of% @SymPlGH.Paper.Section17AtEll.lemma_17_24_at_period_rowTests) :=
  ⟨@SymPlGH.Paper.Section17AtEll.lemma_17_24_at_period, @SymPlGH.Paper.Section17AtEll.lemma_17_24_at_period_rowTests⟩

/-- **Lemma 17.27 (Entries).** The printed statement: the conjunction of `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_27_printed_at_period`, `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_27_printed_at_period_cut`. -/
theorem SymPlGH.Paper.Section17.entries :
    (type_of% @SymPlGH.Paper.Section17AtEllPrinted.lemma_17_27_printed_at_period) ∧
    (type_of% @SymPlGH.Paper.Section17AtEllPrinted.lemma_17_27_printed_at_period_cut) :=
  ⟨@SymPlGH.Paper.Section17AtEllPrinted.lemma_17_27_printed_at_period, @SymPlGH.Paper.Section17AtEllPrinted.lemma_17_27_printed_at_period_cut⟩

/-- **Lemma 17.29 (one number field).** The printed statement: the conjunction of `SymPlGH.Paper.Section17.lemma_17_29_printed_strands_core`, `SymPlGH.Paper.Section17AtEll.lemma_17_29_at_period`. -/
theorem SymPlGH.Paper.Section17.lemma_17_29_printed_strands :
    (type_of% @SymPlGH.Paper.Section17.lemma_17_29_printed_strands_core) ∧
    (type_of% @SymPlGH.Paper.Section17AtEll.lemma_17_29_at_period) :=
  ⟨@SymPlGH.Paper.Section17.lemma_17_29_printed_strands_core, @SymPlGH.Paper.Section17AtEll.lemma_17_29_at_period⟩

/-- **Theorem 43.9 (shapes).** The printed statement: the conjunction of `SymPlGH.Paper.OddMomentSharp.theorem_43_9_atPeriod`, `SymPlGH.Paper.OddMomentSharp.theorem_43_9_ofChoice`. -/
theorem SymPlGH.Paper.OddMomentSharp.theorem_43_9 :
    (type_of% @SymPlGH.Paper.OddMomentSharp.theorem_43_9_atPeriod) ∧
    (type_of% @SymPlGH.Paper.OddMomentSharp.theorem_43_9_ofChoice) :=
  ⟨@SymPlGH.Paper.OddMomentSharp.theorem_43_9_atPeriod, @SymPlGH.Paper.OddMomentSharp.theorem_43_9_ofChoice⟩
