module

public import SymPlGH.Paper.AutomorphismRuns
public import SymPlGH.Paper.NormalForm.TypesBlock

/-!
# The block algorithm decides the normal form, and the criterion of Theorem A is decidable

The facts about runs of the structural reduction hold (`run_facts`). Hence:

* a block has a normal form exactly when some run passes, exactly when every run passes
  (`hasNormalForm_iff_exists_passes`, `hasNormalForm_iff_forall_passes` and their bipartite forms);
* the block algorithm rejects a block exactly when the block has no normal form
  (`ordinary_run_eq_none_iff`, `sorted_run_eq_none_iff`);
* when it succeeds, the sheet it returns has finite raw type exactly when the block has a normal
  form whose Hadamard part has finite type (`ordinary_run_sheet`, `sorted_run_sheet`).

These are the two parts of the structural theorem (`structuralRejection`, `structuralSheet`), so the
decider of `AutomorphismDecide` answers the criterion of Theorem A at every matrix code, with no
complexity hypothesis (`exists_criterionTest`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Decision.Run
  SymPlGH.Structure SymPlGH.Paper.Choices SymPlGH.FiniteType SymPlGH.Decision
open SymPlGH.Paper (NormalForm HasNormalForm HasFiniteTypeNormalForm HasBipartiteNormalForm
  HasFiniteTypeBipartiteNormalForm qbarι)

/-- The facts about runs of the structural reduction. -/
theorem run_facts : RunFacts where
  passes_iff hq hA symm R := SymPlGH.Paper.passes_iff_hasNormalForm hq hA symm R
  m1Pass F _ h := F.m1Pass_of_purification _ h
  frt hq hA symm R pass G ord red w :=
    SymPlGH.Paper.ordinaryFRT_ordinarySheet_iff_hasFiniteTypeNormalForm hq hA symm R
      pass G ord red w
  passes_iffB hl hr hA R := SymPlGH.Paper.run_passes_iff_hasBipartiteNormalForm hl hr hA R
  m1PassB F _ h := F.m1Pass_of_purification _ h
  frtB hl hr hA R pass G red s u :=
    SymPlGH.Paper.sortedFRT_sheet_iff_hasFiniteTypeBipartiteNormalForm hl hr hA R pass G red s u

/-! ### A normal form, some passing run, every passing run -/

/-- **A symmetric zero-free matrix has a normal form exactly when some run of the structural
reduction passes.** -/
theorem hasNormalForm_iff_exists_passes {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q)
    (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) :
    HasNormalForm A ↔ ∃ R : OrdinaryRun (fun x y => qbarι (A x y)), R.Passes :=
  ⟨fun h => ⟨SymPlGH.Paper.convRun hq hA symm, (run_facts.passes_iff hq hA symm _).2 h⟩,
    fun ⟨R, hR⟩ => (run_facts.passes_iff hq hA symm R).1 hR⟩

/-- **A symmetric zero-free matrix has a normal form exactly when every run of the structural
reduction passes.** -/
theorem hasNormalForm_iff_forall_passes {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q)
    (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) :
    HasNormalForm A ↔ ∀ R : OrdinaryRun (fun x y => qbarι (A x y)), R.Passes :=
  ⟨fun h R => (run_facts.passes_iff hq hA symm R).2 h,
    fun h => (run_facts.passes_iff hq hA symm _).1 (h (SymPlGH.Paper.convRun hq hA symm))⟩

/-- **A zero-free rectangular matrix has a bipartite normal form exactly when some run of the
structural reduction passes.** -/
theorem hasBipartiteNormalForm_iff_exists_passes {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l)
    (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0) :
    HasBipartiteNormalForm A ↔ ∃ R : Run (fun x y => qbarι (A x y)), R.Passes :=
  ⟨fun h => ⟨SymPlGH.Paper.convRunB hl hr hA, (run_facts.passes_iffB hl hr hA _).2 h⟩,
    fun ⟨R, hR⟩ => (run_facts.passes_iffB hl hr hA R).1 hR⟩

/-- **A zero-free rectangular matrix has a bipartite normal form exactly when every run of the
structural reduction passes.** -/
theorem hasBipartiteNormalForm_iff_forall_passes {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l)
    (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0) :
    HasBipartiteNormalForm A ↔ ∀ R : Run (fun x y => qbarι (A x y)), R.Passes :=
  ⟨fun h R => (run_facts.passes_iffB hl hr hA R).2 h,
    fun h => (run_facts.passes_iffB hl hr hA _).1 (h (SymPlGH.Paper.convRunB hl hr hA))⟩

/-! ### The block algorithm -/

/-- **The block algorithm rejects an ordinary block exactly when the block has no normal form.** -/
theorem ordinary_run_eq_none_iff {q : ℕ} (b : SheetCode) (Q : Presentation q)
    (hD : Denotes b (.ordinary Q)) (inh : (EdgeProblem.ordinary Q).Inhabited)
    (zf : (EdgeProblem.ordinary Q).ZeroFree) :
    blockAlgorithm.run b = none ↔ ¬ HasNormalForm Q.denotation.table :=
  run_facts.ordinary_run_eq_none_iff b Q hD inh zf

/-- **When the block algorithm succeeds at an ordinary block**, the code it returns denotes a sheet
whose finite raw type is the existence of a normal form whose Hadamard part has finite type. -/
theorem ordinary_run_sheet {q : ℕ} (b : SheetCode) (Q : Presentation q)
    (hD : Denotes b (.ordinary Q)) (inh : (EdgeProblem.ordinary Q).Inhabited)
    (zf : (EdgeProblem.ordinary Q).ZeroFree) (c : SheetCode)
    (hrun : blockAlgorithm.run b = some c) :
    ∃ T : EdgeProblem, Denotes c T ∧ T.IsSheet ∧
      (T.FRT ↔ HasFiniteTypeNormalForm Q.denotation.table) :=
  run_facts.ordinary_run_sheet b Q hD inh zf c hrun

/-- **The block algorithm rejects a rectangular block exactly when the block has no bipartite normal
form.** -/
theorem sorted_run_eq_none_iff {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation)
    (Bk : Fin l → Fin r → Fld.K) (hD : Denotes b (.sorted Fld Bk))
    (inh : (EdgeProblem.sorted Fld Bk).Inhabited) (zf : (EdgeProblem.sorted Fld Bk).ZeroFree) :
    blockAlgorithm.run b = none ↔ ¬ HasBipartiteNormalForm fun x y => Fld.intoQbar (Bk x y) :=
  run_facts.sorted_run_eq_none_iff b Fld Bk hD inh zf

/-- **When the block algorithm succeeds at a rectangular block**, the sheet it returns has finite
raw type exactly when the block has a bipartite normal form whose Hadamard part has finite type. -/
theorem sorted_run_sheet {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation)
    (Bk : Fin l → Fin r → Fld.K) (hD : Denotes b (.sorted Fld Bk))
    (inh : (EdgeProblem.sorted Fld Bk).Inhabited) (zf : (EdgeProblem.sorted Fld Bk).ZeroFree)
    (c : SheetCode) (hrun : blockAlgorithm.run b = some c) :
    ∃ T : EdgeProblem, Denotes c T ∧ T.IsSheet ∧
      (T.FRT ↔ HasFiniteTypeBipartiteNormalForm fun x y => Fld.intoQbar (Bk x y)) :=
  run_facts.sorted_run_sheet b Fld Bk hD inh zf c hrun

/-! ### The structural theorem and the decider -/

/-- **The structural theorem, rejections.** -/
theorem structuralRejection : StructuralRejection := run_facts.structuralRejection

/-- **The structural theorem, outputs.** -/
theorem structuralSheet : StructuralSheet := run_facts.structuralSheet

/-- **The criterion of Theorem A is decidable**: one total computable function on matrix codes
accepts exactly the presentations whose matrix satisfies the criterion, every block an isolated
colour or with a normal form whose Hadamard part has finite type. No complexity hypothesis enters.
-/
theorem exists_criterionTest :
    ∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q), test (matrixCode P) = true ↔ SymPlGH.Paper.CriterionHolds P :=
  run_facts.exists_criterionTest

end SymPlGH.Paper
