module

public import SymPlGH.Paper.Execution.Theorem
public import SymPlGH.Paper.Choices.ExecutionOrder
public import SymPlGH.Paper.NormalForm.HardnessBipartiteConverse
public import SymPlGH.Paper.NormalForm.HardnessMap

/-!
# Executions agree with the other models of the procedure; blocks over the algebraic numbers

An execution of the procedure (`Execution`, `SymmetricExecution`) rejects exactly when the block
has no normal form. So it agrees with the other models of the procedure and its choices:

* **the steps on the block** (`Labelling` with `ClassPass`, `QuotientSpec`, Steps 8 and 9): an
  execution rejects exactly when no labelling found by Steps 1 to 7 passes Steps 8 and 9
  (`Execution.rejects_iff_not_steps`, `SymmetricExecution.rejects_iff_not_steps`); the labelling
  returned by an execution is a labelling of the steps that passes (`Execution.steps_of_result`);
* **the search through a list of tried labellings** (`Trial`, `SymmetricTrial`): an execution
  rejects exactly when the search through any nonempty list rejects
  (`Execution.rejects_iff_firstPassing`, `SymmetricExecution.rejects_iff_firstPassing`);
* **the runs of the structural reduction** (`Run`, `OrdinaryRun`: a purification and a lift),
  for a block over the algebraic numbers read in `ℂ`: an execution rejects exactly when a run
  does not pass (`Execution.rejects_iff_not_run_passes`,
  `SymmetricExecution.rejects_iff_not_run_passes`).

For a block over the algebraic numbers, a normal form of its image in `ℂ` is a normal form of the
block (`hasBipartiteNormalForm_qbar_iff`, `hasNormalForm_qbar_iff`), so an execution on the image
rejects exactly when the block has no normal form, and the statement of Section 47.5 holds for blocks
(`procedure_rejects_independent_qbar`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Stages

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Paper.Procedure SymPlGH.Paper.Choices

variable {l r q : ℕ}

/-! ### Blocks over the algebraic numbers -/

/-- A rectangular matrix of algebraic numbers has a bipartite normal form exactly when its image
in `ℂ` has one. -/
theorem hasBipartiteNormalForm_qbar_iff (A : Fin l → Fin r → Qbar) :
    HasBipartiteNormalForm (fun x y => qbarι (A x y)) ↔ HasBipartiteNormalForm A :=
  ⟨fun ⟨F⟩ => ⟨F.pull (exists_preimage_of_isOfFinOrder qbarι) qbarι.injective⟩,
    fun ⟨F⟩ => ⟨F.map qbarι qbarι.injective⟩⟩

/-- A square matrix of algebraic numbers has a normal form exactly when its image in `ℂ` has
one. -/
theorem hasNormalForm_qbar_iff (A : Fin q → Fin q → Qbar) :
    HasNormalForm (fun x y => qbarι (A x y)) ↔ HasNormalForm A :=
  ⟨NormalForm.hasNormalForm_of_map (exists_preimage_of_isOfFinOrder qbarι) qbarι.injective,
    fun ⟨F⟩ => ⟨F.map qbarι qbarι.injective⟩⟩

theorem image_ne_zero {X Y : Type} {A : X → Y → Qbar} (hA : ∀ x y, A x y ≠ 0) (x : X) (y : Y) :
    qbarι (A x y) ≠ 0 :=
  (map_ne_zero qbarι).mpr (hA x y)

/-! ### Bipartite blocks -/

namespace Execution

/-- **An execution on a block of algebraic numbers rejects exactly when the block has no
bipartite normal form.** -/
theorem rejects_iff_qbar {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r)
    (hA : ∀ x y, A x y ≠ 0) (E : Execution fun x y => qbarι (A x y)) :
    E.Rejects ↔ ¬ HasBipartiteNormalForm A := by
  rw [E.rejects_iff hl hr (image_ne_zero hA), hasBipartiteNormalForm_qbar_iff]

/-- **Executions and runs agree**: an execution of the procedure rejects a block of algebraic
numbers exactly when a run of the structural reduction on it does not pass. -/
theorem rejects_iff_not_run_passes {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r)
    (hA : ∀ x y, A x y ≠ 0) (E : Execution fun x y => qbarι (A x y))
    (R : Run fun x y => qbarι (A x y)) : E.Rejects ↔ ¬ R.Passes := by
  rw [E.rejects_iff_qbar hl hr hA, SymPlGH.Paper.run_passes_iff_hasBipartiteNormalForm hl hr hA R]

variable {A : Fin l → Fin r → ℂ} (E : Execution A) (hl : 0 < l) (hr : 0 < r)
  (hA : ∀ x y, A x y ≠ 0)
include hl hr hA

/-- **Executions and the steps agree**: an execution rejects exactly when no labelling found by
Steps 1 to 7 on the block, with square roots of its cross ratios, passes Steps 8 and 9. -/
theorem rejects_iff_not_steps :
    E.Rejects ↔ ¬ ∃ L : Labelling A, L.ClassPass ∧ L.QuotientSpec ∧
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.Step8Pass ∧ L.Step9Pass := by
  have : NeZero l := ⟨hl.ne'⟩
  rw [E.rejects_iff hl hr hA, hasBipartiteNormalForm_iff_steps]

/-- **Executions and searches through tried labellings agree**: an execution rejects exactly
when the search through any nonempty list of tried labellings rejects. -/
theorem rejects_iff_firstPassing {ts : List (Trial A)} (hts : ts ≠ []) :
    E.Rejects ↔ Trial.firstPassing ts = none := by
  have : NeZero l := ⟨hl.ne'⟩
  rw [E.rejects_iff hl hr hA, Trial.firstPassing_eq_none_iff hts]

end Execution

/-! ### Nonbipartite blocks -/

namespace SymmetricExecution

/-- **An execution on a nonbipartite block of algebraic numbers rejects exactly when the block
has no normal form.** -/
theorem rejects_iff_qbar {A : Fin q → Fin q → Qbar} (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) (E : SymmetricExecution fun x y => qbarι (A x y)) :
    E.Rejects ↔ ¬ HasNormalForm A := by
  rw [E.rejects_iff hq (image_ne_zero hA) (fun x y => by rw [symm]), hasNormalForm_qbar_iff]

/-- **Executions and runs agree** on nonbipartite blocks of algebraic numbers. -/
theorem rejects_iff_not_run_passes {A : Fin q → Fin q → Qbar} (hq : 0 < q)
    (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
    (E : SymmetricExecution fun x y => qbarι (A x y)) (R : OrdinaryRun fun x y => qbarι (A x y)) :
    E.Rejects ↔ ¬ R.Passes := by
  rw [E.rejects_iff_qbar hq hA symm, SymPlGH.Paper.passes_iff_hasNormalForm hq hA symm R]

variable {A : Fin q → Fin q → ℂ} (E : SymmetricExecution A) (hq : 0 < q)
  (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
include hq hA symm

/-- **Executions and the steps agree** on nonbipartite blocks. -/
theorem rejects_iff_not_steps :
    E.Rejects ↔ ¬ ∃ L : Labelling A, L.Symmetric ∧ L.ClassPass ∧ L.RowSpec ∧
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.Step8Pass ∧ L.Step9Pass := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [E.rejects_iff hq hA symm, hasNormalForm_iff_steps symm]

/-- **Executions and searches through tried labellings agree** on nonbipartite blocks. -/
theorem rejects_iff_firstPassing {ts : List (SymmetricTrial A)} (hts : ts ≠ []) :
    E.Rejects ↔ SymmetricTrial.firstPassing ts = none := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [E.rejects_iff hq hA symm, SymmetricTrial.firstPassing_eq_none_iff symm hts]

end SymmetricExecution

/-- **Section 47.5 for blocks over the algebraic numbers.** Whether an execution of the
procedure of Section 40 on a block rejects it does not depend on the purification, on the colours
chosen in the twin classes, on the common orders of the phases, on the admissible
multiplicities, on the square roots that it uses or on the order in which it tries the
labellings: any two executions on a bipartite block, and any two on a nonbipartite block, reject
together; and they reject exactly when the block has no normal form. -/
theorem procedure_rejects_independent_qbar :
    (∀ {l r : ℕ} {A : Fin l → Fin r → Qbar}, 0 < l → 0 < r → (∀ x y, A x y ≠ 0) →
      ∀ E E' : Execution (fun x y => qbarι (A x y)), (E.Rejects ↔ E'.Rejects) ∧
        (E.Rejects ↔ ¬ HasBipartiteNormalForm A)) ∧
    (∀ {q : ℕ} {A : Fin q → Fin q → Qbar}, 0 < q → (∀ x y, A x y ≠ 0) →
      (∀ x y, A x y = A y x) →
      ∀ E E' : SymmetricExecution (fun x y => qbarι (A x y)), (E.Rejects ↔ E'.Rejects) ∧
        (E.Rejects ↔ ¬ HasNormalForm A)) :=
  ⟨fun hl hr hA E E' => ⟨E.rejects_iff_rejects hl hr (image_ne_zero hA) E',
      E.rejects_iff_qbar hl hr hA⟩,
    fun hq hA symm E E' => ⟨E.rejects_iff_rejects hq (image_ne_zero hA)
      (fun x y => by rw [symm]) E', E.rejects_iff_qbar hq hA symm⟩⟩

end SymPlGH.Paper.Stages
