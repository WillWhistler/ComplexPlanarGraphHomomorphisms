module

public import SymPlGH.Paper.Execution.Complete
public import SymPlGH.Paper.Choices.Symmetric
public import SymPlGH.Paper.ProcedureOrdinary

@[expose] public section

attribute [local simp] Function.swap

/-!
# Executions of the procedure (Section 47.5)

Section 40 describes the procedure in three stages; Section 47 calls the procedure carried out
with some choices an *execution*. An execution of the procedure on a bipartite block `A`
(`Execution`) consists of:

1. **Stage 1**: a purification `B` of `A` (`IsPurification`);
2. **Stage 2**: a colour chosen in each twin class of each side of `B`, a common order `h` of the
   relative phases (when they are roots of unity), and admissible multiplicities `n`, `n'` on the
   two sides (when Tests 1 to 3 pass);
3. **Stage 3**: an order in which the labellings are tried (a list of all labellings, each once),
   and for each labelling square roots `κ_j` of its quotients and a common order `h'` of its
   phases (when (T2) passes).

The execution **returns** the first labelling of the list that passes (T1) to (T4), when Tests 1
to 3 pass; it **rejects** otherwise (`Execution.Rejects`). For a nonbipartite block
(`SymmetricExecution`) the two sides have the same data: one choice of colours, one list of
multiplicities, one bijection per labelling, and (T2) asks the Hadamard factor to be
symmetric.

**Every execution rejects exactly when the block has no normal form**
(`Execution.rejects_iff`, `SymmetricExecution.rejects_iff`), by the four steps of the proof in
Section 40 (`steps_of_passes` for "a labelling that passes gives a normal form", `stage2_of_form`,
`classTest_of_form` and `passes_of_form` for "a normal form passes the second stage" and "a normal
form gives a labelling that passes", and purification for "purification keeps normal forms").
Hence (Section 47.5): whether an execution rejects does not depend on the purification, the
chosen colours, the common orders, the admissible multiplicities, the square roots or the order
of the labellings (`Execution.rejects_iff_rejects`, `SymmetricExecution.rejects_iff_rejects`,
and both kinds at once, `procedure_rejects_independent`).
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open SymPlGH.Structure SymPlGH.Paper.Magnitudes SymPlGH.Paper.Procedure
  SymPlGH.Paper.Procedure.BipartiteData SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r q : ℕ}

/-- **The tests of the second stage**: Test 1, Test 2 on both sides, and Test 3 on both sides at
the degrees below `h`. -/
def Stage2Pass {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
    (c' : ChosenColours B') (h : ℕ) : Prop :=
  ClassTest c c' ∧ RelPhasesRoots c ∧ RelPhasesRoots c' ∧ ProfileTest c h ∧ ProfileTest c' h

/-! ### Bipartite blocks -/

/-- **An execution of the procedure on a bipartite block** `A`, with all its choices. -/
structure Execution (A : Fin l → Fin r → ℂ) where
  /-- Stage 1: the purification. -/
  B : Fin l → Fin r → ℂ
  purification : IsPurification A B
  /-- Stage 2: the colours chosen in the twin classes of the left side. -/
  left : ChosenColours B
  /-- Stage 2: the colours chosen in the twin classes of the right side. -/
  right : ChosenColours (transposeTable B)
  /-- Stage 2: a common order of the relative phases. -/
  h : ℕ
  h_spec : RelPhasesRoots left → RelPhasesRoots right → RelOrder left h ∧ RelOrder right h
  /-- Stage 2: the multiplicities of the two sides. -/
  n : ℝ → ℕ
  n' : ℝ → ℕ
  admissible : Stage2Pass left right h → Admissible left h n ∧ Admissible right h n'
  /-- Stage 3: the order in which the labellings are tried. -/
  order : List (ClassLabelling (TwinClass B) (TwinClass (transposeTable B)))
  order_nodup : order.Nodup
  order_complete : ∀ σ, σ ∈ order
  /-- Stage 3: the square roots taken for each labelling. -/
  root : (σ : ClassLabelling (TwinClass B) (TwinClass (transposeTable B))) → Fin σ.e → ℂ
  root_sq : ∀ σ j, root σ j ^ 2 = couplingQuotient left right σ j
  /-- Stage 3: a common order of the phases for each labelling. -/
  h' : ClassLabelling (TwinClass B) (TwinClass (transposeTable B)) → ℕ
  h'_spec : ∀ σ, RelPhasesRoots left → RelPhasesRoots right → Test2 left right σ (root σ) →
    PhaseOrder left right σ (root σ) (h' σ)

namespace Execution

variable {A : Fin l → Fin r → ℂ} (E : Execution A)

/-- A labelling passes (T1) to (T4) in the execution. -/
def LabellingPasses (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))) :
    Prop :=
  Passes E.left E.right σ E.n E.n' (E.root σ) (E.h' σ)

open Classical in
/-- **The result of the execution**: when the second stage passes, the first labelling of the
list that passes; `none` when the procedure rejects. -/
def result : Option (ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))) :=
  if Stage2Pass E.left E.right E.h then E.order.find? fun σ => decide (E.LabellingPasses σ)
  else none

/-- **The execution rejects the block.** -/
def Rejects : Prop := E.result = none

/-- The matrix returned with the labelling `σ`. -/
def returnedMatrix (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))) :=
  returned E.left E.right σ E.n E.n' (E.root σ)

theorem result_spec {σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))}
    (h : E.result = some σ) : Stage2Pass E.left E.right E.h ∧ σ ∈ E.order ∧ E.LabellingPasses σ := by
  classical
  unfold result at h
  split_ifs at h with h2
  exact ⟨h2, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem rejects_iff' : E.Rejects ↔ ¬ (Stage2Pass E.left E.right E.h ∧ ∃ σ, E.LabellingPasses σ) := by
  classical
  unfold Rejects result
  constructor
  · intro h ⟨h2, σ, hσ⟩
    rw [if_pos h2, List.find?_eq_none] at h
    exact h σ (E.order_complete σ) (by simpa using hσ)
  · intro h
    split_ifs with h2
    · rw [List.find?_eq_none]
      intro σ _ hσ
      exact h ⟨h2, σ, by simpa using hσ⟩
    · rfl

variable (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
include hl hr hA

/-- **A labelling that passes gives a normal form**: the labelling returned by an execution,
read as a labelling of the steps on the purification, passes the class tests and Steps 8 and 9. -/
theorem steps_of_result {σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))}
    (h : E.result = some σ) :
    (toLabelling E.left E.right σ (E.root σ)).ClassPass ∧
      (toLabelling E.left E.right σ (E.root σ)).Step8Pass ∧
      (toLabelling E.left E.right σ (E.root σ)).Step9Pass := by
  obtain ⟨h2, -, hσ⟩ := E.result_spec h
  obtain ⟨-, t2, t2', t3, t3'⟩ := id h2
  obtain ⟨o, o'⟩ := E.h_spec t2 t2'
  obtain ⟨adm, adm'⟩ := E.admissible h2
  exact steps_of_passes E.left E.right σ hl hr E.purification.1 rfl o o' t3 t3' adm adm'
    (E.root σ) (E.root_sq σ) (E.h'_spec σ t2 t2' hσ.2.1) hσ

/-- **An execution rejects a bipartite block exactly when the block has no bipartite normal
form.** -/
theorem rejects_iff : E.Rejects ↔ ¬ HasBipartiteNormalForm A := by
  have hP := E.purification
  have pure : IsPurifiedTable E.B := hP.2.1
  rw [hasBipartiteNormalForm_iff_of_isPurification hA hP]
  constructor
  · rintro hrej ⟨F⟩
    set τ := formClassEquiv F
    set τ' := formClassEquiv F.transposeForm
    set σ := formLabelling F τ τ'
    have hτ : ∀ x, τ (twinClass E.B x) = (rw F x, ri F x) := fun _ => rfl
    have hτ' : ∀ y, τ' (twinClass (transposeTable E.B) y) = (cw F y, ci F y) := fun _ => rfl
    have hκ := E.root_sq σ
    obtain ⟨t2, t2', t3, t3'⟩ := stage2_of_form E.left E.right pure hl hr rfl F τ τ' hτ hτ'
      (E.root σ) hκ
    have h1 := classTest_of_form E.left E.right pure hl hr rfl F τ τ' hτ hτ' (E.root σ) hκ
    have hp := passes_of_form E.left E.right pure hl hr rfl F τ τ' hτ hτ' (E.root σ) hκ E.n E.n'
      (E.h' σ)
    exact (E.rejects_iff'.mp hrej) ⟨⟨h1, t2, t2', fun d _ => t3 d, fun d _ => t3' d⟩, σ, hp⟩
  · intro hno
    rw [rejects_iff']
    rintro ⟨h2, σ, hσ⟩
    obtain ⟨-, t2, t2', t3, t3'⟩ := id h2
    obtain ⟨o, o'⟩ := E.h_spec t2 t2'
    obtain ⟨adm, adm'⟩ := E.admissible h2
    obtain ⟨hC, h8, h9⟩ := steps_of_passes E.left E.right σ hl hr hP.1 rfl o o' t3 t3' adm adm'
      (E.root σ) (E.root_sq σ) (E.h'_spec σ t2 t2' hσ.2.1) hσ
    have : NeZero l := ⟨hl.ne'⟩
    exact hno (hasBipartiteNormalForm_of_steps _ hC h8 h9)

/-- **Section 47.5, bipartite blocks**: two executions of the procedure, with any purifications,
chosen colours, common orders, admissible multiplicities, square roots and orders of the
labellings, reject the block together. -/
theorem rejects_iff_rejects (E' : Execution A) : E.Rejects ↔ E'.Rejects :=
  (E.rejects_iff hl hr hA).trans (E'.rejects_iff hl hr hA).symm

end Execution

/-! ### Nonbipartite blocks -/

/-- **A labelling of the twin classes of a nonbipartite block**: a pair `(e, m)` with `m ≥ 1` and
one bijection of the twin classes with `𝔽₂^e × [m]`, used on both sides. -/
structure SymLabelling (P : Type) where
  e : ℕ
  m : ℕ
  m_pos : 0 < m
  equiv : P ≃ (Fin e → Bool) × Fin m

/-- The labelling of both sides by the one bijection. -/
abbrev SymLabelling.both {P : Type} (σ : SymLabelling P) : ClassLabelling P P :=
  ⟨σ.e, σ.m, σ.m_pos, σ.equiv, σ.equiv⟩

/-- **An execution of the procedure on a nonbipartite block** `A`, with all its choices; the two
sides have the same data. -/
structure SymmetricExecution (A : Fin q → Fin q → ℂ) where
  /-- Stage 1: the purification. -/
  B : Fin q → Fin q → ℂ
  purification : IsPurification A B
  /-- Stage 2: the colours chosen in the twin classes. -/
  colours : ChosenColours B
  /-- Stage 2: a common order of the relative phases. -/
  h : ℕ
  h_spec : RelPhasesRoots colours → RelOrder colours h
  /-- Stage 2: the multiplicities, the same on the two sides. -/
  n : ℝ → ℕ
  admissible : Stage2Pass colours colours h → Admissible colours h n
  /-- Stage 3: the order in which the labellings are tried. -/
  order : List (SymLabelling (TwinClass B))
  order_nodup : order.Nodup
  order_complete : ∀ σ, σ ∈ order
  /-- Stage 3: the square roots taken for each labelling. -/
  root : (σ : SymLabelling (TwinClass B)) → Fin σ.e → ℂ
  root_sq : ∀ σ j, root σ j ^ 2 = couplingQuotient colours colours σ.both j
  /-- Stage 3: a common order of the phases for each labelling. -/
  h' : SymLabelling (TwinClass B) → ℕ
  h'_spec : ∀ σ, RelPhasesRoots colours → Test2 colours colours σ.both (root σ) →
    PhaseOrder colours colours σ.both (root σ) (h' σ)

namespace SymmetricExecution

variable {A : Fin q → Fin q → ℂ} (E : SymmetricExecution A)

/-- A labelling passes (T1) to (T4) in the execution, the Hadamard factor being symmetric. -/
def LabellingPasses (σ : SymLabelling (TwinClass E.B)) : Prop :=
  Passes E.colours E.colours σ.both E.n E.n (E.root σ) (E.h' σ) ∧
    ∀ a a', hadamard E.colours E.colours σ.both a a' = hadamard E.colours E.colours σ.both a' a

open Classical in
/-- **The result of the execution**: when the second stage passes, the first labelling of the
list that passes; `none` when the procedure rejects. -/
def result : Option (SymLabelling (TwinClass E.B)) :=
  if Stage2Pass E.colours E.colours E.h then E.order.find? fun σ => decide (E.LabellingPasses σ)
  else none

/-- **The execution rejects the block.** -/
def Rejects : Prop := E.result = none

/-- The matrix returned with the labelling `σ`. -/
def returnedMatrix (σ : SymLabelling (TwinClass E.B)) :=
  returned E.colours E.colours σ.both E.n E.n (E.root σ)

theorem result_spec {σ : SymLabelling (TwinClass E.B)} (h : E.result = some σ) :
    Stage2Pass E.colours E.colours E.h ∧ σ ∈ E.order ∧ E.LabellingPasses σ := by
  classical
  unfold result at h
  split_ifs at h with h2
  exact ⟨h2, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem rejects_iff' :
    E.Rejects ↔ ¬ (Stage2Pass E.colours E.colours E.h ∧ ∃ σ, E.LabellingPasses σ) := by
  classical
  unfold Rejects result
  constructor
  · intro h ⟨h2, σ, hσ⟩
    rw [if_pos h2, List.find?_eq_none] at h
    exact h σ (E.order_complete σ) (by simpa using hσ)
  · intro h
    split_ifs with h2
    · rw [List.find?_eq_none]
      intro σ _ hσ
      exact h ⟨h2, σ, by simpa using hσ⟩
    · rfl

variable (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
include hq hA symm

omit hq in
theorem transpose_B : E.B = transposeTable E.B :=
  (transposeTable_eq_of_purification hA symm E.purification).symm

omit hq in
theorem B_symm (x y : Fin q) : E.B x y = E.B y x := by
  have e := congrFun (congrFun (E.transpose_B hA symm) x) y
  exact e

omit hq hA symm in
/-- The labelling of the steps of a symmetric labelling is symmetric. -/
theorem toLabelling_symmetric (σ : SymLabelling (TwinClass E.B)) (κ : Fin σ.e → ℂ) :
    (toLabelling E.colours E.colours σ.both κ).Symmetric :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A labelling that passes gives a normal form**: the labelling returned by an execution,
read as a symmetric labelling of the steps on the purification, passes the class tests and
Steps 8 and 9. -/
theorem steps_of_result {σ : SymLabelling (TwinClass E.B)} (h : E.result = some σ) :
    (toLabelling E.colours E.colours σ.both (E.root σ)).ClassPass ∧
      (toLabelling E.colours E.colours σ.both (E.root σ)).Step8Pass ∧
      (toLabelling E.colours E.colours σ.both (E.root σ)).Step9Pass := by
  obtain ⟨h2, -, hσ, -⟩ := E.result_spec h
  obtain ⟨-, t2, -, t3, -⟩ := id h2
  have o := E.h_spec t2
  have adm := E.admissible h2
  exact steps_of_passes E.colours E.colours σ.both hq hq E.purification.1
    (E.transpose_B hA symm) o o t3 t3 adm adm (E.root σ) (E.root_sq σ)
    (E.h'_spec σ t2 hσ.2.1) hσ

/-- **An execution rejects a nonbipartite block exactly when the block has no normal form.** -/
theorem rejects_iff : E.Rejects ↔ ¬ HasNormalForm A := by
  have hP := E.purification
  have pure : IsPurifiedTable E.B := hP.2.1
  have hT := E.transpose_B hA symm
  rw [hasNormalForm_iff_of_isPurification hA hP]
  constructor
  · rintro hrej ⟨Fn⟩
    set F := Fn.toBipartite
    set τ := formClassEquiv F
    let σ : SymLabelling (TwinClass E.B) := ⟨F.bits, F.order, F.order_pos, τ⟩
    have hτ : ∀ x, τ (twinClass E.B x) = (rw F x, ri F x) := fun _ => rfl
    have hτ' : ∀ y, τ (twinClass E.B y) = (cw F y, ci F y) := fun _ => rfl
    have hκ := E.root_sq σ
    obtain ⟨t2, -, t3, -⟩ := stage2_of_form E.colours E.colours pure hq hq hT F τ τ hτ hτ'
      (E.root σ) hκ
    have h1 := classTest_of_form E.colours E.colours pure hq hq hT F τ τ hτ hτ' (E.root σ) hκ
    have hp := passes_of_form E.colours E.colours pure hq hq hT F τ τ hτ hτ' (E.root σ) hκ E.n E.n
      (E.h' σ)
    have hs : ∀ a a', hadamard E.colours E.colours σ.both a a' =
        hadamard E.colours E.colours σ.both a' a :=
      (E.toLabelling_symmetric σ (E.root σ)).hadamardOf_symm (E.B_symm hA symm)
    exact (E.rejects_iff'.mp hrej) ⟨⟨h1, t2, t2, fun d _ => t3 d, fun d _ => t3 d⟩, σ, hp, hs⟩
  · intro hno
    rw [rejects_iff']
    rintro ⟨h2, σ, hσ, -⟩
    obtain ⟨-, t2, -, t3, -⟩ := id h2
    have o := E.h_spec t2
    have adm := E.admissible h2
    obtain ⟨hC, h8, h9⟩ := steps_of_passes E.colours E.colours σ.both hq hq hP.1 hT o o t3 t3 adm
      adm (E.root σ) (E.root_sq σ) (E.h'_spec σ t2 hσ.2.1) hσ
    have : NeZero q := ⟨hq.ne'⟩
    exact hno (hasNormalForm_of_steps (E.B_symm hA symm) _
      (E.toLabelling_symmetric σ (E.root σ)) hC h8 h9)

/-- **Section 47.5, nonbipartite blocks**: two executions of the procedure, with any
purifications, chosen colours, common orders, admissible multiplicities, square roots and orders
of the labellings, reject the block together. -/
theorem rejects_iff_rejects (E' : SymmetricExecution A) : E.Rejects ↔ E'.Rejects :=
  (E.rejects_iff hq hA symm).trans (E'.rejects_iff hq hA symm).symm

end SymmetricExecution

/-- **The procedure does not depend on its choices (Section 47.5).** Whether an execution of the
procedure of Section 40 rejects a block does not depend on the purification, on the colours
chosen in the twin classes, on the common orders of the phases, on the admissible
multiplicities, on the square roots that it uses or on the order in which it tries the
labellings: for a bipartite block (the matrix of the block, without zero entry, on nonempty
sides) and for a nonbipartite block (symmetric, without zero entry), any two executions reject
together. -/
theorem procedure_rejects_independent :
    (∀ {l r : ℕ} {A : Fin l → Fin r → ℂ}, 0 < l → 0 < r → (∀ x y, A x y ≠ 0) →
      ∀ E E' : Execution A, E.Rejects ↔ E'.Rejects) ∧
    (∀ {q : ℕ} {A : Fin q → Fin q → ℂ}, 0 < q → (∀ x y, A x y ≠ 0) → (∀ x y, A x y = A y x) →
      ∀ E E' : SymmetricExecution A, E.Rejects ↔ E'.Rejects) :=
  ⟨fun hl hr hA E E' => E.rejects_iff_rejects hl hr hA E',
    fun hq hA symm E E' => E.rejects_iff_rejects hq hA symm E'⟩

end SymPlGH.Paper.Stages
