module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTAllModuli
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseMatrixCompiler
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetOffset
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Paid offsets of fixed-modulus incidence equations

The dimension-paid dense matrix compiler feeds the Smith/CRT
solver. Project the offset from a successful coset. An incidence row
uses canonical residues for its coefficients and target, including
the single residue at modulus one.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix BigOperators

abbrev N_finiteNetworkCyclicSmithIncidenceOffset := natBitEncoding
abbrev FiniteNetworkCyclicSmithIncidenceOffset.U := unaryNatBitEncoding
open FiniteNetworkCyclicSmithIncidenceOffset
abbrev FiniteNetworkCyclicSmithIncidenceOffset.Word := listBitEncoding N_finiteNetworkCyclicSmithIncidenceOffset
abbrev FiniteNetworkCyclicSmithIncidenceOffset.Generators := listBitEncoding Word
abbrev FiniteNetworkCyclicSmithIncidenceOffset.DenseRow := prodBitEncoding Word N_finiteNetworkCyclicSmithIncidenceOffset

/-- Width in unary, followed by one framed coefficient word and target
per equation. -/
abbrev DenseResidueInput := ℕ × List (List ℕ × ℕ)

/-- The bit encoding of `DenseResidueInput`. -/
abbrev denseResidueInputBits : BitEncoding DenseResidueInput :=
  prodBitEncoding U (listBitEncoding DenseRow)

noncomputable def FiniteNetworkCyclicSmithIncidenceOffset.offsetProgram : Program CosetWord (List ℕ) cosetEncoding Word :=
  (projectFirst Word Generators).comp (projectSecond N_finiteNetworkCyclicSmithIncidenceOffset (prodBitEncoding Word Generators))

/-- Return one canonical solution word of the supplied sparse system. -/
noncomputable def SizedSolver.solveOffsetProgram {M : ℕ} (solver : SizedSolver M) :
    Program SystemWord (Option (List ℕ)) sizedSystemEncoding (optionBitEncoding Word) :=
  (mapOptionProgram offsetProgram (0, ([], []))).comp solver.solve

/-- The offset program returns the offset of the solution coset. -/
@[simp] theorem SizedSolver.solveOffsetProgram_run {M : ℕ} (solver : SizedSolver M)
    (system : SystemWord) :
    solver.solveOffsetProgram.run system = (solver.solve.run system).map (fun c => c.2.1) := by
  simp only [solveOffsetProgram, Program.comp_run, mapOptionProgram_run]
  rfl

/-- The offset program returns nothing exactly when the system has no solution. -/
theorem SizedSolver.solveOffsetProgram_none_iff {M : ℕ} (solver : SizedSolver M)
    (system : SystemWord) :
    solver.solveOffsetProgram.run system = none ↔
      ¬ ∃ values, SystemSolution M system values := by
  rw [solveOffsetProgram_run, Option.map_eq_none_iff, solver.noneIff]

/-- A returned offset is a solution. -/
theorem SizedSolver.solveOffsetProgram_some_solution {M : ℕ} (solver : SizedSolver M)
    (system : SystemWord) (values : List ℕ)
    (hrun : solver.solveOffsetProgram.run system = some values) :
    SystemSolution M system values := by
  rw [solveOffsetProgram_run] at hrun
  cases h : solver.solve.run system with
  | none => simp [h] at hrun
  | some coset =>
      have hval : coset.2.1 = values := by simpa [h] using hrun
      subst values
      exact (solver.someExact system coset h _).mp ((solver.someValid system coset h).2.offset_mem)

/-- Solve a supplied dimension-paid dense matrix at any fixed positive
modulus, returning the printed offset rather than its whole coset. -/
noncomputable def denseResidueOffsetProgram (M : ℕ) (hM : 0 < M) :
    Program DenseResidueInput (Option (List ℕ)) denseResidueInputBits (optionBitEncoding Word) :=
  (cyclicSizedAllPositiveSolver M hM).solveOffsetProgram.comp denseMatrixSmithSystemProgram

/-- The residue offset program runs the offset program of the positive solver. -/
@[simp] theorem denseResidueOffsetProgram_run (M : ℕ) (hM : 0 < M)
    (input : DenseResidueInput) :
    (denseResidueOffsetProgram M hM).run input =
      (cyclicSizedAllPositiveSolver M hM).solveOffsetProgram.run (denseMatrixSmithSystem input) := by
  simp only [denseResidueOffsetProgram, Program.comp_run, denseMatrixSmithSystemProgram_run]

/-- The canonical matrix word has one coefficient per physical column. -/
def denseResidueWord {M m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod M))
    (b : Fin m → ZMod M) : DenseResidueInput :=
  (n, List.ofFn fun i : Fin m => (List.ofFn fun j : Fin n => (A i j).val, (b i).val))

private def canonicalResidueSystem {M m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod M))
    (b : Fin m → ZMod M) : SystemWord :=
  (n, List.ofFn fun i : Fin m => (List.ofFn fun j : Fin n => (j.val, (A i j).val), (b i).val))

private theorem denseResidueWord_system {M m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod M))
    (b : Fin m → ZMod M) :
    denseMatrixSmithSystem (denseResidueWord A b) = canonicalResidueSystem A b := by
  simp only [denseMatrixSmithSystem, denseResidueWord, canonicalResidueSystem, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp [denseMatrixSmithRow, List.mapIdx_eq_ofFn]

/-- Canonical natural representatives of a vector, in physical
column order. -/
def residueVectorWord {M n : ℕ} (x : Fin n → ZMod M) : List ℕ :=
  List.ofFn fun j => (x j).val

/-- Decode a physical word as a vector. The matrix solution theorem
supplies its exact length and the bound on every coordinate. -/
def residueWordVector (M n : ℕ) (word : List ℕ) : Fin n → ZMod M :=
  fun j => word[j.val]?.getD 0

private theorem canonicalResidueSystem_valid {M m n : ℕ} [NeZero M]
    (A : Matrix (Fin m) (Fin n) (ZMod M)) (b : Fin m → ZMod M) :
    SystemValid M (canonicalResidueSystem A b) := by
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne M), ?_⟩
  intro row hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  refine ⟨(b i).val_lt, ?_⟩
  intro term ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨j.isLt, (A i j).val_lt⟩

private theorem canonicalResidueSystem_row {M m n : ℕ} [NeZero M]
    (A : Matrix (Fin m) (Fin n) (ZMod M)) (x : Fin n → ZMod M) (i : Fin m) :
    linearRowValue M (residueVectorWord x)
      (List.ofFn fun j : Fin n => (j.val, (A i j).val)) = A.mulVec x i := by
  simp only [linearRowValue, List.map_ofFn, List.sum_ofFn, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  simp [residueVectorWord, j.isLt]

private theorem canonicalResidueSystem_solution_iff {M m n : ℕ} [NeZero M]
    (A : Matrix (Fin m) (Fin n) (ZMod M)) (b : Fin m → ZMod M) (x : Fin n → ZMod M) :
    SystemSolution M (canonicalResidueSystem A b) (residueVectorWord x) ↔ A.mulVec x = b := by
  rw [systemSolution_iff_linearRows]
  constructor
  · intro h
    funext i
    have hrow := h.2.2.2
      (List.ofFn fun j : Fin n => (j.val, (A i j).val), (b i).val)
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [canonicalResidueSystem_row, ZMod.natCast_zmod_val] using hrow
  · intro h
    refine ⟨canonicalResidueSystem_valid A b, by simp [residueVectorWord, canonicalResidueSystem], ?_, ?_⟩
    · intro value hvalue
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hvalue
      exact (x j).val_lt
    · intro row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      simpa only [canonicalResidueSystem_row, ZMod.natCast_zmod_val] using congrFun h i

private theorem residueVectorWord_wordVector {M n : ℕ} [NeZero M] (word : List ℕ)
    (hlen : word.length = n) (hbound : ∀ entry ∈ word, entry < M) :
    residueVectorWord (residueWordVector M n word) = word := by
  apply List.ext_getElem
  · simp [residueVectorWord, hlen]
  · intro i hi hj
    have hi' : i < word.length := by simpa [residueVectorWord, hlen] using hi
    have hvalue := hbound word[i] (List.getElem_mem hi')
    simp [residueVectorWord, residueWordVector, hi', Nat.mod_eq_of_lt hvalue]

/-- Rejection is exactly inconsistency of the submitted matrix
equations over the fixed modulus. -/
theorem denseResidueOffsetProgram_none_iff {M m n : ℕ} (hM : 0 < M)
    (A : Matrix (Fin m) (Fin n) (ZMod M)) (b : Fin m → ZMod M) :
    (denseResidueOffsetProgram M hM).run (denseResidueWord A b) = none ↔
      ¬ ∃ x : Fin n → ZMod M, A.mulVec x = b := by
  let _ : NeZero M := ⟨Nat.ne_of_gt hM⟩
  rw [denseResidueOffsetProgram_run, SizedSolver.solveOffsetProgram_none_iff, denseResidueWord_system]
  constructor
  · intro h ⟨x, hx⟩
    exact h ⟨residueVectorWord x, (canonicalResidueSystem_solution_iff A b x).mpr hx⟩
  · intro h ⟨word, hw⟩
    have hround := residueVectorWord_wordVector (M := M) (n := n) word hw.2.1 hw.2.2.1
    exact h ⟨residueWordVector M n word, (canonicalResidueSystem_solution_iff A b _).mp
      (hround.symm ▸ hw)⟩

/-- The returned natural offset has its declared length, canonical
coefficients, and solves the submitted matrix equation. -/
theorem denseResidueOffsetProgram_some_solution {M m n : ℕ} (hM : 0 < M)
    (A : Matrix (Fin m) (Fin n) (ZMod M)) (b : Fin m → ZMod M)
    (word : List ℕ)
    (hword : (denseResidueOffsetProgram M hM).run (denseResidueWord A b) = some word) :
    word.length = n ∧ (∀ entry ∈ word, entry < M) ∧ A.mulVec (residueWordVector M n word) = b := by
  let _ : NeZero M := ⟨Nat.ne_of_gt hM⟩
  rw [denseResidueOffsetProgram_run, denseResidueWord_system] at hword
  have hw := (cyclicSizedAllPositiveSolver M hM).solveOffsetProgram_some_solution _ word hword
  have hround := residueVectorWord_wordVector (M := M) (n := n) word hw.2.1 hw.2.2.1
  exact ⟨hw.2.1, hw.2.2.1,
    (canonicalResidueSystem_solution_iff A b _).mp (hround.symm ▸ hw)⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
