module

public import SymPlGH.Paper.Section14PlusDiscFold
public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-! Filtering the pieces of a C1 entry before the fold.

A missing direction is not an arbitrary earlier relation. Discard the
whole conjunction when one of its references is outside the prefix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Evaluation.Summation
open SymPlGH.Record.Direct.CompileProg (NB BB optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run filterWithProgram filterWithProgram_run natProgram natProgram_run
  natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run addP addP_run)

def safeC1Pieces (cut : ℕ) (pcs : List FramePiece) : List FramePiece :=
  pcs.filter fun pc => pc.2.all fun j => decide (j < cut)

theorem mem_safeC1Pieces {cut : ℕ} {pc : FramePiece} {pcs : List FramePiece} :
    pc ∈ safeC1Pieces cut pcs ↔ pc ∈ pcs ∧ ∀ j ∈ pc.2, j < cut := by
  simp only [safeC1Pieces, List.mem_filter, List.all_eq_true, decide_eq_true_eq]

theorem safeC1Pieces_refs {cut : ℕ} {pcs : List FramePiece} (h : ∀ pc ∈ pcs, pc.1 = []) :
    ∀ pc ∈ safeC1Pieces cut pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < cut := fun pc hp =>
  ⟨h pc (mem_safeC1Pieces.mp hp).1, (mem_safeC1Pieces.mp hp).2⟩

/-- A direction reference passes the cutoff exactly for earlier rows. -/
theorem safeC1Dir_lt_iff {r B t p : ℕ} (κ : Fin r) :
    plusDirIdx B p κ < plusDiscIdx (r := r) B t ↔ p < t := by
  unfold plusDirIdx plusDiscIdx
  constructor
  · intro h
    by_contra! hp
    have := Nat.mul_le_mul_right (r + 1) hp
    omega
  · intro hp
    have hm := Nat.mul_le_mul_right (r + 1) (Nat.succ_le_of_lt hp)
    rw [Nat.succ_mul] at hm
    omega

variable {I : Type} {eI : BitEncoding I} (cutP : Program I ℕ eI NB)

def safeC1PieceOkP : Program (FramePiece × I) Bool (prodBitEncoding framePieceBits eI) BB :=
  let refs := (projectSecond _ _).comp (entProgram (eI := eI) framePieceBits)
  allBoolFramedListProgram.comp
    (mapWithProgram refs (ltP (entProgram NB) (inProgram (inProgram cutP))))

theorem safeC1PieceOkP_run (pc : FramePiece) (x : I) :
    (safeC1PieceOkP cutP).run (pc, x) = (pc.2.all fun j => decide (j < cutP.run x)) := by
  rw [Bool.eq_iff_iff, safeC1PieceOkP, Program.comp_run, allBoolFramedListProgram_eq_true_iff,
    mapWithProgram_run, List.forall_mem_map, List.all_eq_true]
  simp only [Program.comp_run, projectSecond_run, entProgram_run, ltP_run, inProgram_run]
  rfl

variable (pcP : Program I (Option (List FramePiece)) eI (optionBitEncoding frameDefBits))

def safeC1PiecesP : Program I (Option (List FramePiece)) eI (optionBitEncoding frameDefBits) :=
  optCase pcP [] ((optionSome frameDefBits).comp (CoreProg.filterWithProgram (entProgram frameDefBits)
    (safeC1PieceOkP (inProgram cutP)))) (constant eI _ none)

theorem safeC1PiecesP_run (x : I) :
    (safeC1PiecesP cutP pcP).run x = (pcP.run x).map (safeC1Pieces (cutP.run x)) := by
  rw [safeC1PiecesP, optCase_run]
  cases pcP.run x with
  | none => rfl
  | some pcs =>
    simp only [Program.comp_run, optionSome_run, CoreProg.filterWithProgram_run, entProgram_run,
      safeC1PieceOkP_run, inProgram_run, Option.map_some, safeC1Pieces]
    rfl

/-- From the disc segment base and parent row to the cutoff used by the filter. -/
def safeC1CutP (r : ℕ) (base t : Program I ℕ eI NB) : Program I ℕ eI NB :=
  addP base (natMulProgram t (natProgram (r + 1)))

theorem safeC1CutP_run (r : ℕ) (base t : Program I ℕ eI NB) (x : I) :
    (safeC1CutP r base t).run x = plusDiscIdx (r := r) (base.run x) (t.run x) := by
  rw [safeC1CutP, addP_run, natMulProgram_run, natProgram_run, plusDiscIdx]


end SymPlGH.Paper.Section14Record
