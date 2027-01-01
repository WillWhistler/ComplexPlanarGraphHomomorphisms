module

public import SymPlGH.Core.KoszulUniformBlockCross
public import SymPlGH.Core.MonotonePortOrder

/-!
# Inversion phase of even auxiliary mode blocks

An augmented Gaussian matrix orders all physical modes before all
auxiliary modes. A bordered chart coefficient instead orders the
occupied physical modes then its own auxiliary modes at each vertex.
The lemma below compares these words without presuming that a chart
is regular or that its local quadratic is invertible.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions

variable {α : Type}

/-- Vertex blocks in physical-then-local-auxiliary order. -/
def interleavedModeBlocks (blocks : List (List α × List α)) : List α :=
  blocks.flatMap fun block => block.1 ++ block.2

/-- The concatenation of the physical parts of the blocks. -/
def physicalModeBlocks (blocks : List (List α × List α)) : List α :=
  blocks.flatMap Prod.fst

/-- The concatenation of the auxiliary parts of the blocks. -/
def auxiliaryModeBlocks (blocks : List (List α × List α)) : List α :=
  blocks.flatMap Prod.snd

/-- Each local auxiliary word is increasing, and every earlier
auxiliary word precedes the later ones in destination order. -/
def AuxiliaryModeBlocksOrdered (rank : α → ℕ) :
    List (List α × List α) → Prop
  | [] => True
  | block :: rest =>
      listOddPhase (fun _ : α => true) rank block.2 = 0 ∧
      listCrossPhase (fun _ : α => true) rank block.2
        (auxiliaryModeBlocks rest) = 0 ∧
      AuxiliaryModeBlocksOrdered rank rest

/-- A strictly increasing concatenated auxiliary suffix supplies
both the local and intervertex order equations used by the shuffle. -/
theorem AuxiliaryModeBlocksOrdered.of_pairwise
    (rank : α → ℕ)
    (blocks : List (List α × List α))
    (hpair : (auxiliaryModeBlocks blocks).Pairwise
      (fun first second => rank first < rank second)) :
    AuxiliaryModeBlocksOrdered rank blocks := by
  induction blocks with
  | nil => trivial
  | cons block rest ih =>
      have hsplit : (block.2 ++ auxiliaryModeBlocks rest).Pairwise
          (fun first second => rank first < rank second) := by
        simpa only [auxiliaryModeBlocks, List.flatMap_cons] using hpair
      obtain ⟨hlocal, hrest, hcross⟩ :=
        List.pairwise_append.mp hsplit
      refine ⟨?_, ?_, ih hrest⟩
      · apply listOddPhase_eq_zero_of_rank_monotone
        intro i j hij
        exact (hlocal.rel_get_of_lt hij).le
      · apply listCrossPhase_of_all_rank_le
        intro a ha b hb
        exact (hcross a ha b hb).le

/-- Cross inversions with a fixed first word depend only on the
multiset of later letters, not on how they are grouped into blocks. -/
theorem listCrossPhase_interleavedModeBlocks
    (rank : α → ℕ) (first : List α)
    (blocks : List (List α × List α)) :
    listCrossPhase (fun _ : α => true) rank first
        (interleavedModeBlocks blocks) =
      listCrossPhase (fun _ : α => true) rank first
          (physicalModeBlocks blocks) +
        listCrossPhase (fun _ : α => true) rank first
          (auxiliaryModeBlocks blocks) := by
  induction blocks with
  | nil =>
      have hzero : listCrossPhase (fun _ : α => true) rank first [] = 0 := by
        unfold listCrossPhase
        simp only [List.length_nil, Finset.univ_eq_empty,
          Finset.sum_empty]
        simp
      simp [interleavedModeBlocks, physicalModeBlocks,
        auxiliaryModeBlocks, hzero]
  | cons block rest ih =>
      change listCrossPhase (fun _ : α => true) rank first
          ((block.1 ++ block.2) ++ interleavedModeBlocks rest) =
        listCrossPhase (fun _ : α => true) rank first
            (block.1 ++ physicalModeBlocks rest) +
          listCrossPhase (fun _ : α => true) rank first
            (block.2 ++ auxiliaryModeBlocks rest)
      rw [listCrossPhase_append_right,
        listCrossPhase_append_right,
        listCrossPhase_append_right,
        listCrossPhase_append_right, ih]
      ring

end SymPlGH.Core.Gaussian
