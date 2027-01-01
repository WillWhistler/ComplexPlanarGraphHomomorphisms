module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma47AdjacentMergeBoundary
public import SymPlGH.Problem.Binary.BinaryIndicatorXorMerge
public import SymPlGH.Problem.Binary.BinaryAffineLinearSupport
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Affine charts under the adjacent parity merge

Two selected adjacent ports are dependent coordinates. A reader on
the surviving ports recovers every free assignment, so the parity
contraction has exactly one supported lift at each chart word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (binaryXor)

variable {K : Type} [Field K]

/-- A source affine chart whose free-coordinate reader uses only
ports surviving the merge of the first adjacent pair. -/
structure CaiFuLemma43Chart (n k : ℕ)
    (f : (Fin (n + 2) → Fin 2) → K) where
  word : (Fin k → Fin 2) → (Fin (n + 2) → Fin 2)
  read : (Fin (n + 1) → Fin 2) → (Fin k → Fin 2)
  support : ∀ x, f x ≠ 0 ↔ ∃ free, word free = x
  read_word : ∀ free, read (caiFuXorMergeWord (word free)) = free
  affine_word : ∀ a b,
    word (binaryXor a b) =
      binaryXor (binaryXor (word a) (word b)) (word (fun _ => 0))

private theorem lemma43_merge_flip (n : ℕ)
    (x : Fin (n + 2) → Fin 2) :
    caiFuXorMergeWord (binaryXor x (caiFuXorMergeFlip n)) =
      caiFuXorMergeWord x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (x 0 + 1) + (x 1 + 1) = x 0 + x 1
    have bit : ∀ a b : Fin 2, (a + 1) + (b + 1) = a + b := by decide
    exact bit (x 0) (x 1)
  · change x j.succ.succ + 0 = x j.succ.succ
    exact add_zero _

private theorem lemma43_flip_ne (n : ℕ)
    (x : Fin (n + 2) → Fin 2) :
    binaryXor x (caiFuXorMergeFlip n) ≠ x := by
  intro same
  have h := congrFun same 0
  change x 0 + 1 = x 0 at h
  have bit : ∀ a : Fin 2, a + 1 ≠ a := by decide
  exact bit (x 0) h

/-- For an affine chart of `f`, `f` vanishes at every chart word xor the merge flip. -/
theorem CaiFuLemma43Chart.flip_zero
    {n k : ℕ} {f : (Fin (n + 2) → Fin 2) → K}
    (chart : CaiFuLemma43Chart n k f) (free : Fin k → Fin 2) :
    f (binaryXor (chart.word free) (caiFuXorMergeFlip n)) = 0 := by
  by_contra nonzero
  obtain ⟨other, hother⟩ := (chart.support _).mp nonzero
  have hprojection := congrArg chart.read
    (calc
      caiFuXorMergeWord (chart.word other) =
          caiFuXorMergeWord
            (binaryXor (chart.word free) (caiFuXorMergeFlip n)) :=
        congrArg caiFuXorMergeWord hother
      _ = caiFuXorMergeWord (chart.word free) :=
        lemma43_merge_flip n (chart.word free))
  rw [chart.read_word, chart.read_word] at hprojection
  subst other
  exact lemma43_flip_ne n (chart.word free) hother.symm

/-- The parity contraction agrees with the original coefficient at
each selected chart assignment. -/
theorem CaiFuLemma43Chart.compressed_value
    {n k : ℕ} {f : (Fin (n + 2) → Fin 2) → K}
    (chart : CaiFuLemma43Chart n k f) (free : Fin k → Fin 2) :
    caiFuXorMergeValue f (caiFuXorMergeWord (chart.word free)) =
      f (chart.word free) := by
  rw [caiFuXorMergeValue_word, chart.flip_zero, add_zero]

end SymPlGH.Bridge
