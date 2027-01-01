module

public import SymPlGH.Problem.Native.NativeNeutralRootedNumbering
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroGauge
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroWriter
public import PlanarHom.TwoTerminalParallelDegree

/-!
# Positive-power samples of a neutral chord

Every copy of the chord keeps its private words. Its terminal
incidences add only multiples of the row order, so the two marked
centres and the closed column root keep their grades in every sample.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open PlanarHom PlanarHom.TwoTerminal
open scoped BigOperators Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- Parallel composition keeps both terminal degrees neutral and
does not change any private degree. -/
def parallel (g h : NativeNeutralReturn P R side) : NativeNeutralReturn P R side := by
  letI := g.privateFinite
  letI := h.privateFinite
  letI := g.edgeFinite
  letI := h.edgeFinite
  exact {
    Private := g.Private ⊕ h.Private
    Edges := g.Edges ⊕ h.Edges
    privateFinite := inferInstance
    edgeFinite := inferInstance
    graph := g.graph.parallel h.graph
    typed := g.typed.parallel h.typed
    planar := g.planar.parallel h.planar
    left := Sum.elim g.left h.left
    right := Sum.elim g.right h.right
    neutral := by
      intro b
      rw [degree_parallel_terminal]
      exact Nat.dvd_add (g.neutral b) (h.neutral b)
    legal := by
      rintro (i | j)
      · have degree := degree_parallel_left g.graph h.graph i
        simp only [ShoreTyped.parallel, ShoreTyped.parallelSide, Sum.elim_inl]
        rw [degree]
        exact g.legal i
      · have degree := degree_parallel_right g.graph h.graph j
        simp only [ShoreTyped.parallel, ShoreTyped.parallelSide, Sum.elim_inr]
        rw [degree]
        exact h.legal j
  }

/-- Parallel copies pin the same two colours and sum their private
colours independently. -/
theorem table_parallel (g h : NativeNeutralReturn P R side) (x y : Colours r l side) :
    (g.parallel h).table x y = g.table x y * h.table x y := by
  let _ := g.privateFinite
  let _ := h.privateFinite
  let _ := g.edgeFinite
  let _ := h.edgeFinite
  have weights : ShoreTyped.privateMarkWeight P (Sum.elim g.left h.left) (Sum.elim g.right h.right) =
      Sum.elim (ShoreTyped.privateMarkWeight P g.left g.right)
        (ShoreTyped.privateMarkWeight P h.left h.right) := by
    funext v a
    rcases v with (i | j) <;> rcases a with (x | x) <;> rfl
  change (g.typed.parallel h.typed).privateMarkedPhysicalSum P.columnBlock
      (ShoreTyped.privateMarkWeight P (Sum.elim g.left h.left) (Sum.elim g.right h.right))
      (colour side x) (colour side y) = _
  rw [weights, ShoreTyped.privateMarkedPhysicalSum_parallel]
  rfl

/-- The positive power indexed by `k` has `k + 1` copies of the chord. -/
def parallelPowerSucc (g : NativeNeutralReturn P R side) : ℕ → NativeNeutralReturn P R side
  | 0 => g
  | k + 1 => (g.parallelPowerSucc k).parallel g

/-- The `k`-th next parallel power has the table of `g` raised to `k + 1` entrywise. -/
theorem table_parallelPowerSucc (g : NativeNeutralReturn P R side) (k : ℕ) (x y : Colours r l side) :
    (g.parallelPowerSucc k).table x y = g.table x y ^ (k+1) := by
  induction k with
  | zero => simp [parallelPowerSucc]
  | succ k ih => rw [parallelPowerSucc, table_parallel, ih, pow_succ _ (k+1)]

end SymPlGH.TwoSorted.NativeNeutralReturn
