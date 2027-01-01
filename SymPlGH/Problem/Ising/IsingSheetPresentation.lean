module

public import SymPlGH.Problem.DiagonalGauge
public import SymPlGH.Problem.Ising.IsingCharacterCoordinates
public import SymPlGH.Problem.SelectorPresentation

/-!
# Gauged Ising sheet presentations

The Eulerian half is a diagonal gauge of the product of fixed
two-state kernels and a label interaction. Its distinguished sheet
keeps the gauge at the all-zero spin vector. The parent uses the
ordinary two-fibre selector of this half.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingSheet

open SymPlGH.GHStatement
open scoped BigOperators

/-- The spin configurations of a sheet of layers. -/
abbrev Sheet (layers : ℕ) := Fin layers → Fin 2

/-- Number the independent sheet coordinates followed by the label. -/
def colourEquiv (layers labels : ℕ) :
    Fin (2 ^ layers * labels) ≃ Sheet layers × Fin labels :=
  finProdFinEquiv.symm.trans
    ((Fintype.equivFinOfCardEq (show Fintype.card (Sheet layers) = 2 ^ layers by
      simp [Sheet])).symm.prodCongr (Equiv.refl _))

variable {n layers : ℕ} (P : Presentation n)

/-- The product of the normalized two-state interactions. -/
def kernel (weights : Fin layers → P.field.K) : Matrix (Sheet layers) (Sheet layers) P.field.K :=
  fun x y => ∏ i : Fin layers, if x i = y i then 1 else weights i

/-- The sheet kernel is one on the diagonal. -/
@[simp] theorem kernel_self (weights : Fin layers → P.field.K) (x : Sheet layers) :
    kernel P weights x x = 1 := by simp [kernel]

/-- On an even graph the character at a vertex is raised to its
half-degree. A nontrivial coordinate is selected at odd half-degree. -/
def sites (bits : Fin layers → Bool) (degree : ℕ) (i : Fin layers) : Bool :=
  bits i && decide (Odd (degree / 2))

end SymPlGH.IsingSheet
