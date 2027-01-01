module

public import PlanarHom.FisherMonotonePath
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Consecutive blocks in a refined incidence path

The size data identify exactly which consecutive sites carry one
colour. Equality on segments in a block fixes a single colour for
that block. The blocks retain their literal numbers of ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.Fisher
open scoped BigOperators Classical

variable {k n : ℕ} (size : Fin k → ℕ) (total : (∑ i, size i) = n)

/-- The positions of the path numbered block by block. -/
def vertexPathBlockIndex : (Σ i, Fin (size i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr total)

/-- The block of a position on the path. -/
def vertexPathBlock (p : Fin n) : Fin k := ((vertexPathBlockIndex size total).symm p).1

/-- The block of the `j`-th position of block `i` is `i`. -/
@[simp] theorem vertexPathBlock_at (i : Fin k) (j : Fin (size i)) :
    vertexPathBlock size total (vertexPathBlockIndex size total ⟨i,j⟩) = i := by
  simp [vertexPathBlock]

private theorem vertexPathBlock_successor (i : Fin k) (a b : Fin (size i))
    (next : a.val+1 = b.val) :
    ∃ e : Fin (n-1),
      pathSource e = vertexPathBlockIndex size total ⟨i,a⟩ ∧
      pathTarget e = vertexPathBlockIndex size total ⟨i,b⟩ := by
  let x := vertexPathBlockIndex size total ⟨i,a⟩
  let y := vertexPathBlockIndex size total ⟨i,b⟩
  have succ : x.val + 1 = y.val := by
    simp only [x,y,vertexPathBlockIndex,Equiv.trans_apply,finCongr_apply,Fin.val_cast,finSigmaFinEquiv_apply]
    omega
  refine ⟨⟨x.val,by have hy := y.isLt; omega⟩,rfl,Fin.ext succ⟩

/-- Equality on the internal links is exactly the condition of
being constant on each block of the incidence path. -/
theorem vertexPathBlocks_constant {C : Type} (positive : ∀ i, 0 < size i)
    (read : Fin n → C) :
    (∀ e : Fin (n-1), vertexPathBlock size total (pathSource e) =
        vertexPathBlock size total (pathTarget e) → read (pathSource e) = read (pathTarget e)) ↔
      ∃ colour : Fin k → C, read = colour ∘ vertexPathBlock size total := by
  constructor
  · intro agree
    let colour (i : Fin k) := read (vertexPathBlockIndex size total ⟨i,⟨0,positive i⟩⟩)
    have constant (i : Fin k) (j : ℕ) (bound : j < size i) :
        read (vertexPathBlockIndex size total ⟨i,⟨j,bound⟩⟩) = colour i := by
      induction j with
      | zero => rfl
      | succ j ih =>
        obtain ⟨e,source,target⟩ := vertexPathBlock_successor size total i
          ⟨j, Nat.lt_of_succ_lt bound⟩ ⟨j+1,bound⟩ rfl
        have same : vertexPathBlock size total (pathSource e) =
            vertexPathBlock size total (pathTarget e) := by
          rw [source,target,vertexPathBlock_at,vertexPathBlock_at]
        have eq := agree e same
        rw [source,target] at eq
        exact eq.symm.trans (ih (Nat.lt_of_succ_lt bound))
    refine ⟨colour,funext fun p => ?_⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (vertexPathBlockIndex size total).surjective p
    rw [Function.comp_apply,vertexPathBlock_at]
    exact constant i j.val j.isLt
  · rintro ⟨colour,rfl⟩ e same
    exact congrArg colour same

/-- Agreement at consecutive sites identifies the classes of every
nonempty pair of blocks. -/
theorem vertexPathBlocks_allEq {C : Type} (positive : ∀ i, 0 < size i)
    (read : Fin k → C)
    (links : ∀ e : Fin (n-1), read (vertexPathBlock size total (pathSource e)) =
      read (vertexPathBlock size total (pathTarget e))) : ∀ i j, read i = read j := by
  intro i j
  let position (index : Fin k) :=
    vertexPathBlockIndex size total ⟨index,⟨0,positive index⟩⟩
  have nPos : 0 < n := Nat.zero_lt_of_lt (position i).isLt
  let atSite (v : Fin n) := read (vertexPathBlock size total v)
  have fromStart (v : ℕ) (bound : v < n) : atSite ⟨v,bound⟩ = atSite ⟨0,nPos⟩ := by
    induction v with
    | zero => rfl
    | succ v ih =>
      let step : Fin (n-1) := ⟨v,by omega⟩
      exact (links step).symm.trans (ih (by omega))
  have equal := (fromStart (position i).val (position i).isLt).trans
    (fromStart (position j).val (position j).isLt).symm
  simpa only [atSite,position,Fin.eta,vertexPathBlock_at] using equal

end SymPlGH
