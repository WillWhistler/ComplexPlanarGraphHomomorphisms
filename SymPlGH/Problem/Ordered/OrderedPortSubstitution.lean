module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Substituting ordered blocks of ports

Substitution contracts one root per inserted disk and preserves the
order of the remaining ports of each disk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGraphDisk

open scoped Classical

variable {C K : Type} [Fintype C] [Field K]
  {conjugate : K →+* K} {tables : Set (Matrix C C K)}

/-- Number the union of the port blocks in order. -/
def blockPins {n : ℕ} (width : Fin n → ℕ) (pins : ∀ i, Fin (width i) → C) :
    Fin (∑ i, width i) → C := fun j =>
  let ij := (finSigmaFinEquiv (n := width)).symm j
  pins ij.1 ij.2

omit [Fintype C] in
/-- The block pin word reads pin `j` of block `i` at the flattened position of `(i, j)`. -/
@[simp] theorem blockPins_at {n : ℕ} (width : Fin n → ℕ)
    (pins : ∀ i, Fin (width i) → C) (i : Fin n) (j : Fin (width i)) :
    blockPins width pins (finSigmaFinEquiv ⟨i,j⟩) = pins i j := by
  exact congrArg (fun p : (i : Fin n) × Fin (width i) => pins p.1 p.2)
    ((finSigmaFinEquiv (n := width)).symm_apply_apply ⟨i,j⟩)

omit [Fintype C] in
/-- The final numbered block is appended to the unchanged earlier blocks. -/
theorem blockPins_splitLast {n : ℕ} (width : Fin (n+1) → ℕ)
    (pins : ∀ i, Fin (width i) → C) :
    blockPins width pins =
      Fin.append (blockPins (width ∘ Fin.castSucc) (fun i => pins i.castSucc))
        (pins (Fin.last n)) ∘ Fin.cast (Fin.sum_univ_castSucc width) := by
  funext r
  obtain ⟨⟨i,j⟩,rfl⟩ := (finSigmaFinEquiv (n := width)).surjective r
  rw [blockPins_at,Function.comp_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i j
  · intro j
    have index :
        Fin.cast (Fin.sum_univ_castSucc width) (finSigmaFinEquiv ⟨Fin.last n,j⟩) =
          Fin.natAdd (∑ i : Fin n, width i.castSucc) j := by
      apply Fin.ext
      simp only [Fin.val_cast,Fin.val_natAdd,finSigmaFinEquiv_apply]
      rfl
    rw [index]
    exact (Fin.append_right _ _ j).symm
  · intro j
    have index :
        Fin.cast (Fin.sum_univ_castSucc width) (finSigmaFinEquiv ⟨i.castSucc,j⟩) =
          Fin.castAdd (width (Fin.last n)) (finSigmaFinEquiv (n := width ∘ Fin.castSucc) ⟨i,j⟩) := by
      apply Fin.ext
      simp only [Fin.val_cast,Fin.val_castAdd,finSigmaFinEquiv_apply]
      rfl
    rw [index,Fin.append_left,blockPins_at]

end SymPlGH.OrderedGraphDisk
