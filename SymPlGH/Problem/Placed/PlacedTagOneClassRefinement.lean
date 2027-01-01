module

public import SymPlGH.Problem.Masked.MaskedHadamardClassRefinement
public import SymPlGH.Problem.Spectator.SpectatorWalshClassCharts

/-!
# Class refinement of the placed support pair

The mark and its actual single-edge response give both support sets.
The chosen shore of the mark only decides which form reads the
Hadamard matrix and which reads its transpose.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.Spectator.PlacedTagOneSupportPair

open Matrix SymPlGH.TwoSorted.SelectedUnary SymPlGH.TwoSorted.UnmarkedUnary
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (pair : PlacedTagOneSupportPair R) (embed : P.field.K →+* ℂ)

local notation "V" => (Matrix.of fun a b : Fin q => embed (P.block a b))
local notation "S" => pair.right.rightSupport
local notation "T" => pair.left.swapShores.rightSupport

private theorem leftSupport_iff (i : Fin q) :
    i ∈ T ↔ pair.left.gadget.tensor (fun _ => Sum.inl i) ≠ 0 := by
  have read := pair.left.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inl i)
  change pair.left.swapShores.gadget.tensor (fun _ => Sum.inr i) = _ at read
  simp only [SelectedUnary.rightSupport,Finset.mem_filter,Finset.mem_univ,true_and,read]
  exact Iff.rfl

private theorem rightSupport_iff (i : Fin q) :
    i ∈ S ↔ pair.right.gadget.tensor (fun _ => Sum.inr i) ≠ 0 := by
  simp only [SelectedUnary.rightSupport,Finset.mem_filter,Finset.mem_univ,true_and]

end SymPlGH.TwoSorted.Spectator.PlacedTagOneSupportPair
