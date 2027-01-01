module

public import SymPlGH.Problem.Spectator.SpectatorWalshSupports
public import SymPlGH.Problem.Placed.PlacedMaskedHadamardForm
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor
public import SymPlGH.Problem.Masked.MaskedNeutralOriginalPlacement

/-!
# The two placed class charts of the odd Walsh block

A single signed tag-one entrance gives both actual masks.
Each shore uses the same class construction, once in the
original presentation and once with the two shores exchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.TwoSorted.UnmarkedUnary
open scoped Classical Matrix

namespace SelectedUnary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- Exchange the original physical shores without changing the
selected value or the live base coordinate. -/
def swapShores (U : SelectedUnary R side) : SelectedUnary R.transpose (!side) where
  gadget := U.gadget.swapShores (fun _ => rfl)
  base := ⟨U.base.val.swap,by rw [shoreSide_swap,U.base.property]⟩
  live := fun killed => U.live ((U.gadget.swapShores_tensor (fun _ => rfl)
    (fun _ => U.base.val)).symm.trans killed)

variable (U : SelectedUnary R true)

/-- The literal right support in the original field. -/
def rightSupport : Finset (Fin r) :=
  Finset.univ.filter fun j => U.gadget.tensor (fun _ => .inr j) ≠ 0

/-- The right support of a selected unary is nonempty. -/
theorem rightSupport_nonempty : U.rightSupport.Nonempty := by
  cases atBase : U.base.val with
  | inl a =>
    have typed := U.base.property
    rw [atBase] at typed
    cases typed
  | inr b =>
    have live := U.live
    rw [atBase] at live
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩⟩

/-- The neutral characteristic table in the original right numbering. -/
def rightMaskTable (U : SelectedUnary R true) (j : Fin r) : P.field.K :=
  if U.gadget.tensor (fun _ => .inr j) = 0 then 0 else 1

/-- The embedded right mask table is the indicator of the right support. -/
theorem rightMaskTable_read (U : SelectedUnary R true) (embed : P.field.K →+* ℂ) (j : Fin r) :
    embed (U.rightMaskTable j) = if j ∈ U.rightSupport then 1 else 0 := by
  by_cases zero : U.gadget.tensor (fun _ => .inr j) = 0 <;> simp [rightMaskTable,rightSupport,zero]

/-- Keep the actual grade-zero support indicator in that numbering. -/
theorem nonempty_rightMask (U : SelectedUnary R true) (resources : U.FlatSupportResources) :
    Nonempty (PlacedUnaryField R true 0 (U.rightMaskTable ∘ rightUnaryIndex)) := by
  obtain ⟨placed⟩ := resources.mask
  have same : (fun x : Colour l r true =>
      if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1) = U.rightMaskTable ∘ rightUnaryIndex := by
    funext x
    rcases x with ⟨a | b,typed⟩
    · cases typed
    · rfl
  exact ⟨same ▸ placed⟩

end SelectedUnary

open SymPlGH.TwoSorted.SelectedUnary

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace Spectator

open SymPlGH.TwoSorted.TwinPhaseCompletionData

variable {D : FramedProductData P R} {entry : ℕ}
  (C : FramedCyclicPresentation D entry)

end Spectator
end SymPlGH.TwoSorted
