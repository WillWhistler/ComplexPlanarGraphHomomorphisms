module

public import SymPlGH.Problem.Native.NativeRailPieceAddress
public import Mathlib.Logic.Equiv.Prod

/-!
# Split numbered rail assignments by their physical addresses

The shared vertices occur before the private piece blocks.
Within each private block the local numbering is unchanged.
Both shore lists are read at their actual vertex numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPlacement

open scoped BigOperators

/-- The vertex numbering with a shared prefix followed by one
consecutive private block per coupon. -/
def seamAddressNumbering (shared : ℕ) {n : ℕ} (width : Fin n → ℕ) :
    (Fin shared ⊕ (i : Fin n) × Fin (width i)) ≃ Fin (shared + ∑ i, width i) :=
  ((Equiv.refl (Fin shared)).sumCongr (finSigmaFinEquiv (n := width))).trans finSumFinEquiv

/-- Shared seam addresses are numbered first. -/
@[simp] theorem seamAddressNumbering_shared (shared : ℕ) {n : ℕ} (width : Fin n → ℕ) (i : Fin shared) :
    (seamAddressNumbering shared width (.inl i)).val = i.val := rfl

def oneShore {V W I C : Type} {A : I → Type}
    (number : W ⊕ (Σ i, A i) ≃ V) :
    (V → C) ≃ (W → C) × ((i : I) → A i → C) :=
  (number.symm.arrowCongr (Equiv.refl C)).trans
    ((Equiv.sumArrowEquivProdArrow W (Σ i, A i) C).trans
      ((Equiv.refl (W → C)).prodCongr (Equiv.piCurry (fun _ _ => C))))

variable {l r L R : ℕ} {I W Z : Type} {A B : I → Type}
variable (left : W ⊕ (Σ i, A i) ≃ Fin L) (right : Z ⊕ (Σ i, B i) ≃ Fin R)

/-- Read seam colours once and keep one pair of private colour
assignments for each piece. This uses no support or nonempty-colour
assumptions. -/
def numberedAssignmentChart :
    ((Fin L → Fin l) × (Fin R → Fin r)) ≃
      ((W → Fin l) × (Z → Fin r)) × ((i : I) → ((A i → Fin l) × (B i → Fin r))) :=
  ((oneShore left).prodCongr (oneShore right)).trans
    ((Equiv.prodProdProdComm (W → Fin l) ((i : I) → A i → Fin l)
        (Z → Fin r) ((i : I) → B i → Fin r)).trans
      ((Equiv.refl ((W → Fin l) × (Z → Fin r))).prodCongr
        (Equiv.arrowProdEquivProdArrow I (fun i => A i → Fin l) (fun i => B i → Fin r)).symm))

variable (f : (Fin L → Fin l) × (Fin R → Fin r))

/-- The chart reads left seam colours at their addresses. -/
@[simp] theorem numberedAssignmentChart_leftSeam (w : W) :
    (numberedAssignmentChart left right f).1.1 w = f.1 (left (.inl w)) := rfl

/-- The chart reads right seam colours at their addresses. -/
@[simp] theorem numberedAssignmentChart_rightSeam (w : Z) :
    (numberedAssignmentChart left right f).1.2 w = f.2 (right (.inl w)) := rfl

/-- The chart reads left private colours at their addresses. -/
@[simp] theorem numberedAssignmentChart_leftPrivate (i : I) (v : A i) :
    ((numberedAssignmentChart left right f).2 i).1 v = f.1 (left (.inr ⟨i,v⟩)) := rfl

/-- The chart reads right private colours at their addresses. -/
@[simp] theorem numberedAssignmentChart_rightPrivate (i : I) (v : B i) :
    ((numberedAssignmentChart left right f).2 i).2 v = f.2 (right (.inr ⟨i,v⟩)) := rfl

end SymPlGH.TwoSorted.NativeRailPlacement
