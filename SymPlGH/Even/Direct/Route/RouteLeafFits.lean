module

public import SymPlGH.Even.Direct.TD.TDWalkConds

/-!
# A condition at a leaf is a condition at every node of the leaf

See Lemma 14.37. A leaf has no node below it, so a condition holding at a leaf holds at every node of the
leaf (`nodesFit_of_isLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Leaf

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- **A condition at a leaf holds at every node of the leaf.** -/
theorem nodesFit_of_isLeaf {Q : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S), IsLeafC s → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H), Q s y off ρ → NodesFit outP Q s y off ρ
  | .comp _ _, hs, _, _, _, _ => hs.elim
  | .tensor _ _, hs, _, _, _, _ => hs.elim
  | .occ _, _, _, _, _, h => h
  | .read _, _, _, _, _, h => h
  | .select _, _, _, _, _, h => h
  | .table _ _ _, _, _, _, _, h => h
  | .identity _, _, _, _, _, h => h
  | .cup _, _, _, _, _, h => h
  | .cap _, _, _, _, _, h => h

end Leaf

end SymPlGH.Record.Direct
