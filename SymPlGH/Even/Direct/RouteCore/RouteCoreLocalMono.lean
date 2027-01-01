module

public import SymPlGH.Even.Direct.Route.RouteIslandCores

/-!
# The local labels of the island cores with the closure labels counted as local

Lemma 14.37 (the root closure is one more bounded local map before the
row is read). The walk of the probe evaluator reads the closure and the local coupons as local maps
(`isLocalC closeL localL`). Counting the closure labels among the local labels does not change this test
(`isLocalC_closeL_or`), and the enlarged form of an island core with independent leg addresses is kept under any
enlargement of the local labels (`EnlargedCK.mono`, `IslandCoreCK.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **Counting the closure labels as local does not change the local test.** -/
theorem isLocalC_closeL_or (closeL localL : ℕ → Bool) :
    (isLocalC closeL (fun l => closeL l || localL l) : CExpr S → Bool) = isLocalC closeL localL := by
  funext c
  cases c with
  | table l a b =>
      simp only [isLocalC]
      cases closeL l <;> simp
  | _ => rfl

/-- **The enlarged form with independent leg addresses is kept under an enlargement of the local labels.** -/
theorem EnlargedCK.mono {localL localL' stripL leafL : ℕ → Bool} (hl : ∀ l, localL l = true → localL' l = true)
    {U : CExpr S} (h : EnlargedCK localL stripL leafL U) : EnlargedCK localL' stripL leafL U := by
  induction h with
  | node hn _ ih => exact .node (hl _ hn) ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hs _ ih => exact .strip hs ih
  | leaf hf => exact .leaf hf
  | decLeaf hf => exact .decLeaf hf

/-- **An island core with independent leg addresses stays one under an enlargement of the local labels.** -/
theorem IslandCoreCK.mono {closeL localL localL' stripL leafL : ℕ → Bool}
    (hl : ∀ l, localL l = true → localL' l = true) {c : CExpr S} (h : IslandCoreCK closeL localL stripL leafL c) :
    IslandCoreCK closeL localL' stripL leafL c := by
  cases c with
  | comp f U =>
      cases f with
      | table l a b => exact ⟨h.1, h.2.mono hl⟩
      | _ => exact h.elim
  | _ => exact h.elim

end SymPlGH.Record.Direct
