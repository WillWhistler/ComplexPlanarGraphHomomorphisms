module

public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Group.GroupNamedLeftNeutralCableReadout

/-!
# Unary positive tensor with one physical neutral-cable tail

The left readout is an actual palette gadget. Attaching an actual
positive unary tensor to its negative input gives the first case of
the physical one-tail record construction. The cable ports precede
the surviving physical port in the ordered boundary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Moving a new first slot past a final physical slot preserves the
ordered assignment, with an explicit finite-index cast. -/
theorem cons_snoc_eq_snoc_cons (N : ℕ)
    (x physical : Domain d) (cable : Fin N → Domain d) :
    Fin.cons x (Fin.snoc cable physical) =
      (Fin.snoc (Fin.cons x cable) physical) ∘
        Fin.cast (by omega : (N+1)+1 = (N+1)+1) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
          have hl : (k.succ.castSucc : Fin ((N+1)+1)) =
              (k.castSucc).succ := Fin.ext rfl
          have hr : Fin.cast
              (by omega : (N+1)+1 = (N+1)+1)
              (k.castSucc.succ : Fin ((N+1)+1)) =
              (k.succ).castSucc := Fin.ext rfl
          simp only [Function.comp_apply]
          rw [hl, Fin.cons_succ, Fin.snoc_castSucc,
            hr, Fin.snoc_castSucc, Fin.cons_succ]

end SymPlGH.Bridge
