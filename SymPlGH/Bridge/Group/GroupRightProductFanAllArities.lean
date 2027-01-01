module

public import SymPlGH.Bridge.Group.GroupRightProductFanExtend
public import SymPlGH.Bridge.Group.GroupRightProductFanTernaryActual
public import SymPlGH.Bridge.Group.GroupActualInversionTurnCycle
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
/-!
# Every positive arity of the right group-product fan

The named ternary product fan and the named unit inversion cup generate
all product-fan arities at least three. Each extension uses two actual
adjacent closures and preserves the exact clockwise table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Fintype G] [Field F] {d : ℕ}

/-- Transport the arity index of an actual ordered product fan. -/
def ActualRightGroupProductFan.castArity
    {palette : Palette F d} {basis : G ≃ Domain d}
    {n m : ℕ} (fan : ActualRightGroupProductFan palette basis n)
    (h : n = m) : ActualRightGroupProductFan palette basis m := by
  cases h
  exact fan

/-- One physical product-fan extension using a supplied unit inversion
cup and a supplied ternary product fan. -/
def ActualRightGroupProductFan.extend
    (palette : Palette F d) (basis : G ≃ Domain d)
    (a : ℕ) (ha : 0 < a)
    (fan : ActualRightGroupProductFan palette basis (a+1))
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hcup : ∀ assignment,
      cup.sourceValue assignment =
        if basis.symm (assignment 0) *
            basis.symm (assignment 1) = 1 then 1 else 0)
    (ternary : ActualRightGroupProductFan palette basis 3) :
    ActualRightGroupProductFan palette basis (a+2) where
  boundary := rightFanExtend a ha palette fan.boundary cup ternary.boundary
  table := by
    intro assignment
    exact rightFanExtend_groupProductTable palette basis a ha
      fan.boundary cup ternary.boundary
      fan.table hcup ternary.table assignment

/-- Iterate the physical extension from arity three. -/
def ActualRightGroupProductFan.grow
    (palette : Palette F d) (basis : G ≃ Domain d)
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hcup : ∀ assignment,
      cup.sourceValue assignment =
        if basis.symm (assignment 0) *
            basis.symm (assignment 1) = 1 then 1 else 0)
    (ternary : ActualRightGroupProductFan palette basis 3) :
    (steps : ℕ) →
      ActualRightGroupProductFan palette basis (steps+3)
  | 0 => ternary
  | steps+1 =>
      let previous := ActualRightGroupProductFan.grow
        palette basis cup hcup ternary steps
      have hprevious : steps+3 = (steps+2)+1 := by omega
      have hnext : (steps+2)+2 = (steps+1)+3 := by omega
      hnext ▸ (previous.castArity hprevious).extend
        palette basis (steps+2) (by omega) cup hcup ternary

end SymPlGH.Bridge
