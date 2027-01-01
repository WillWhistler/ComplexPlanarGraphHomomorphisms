module

public import SymPlGH.Decision.Compile.Bal.OddCol.CompBridge
public import SymPlGH.Decision.Loops.Cut.Charts

/-!
# The bridges of all simple units to the chosen units of their components

See Section 44. Given, for every simple unit, a chosen unit of its component (`org`, joined
to it, and chosen at itself), every simple unit gets the empty bridge if it is chosen and the cut path of
`compBridges` to its chosen unit otherwise (`allBridges`): bridges of the whole unit, the projections the simple units.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Bridges of the whole unit** as bridges of an original problem with letters `R`, `D`. -/
def ofUnitBridges {κ Λ : Type} (R : κ → C) (D : Λ → C) (ub : UnitBridges d (𝟙 (𝟙_ C))) : Bridges d R D where
  I := ub.I
  fin := ub.fin
  o := ub.o
  o_o := ub.o_o
  Db := ub.Db
  Db' := ub.Db'
  a := ub.a
  e_orth := ub.e_orth
  e_sum := ub.e_sum
  Db_left := ub.Db_left
  Db'_right := ub.Db'_right

/-- The unit of the target ranges at the identity of the tensor unit is the identity. -/
alias unitK_one' := SymPlGH.Decision.Loops.Cut.unitK_one

section All

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (τ : d.toComplexDagger.RowState (𝟙_ C))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)

/-- The index of a simple unit among the bridges of the component of its chosen unit: the empty bridge if it is
chosen, its cut path otherwise. -/
def relIdx (a : Fin Us.m) : Option (Others L Us (org a)) :=
  if h : a = org a then none else some ⟨a, h, horg a⟩

/-- The bridge unit at the origin of `a` and the relative index of `a` is `a`. -/
theorem bunit_relIdx (a : Fin Us.m) : bunit L Us (org a) (relIdx L Us org horg a) = a := by
  unfold relIdx
  split_ifs with h
  · exact h.symm
  · rfl

/-- **The bridges of all simple units** (Section 44): every simple unit with the bridge of the component of
its chosen unit, the projections the simple units, the chosen index of each index its chosen unit. -/
def allBridges : UnitBridges (DaggerKaroubi.monoidalDagger d) (𝟙 (𝟙_ (TargetRanges d))) where
  I := Fin Us.m
  fin := inferInstance
  o := org
  o_o := hfix
  Db a := bDb L Us (org a) (relIdx L Us org horg a)
  Db' a := bDb' L Us (org a) (relIdx L Us org horg a)
  a a := ba L Us (org a) τ (relIdx L Us org horg a)
  e_orth a b hab := by
    rw [ba_proj, ba_proj, bunit_relIdx, bunit_relIdx, unitK_comp, Us.orth _ _ hab, unitK_zero]
  e_sum := by
    simp only [ba_proj, bunit_relIdx]
    rw [unitK_fsum, Us.sum, unitK_one']
  Db_left a := by
    rw [ba_proj]
    exact bDb_lact L Us (org a) (relIdx L Us org horg a)
  Db'_right a := by
    rw [ba_proj]
    exact bDb'_ract L Us (org a) (relIdx L Us org horg a)

end All

end SymPlGH.Decision.Compile.Bal.OddCol
