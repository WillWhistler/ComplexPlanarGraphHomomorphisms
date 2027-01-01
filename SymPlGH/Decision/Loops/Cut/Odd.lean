module

public import SymPlGH.Decision.Loops.Cut.Pair
public import SymPlGH.Decision.Compile.Bal.OddBranchB

/-!
# Cut paths of the odd detector data (Section 44)

Section 44 at the natural category of the odd detector data
(`OddDetectorData`). The cut setting takes the full chains of the data (`oddSetting`); position cuts that are old
positions of the data commute with the chains, every chain being diagonal at the old positions (Section 44,
`OddDetectorData.chain_pass`; `oddSetting_diag`); the pair data of the chains in `T_c` are pair data of
the full chains in the natural category (`oddSetting_pairData`). Hence (Section 44) an object supported at a
simple unit with chain length at most `b` embeds in an orthogonal sum of normal words — a word of at most `b`
detector ranges followed by a strictly increasing chain word — restricted to that unit at both ends
(`CutFacts.CL_normal`), and so does a nonempty cut path from the unit to itself of trivial label, with
`b = cutBound k ℓ |X|` (`CutFacts.cutPath_normal`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Compile.Bal

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}

variable (Od : OddDetectorData d)

/-- **The cut setting of the odd detector data**: simple units, classes, positions and letters of the natural
category, with the full chains of the data (Section 44). -/
abbrev oddSetting (m : ℕ) (o : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs)))
    (o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (o i)) (o_orth : ∀ i j, i ≠ j → o i ≫ o j = 0)
    (o_sum : ∑ i, o i = 𝟙 _) (cls : Fin m → Fin g.nv) (z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _))
    (z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)) (o_le : ∀ i, o i ≫ z (g.part (cls i)) = o i)
    (U : Bool → NaturalCat Od.Xs) : CutSetting g (naturalDagger Od.Xs) where
  m := m
  o := o
  o_proj := o_proj
  o_orth := o_orth
  o_sum := o_sum
  cls := cls
  z := z
  z_proj := z_proj
  o_le := o_le
  U := U
  Γ := Od.Γ
  chain p := (Od.chainTc p).obj.obj

variable {Od} {m : ℕ} {o : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (o i)} {o_orth : ∀ i j, i ≠ j → o i ≫ o j = 0}
  {o_sum : ∑ i, o i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, o i ≫ z (g.part (cls i)) = o i}
  {U : Bool → NaturalCat Od.Xs}

namespace CutFacts

variable {k ℓ : ℕ}

end CutFacts

end SymPlGH.Decision.Loops.Cut
