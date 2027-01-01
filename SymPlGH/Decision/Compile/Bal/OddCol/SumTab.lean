module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumRz
public import SymPlGH.Decision.Compile.Bal.OddCol.NatFits
public import SymPlGH.Decision.Compile.Bal.OddCol.NatComp
public import SymPlGH.Decision.Compile.Bal.OddCol.NatGens

/-!
# The listed generators of the graded table at the cut letters (Lemma 43.2)

Lemma 43.2 (the generators of the sharp data) with Section 44 and Theorem 44.4:
the listed generators of the sharp data are the generators of the sharp data (`listedGens_sharpList`), and the word
functor of the named objects carries the listed generators of the shape to the listed generators of the balanced
data with outer letters (`gTab_hEq`, the hypothesis `hEq` of `cutTab`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Listed generators -/

section Listed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- **The listed generators of a list are its members.** -/
theorem listedGens_eq_mem (Gs : List (Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) :
    listedGens Gs = fun X Y => {f | (⟨X, Y, f⟩ : Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) ∈ Gs} :=
  funext fun _ => funext fun _ => Set.ext fun _ => List.mem_iff_getElem.symm

end Listed

/-! ### The listed generators carried into the balanced data -/

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob' : List (natRanges Od))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- **The word functor of the named objects carries the listed generators of the shape to the listed generators of
the balanced data with outer letters** (Theorem 44.4; the hypothesis `hEq` of `cutTab`). -/
theorem gTab_hEq :
    mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)) =
      listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs) :=
  mapGens_gΨ_listed Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv fun g _ _ h₁ h₂ =>
    natExtΦ_map_shape Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv g h₁ h₂

end Carried

end SymPlGH.Decision.Compile.Bal.OddCol
