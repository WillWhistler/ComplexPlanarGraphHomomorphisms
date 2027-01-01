module

public import SymPlGH.Decision.Spaces.Pair.CornerRemainders
public import SymPlGH.Paper.Section44ReductionAppend

/-!
# One reduction for all corners (Theorem 44.4, Steps 1 and 2)

The reduction of a chain word `A ++ B` with `B` strictly increasing is chosen once, in the uncut
category, by the pair data: an isometry `f : P_{A++B} → Z_{zs} P_T` with `T` strictly increasing
and `|zs| ≤ |A|` (`exists_reductionAppend`). Its compression to any corner `o` is an isometry from
the restricted chain word into the word of the compressed central letters followed by the
restricted chain word of `T` (`reductionO_of`). So every corner uses the same list `zs` of central
letters and the same subset `T` (`exists_commonReductionO`), even where the compressed objects are
zero; this is what lets the comparisons of the corners be summed at common sign indices.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

namespace PairSetup

variable {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
  (Pc : Γ → TargetRanges d)

/-- **The compression of a given uncut reduction to the corner `o`** is an isometry from the
restricted chain word into the word of the compressed central letters followed by the restricted
chain word of `T`. -/
theorem reductionO_of (hZ : ∀ l, lact (unitK d o) (Zl l) = ract (unitK d o) (Zl l))
    {w zs T : List Γ} (f : listObj Pc w ⟶ listObj (fun p => Zl (lt p)) zs ⊗ listObj Pc T)
    (hf : IsIsometry (DaggerKaroubi.monoidalDagger d) f) :
    ∃ g : cword o Pc w ⟶ listObj (U.zObj lt) zs ⊗ cword o Pc T,
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) g := by
  have hg : IsIsometry (Corner.dagger (d := d) (o := o))
      (cmpMap o f ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpTensorIncl o _ _) ≫
        cmpWordMap o (fun p => Zl (lt p)) zs ▷ cmp o (listObj Pc T)) :=
    IsIsometry.comp (cmpMap_isometry hf) (IsIsometry.comp
      (IsIsometry.of_unitary (isUnitary_adjoint' (cmpTensorIncl_unitary _
        (lact_eq_ract_listObj (fun p => Zl (lt p)) (fun p => hZ (lt p)) zs))))
      (IsIsometry.whiskerRight (IsIsometry.of_unitary
        (cmpWordMap_unitary (fun p => Zl (lt p)) (fun p => hZ (lt p)) zs)) _))
  refine ⟨fullMap rfl rfl (cmpMap o f ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpTensorIncl o _ _) ≫
      cmpWordMap o (fun p => Zl (lt p)) zs ▷ cmp o (listObj Pc T)) ≫ fullMap rfl (incl_tensor_p _ _) (𝟙 _) ≫
        inclListMap (fun p => cmp o (Zl (lt p))) zs ▷ cword o Pc T, ?_⟩
  exact IsIsometry.comp (fullMap_isometry _ _ hg) (IsIsometry.comp (IsIsometry.of_unitary (fullMap_unitary _ _
    ⟨(Category.id_comp _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _),
      (Category.comp_id _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _)⟩))
    (IsIsometry.whiskerRight (IsIsometry.of_unitary (inclListMap_unitary _ zs)) _))

end PairSetup

/-- **One reduction for all corners**: for a chain word `A ++ B` with `B` strictly increasing there
are a list `zs` of at most `|A|` central letters and a strictly increasing `T` such that at every
corner `o`, for every pair setup of the corner over the compressed central letters, the restricted
chain word embeds isometrically into the word of the compressed central letters `zs` followed by the
restricted chain word of `T`. -/
theorem exists_commonReductionO {Λ : Type} {Zl : Λ → TargetRanges d} {Γ : Type} [Fintype Γ]
    [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d)
    (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p)))
    (A B : List Γ) (hB : B.Pairwise (· < ·)) :
    ∃ zs T : List Γ, T.Pairwise (· < ·) ∧ zs.length ≤ A.length ∧
      ∀ (o : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d o)]
        (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l))),
        (∀ l, lact (unitK d o) (Zl l) = ract (unitK d o) (Zl l)) →
        ∃ g : PairSetup.cword o Pc (A ++ B) ⟶ listObj (U.zObj lt) zs ⊗ PairSetup.cword o Pc T,
          IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) g := by
  obtain ⟨zs, T, f, hf, hT, hzs⟩ := exists_reductionAppend hPD A B hB
  exact ⟨zs, T, hT, hzs, fun o _ U hZ => U.reductionO_of lt Pc hZ f hf⟩

end SymPlGH.Decision.Spaces.Pair
