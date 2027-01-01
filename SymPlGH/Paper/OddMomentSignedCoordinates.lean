module

public import SymPlGH.Paper.OddMomentWholeEx
public import SymPlGH.Paper.OddMomentSumWire

/-!
# Lemma 43.6 (a): the wire `Y` has signed coordinates

Section 43. On each minimal projection `c` of the scalars, the sum `Y` of the wires `Z_P` and their duals (the
central letters of the corner of `c`, `wholeSetup`) is dual to itself by the sum of the cups of its summands, and the
ranges of its strings form a scalar calculus. By Theorem 13.32 this calculus has signed coordinates: a unitary super
fibre whose parity is read from the parity projection, so that `Y` is the orthogonal sum of an even part `Y⁺` and an
odd part `Y⁻` (`lemma_43_6_signed_coordinates`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric
attribute [local instance] Corner.monoidal

/-- **Lemma 43.6 (a), signed coordinates**: for the data of Lemma 43.6, on each minimal projection `c` of the
scalars, the orthogonal sum `Y` of the wires `Z_P` and their duals (with the passages of the summands, `OY`) is the
letter of a scalar calculus `V`, dual to itself by central cups, and has signed coordinates: a unitary super fibre
`ω` of the ranges of its strings reading the parity projection as `(1 - γ)/2` and the plus projection as
`(1 + γ)/2`, with `Y = Y⁺ ⊕ Y⁻`, `γ = 1` on the even part `Y⁺` and `γ = -1` on the odd part `Y⁻`, and every wire
whose cups are exchanged by the passage even. -/
theorem lemma_43_6_signed_coordinates (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : HasOrthSums d) {Γ : Type} [Fintype Γ] (Pc : Γ → C)
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hgen : GeneratedByWires d Pc) {Λ : Type} {Zl : Λ → C}
    (Z : CentralLetters Zl d) (lt : Γ → Λ) (c : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d c)] (hc : CentralUnit d c) :
    let U := wholeSetup rows fin ranges sums Pc selfDual hgen Z hc
    ∃ (Y : TargetRanges (Corner.dagger (d := d) (o := c)))
      (OY : OrthDecomp (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := c))) Y
        (Fintype.card (Γ ⊕ Γ))
        (fun k => realizeObj U.Z (U.letterObj (Sum.map lt lt ((Fintype.equivFin (Γ ⊕ Γ)).symm k)))))
      (V : PairSetup (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := c))) (fun _ : Unit => Y)),
      (∀ k W, OY.ι k ▷ W ≫ V.Z.hb () W =
        (rangeHalfBraiding (U.letterObj (Sum.map lt lt ((Fintype.equivFin (Γ ⊕ Γ)).symm k)))).hb W ≫
          W ◁ OY.ι k) ∧
      letI := V.rigid
      ∃ ω : UnitarySuperFibre (CentralRanges V.Z) (DaggerKaroubi.monoidalDagger (centralDagger V.Z)),
        (∀ X, ω.map (V.setting.parity X) = (1 / 2 : ℂ) • (1 - ω.γ X)) ∧
        (∀ X, ω.map (V.setting.plus X) = (1 / 2 : ℂ) • (1 + ω.γ X)) ∧
        (∀ (X : CentralRanges V.Z) (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger V.Z)) X),
          P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) ∧
        V.setting.plus (V.letterObj ()) + V.setting.parity (V.letterObj ()) = 𝟙 _ ∧
        ω.γ (V.posObj ()) = 1 ∧ ω.γ (V.negObj ()) = -1 :=
  PairSetup.exists_sumWire_signed (wholeSetup rows fin ranges sums Pc selfDual hgen Z hc) (Sum.map lt lt) (Equiv.sumComm Γ Γ) (fun i => by cases i <;> rfl)
    (corner_has_orth_sums sums) (targetUnit_scalar fun g hg => hc.corner_scalar g hg)

end SymPlGH.Paper.OddMoment
