module

public import SymPlGH.Paper.OddMomentSquaresFormalSums
public import SymPlGH.Paper.OddMomentSignedCoordinates

/-!
# Lemma 43.6 in full

Section 43, Lemma 43.6 for a family of maps between strings of wires, with formal sums: the conclusions of
`lemma_43_6_strings_formal` together with the clause of (a) that, on each minimal projection of the scalars, the
wire `Y` (the sum of the wires `Z_P` and their duals) has signed coordinates and is the sum of an even part `Y⁺` and
an odd part `Y⁻` (`lemma_43_6_signed_coordinates`).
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
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Symmetric
open scoped Matrix Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal
attribute [local instance] IdempotentCompletion.symmetric

local notation "RE" => TargetRanges (SymPlGH.Evaluation.Odd.Detectors.Envelope.monoidalDagger d)
local notation "dR" => DaggerKaroubi.monoidalDagger (SymPlGH.Evaluation.Odd.Detectors.Envelope.monoidalDagger d)

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Lemma 43.6, squares reduce, in full** (Section 43), for a family of maps between strings of wires (`G`)
generated, as to its wires, by finitely many self-dual wires `P` (`Pc`, `selfDual`, `hgen`), with wires `Z_P`
(`Zl (lt P)`) that every wire passes by unitary maps commuting with the family (`Z`) and isometries `P P → Z_P P`
(`hPD`), the sums being formal (`TargetRanges` of `Mat_ C`). On each minimal projection of the scalars the sum `Y` of
the wires `Z_P` and their duals has signed coordinates and is the sum of an even part `Y⁺` and an odd part `Y⁻`;
and the remaining conclusions of (a) to (c) hold: the wires `Z_P` and their duals with balanced cups, the signed
alphabet of their sum, the wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` and its dual, every wire the range of a projection on a finite
sum of standard strings, and (a) to (c) with the passages of the wires `Z` and their duals. -/
theorem lemma_43_6_printed_full (G : BimFunctor d F) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C)
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hgen : ∀ X : C, ∃ (w : List Γ) (ι : X ⟶ listObj Pc w), ι ≫ d.adjoint ι = 𝟙 X) {Λ : Type} {Zl : Λ → C}
    (Z : CentralLetters Zl d) (lt : Γ → Λ) (hPD : PairData d Pc (fun p => Zl (lt p))) :
    -- (a): the wire `Y` has signed coordinates on each minimal projection of the scalars
    (∀ (c : 𝟙_ RE ⟶ 𝟙_ RE) [Fact (UnitProj dR c)] (hc : CentralUnit dR c),
      let U := wholeSetup (envRows G) (envFin G) envRanges envRangeSums (envPc d Pc) (envSelfDual selfDual)
        (envGen hgen) (envZ Z) hc
      ∃ (Y : TargetRanges (Corner.dagger (d := dR) (o := c)))
        (OY : OrthDecomp (DaggerKaroubi.monoidalDagger (Corner.dagger (d := dR) (o := c))) Y
          (Fintype.card (Γ ⊕ Γ))
          (fun k => realizeObj U.Z (U.letterObj (Sum.map lt lt ((Fintype.equivFin (Γ ⊕ Γ)).symm k)))))
        (V : PairSetup (DaggerKaroubi.monoidalDagger (Corner.dagger (d := dR) (o := c))) (fun _ : Unit => Y)),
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
          ω.γ (V.posObj ()) = 1 ∧ ω.γ (V.negObj ()) = -1) ∧
    ((∀ (c : 𝟙_ RE ⟶ 𝟙_ RE) [Fact (UnitProj dR c)] (hc : CentralUnit dR c),
      ∃ S : StandardPairs (Corner.dagger (d := dR) (o := c)),
        SquaresReducePrinted
          (genSetup (Corner.rowState (envRows G)) (Corner.finiteDimensional (envFin G))
            (corner_unit_ne hc.ne_zero) (fun f hf => hc.corner_scalar f hf)
            (centralWithDuals (cmpLetters c (rangeLetters dR (envZ Z))) S)
            (withDualsDuals (cmpLetters c (rangeLetters dR (envZ Z))) S))
          (Sum.map lt lt) (corner_has_orth_sums envRangeSums) (fun p => cmp c (incl dR (envPc d Pc p)))
          Sum.inl) ∧
    ∃ (n : ℕ) (o : Fin n → (𝟙_ RE ⟶ 𝟙_ RE)) (ho : ∀ κ, CentralUnit dR (o κ)),
      (∀ κ κ', κ ≠ κ' → o κ ≫ o κ' = 0) ∧ ∑ κ, o κ = 𝟙 (𝟙_ RE) ∧
      letI : ∀ κ, Fact (UnitProj dR (o κ)) := fun κ => ⟨(ho κ).proj⟩
      ∃ (hsep : CornerSep o) (hall : ∀ X : TargetRanges dR, SymRange dR (oSum o) X),
        let U := fun κ => wholeSetup (envRows G) (envFin G) envRanges envRangeSums (envPc d Pc)
          (envSelfDual selfDual) (envGen hgen) (envZ Z) (ho κ)
        let Sa := wholeSigned hsep envRangeSums U (Sum.map lt lt)
        -- (a): the letters `Z_P` and their duals with balanced cups
        (∀ p, ∃ (w : liftS (incl dR (envZl d Zl (lt p))) (hall _) ⟶ Sa.z (.inl p))
            (Q : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o)))
              (liftS (incl dR (envZl d Zl (lt p))) (hall _)))
            (Q' : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))) (Sa.z (.inl p)))
            (w' : Q.dual ⟶ Q'.dual),
          IsUnitary (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))) w ∧
          IsUnitary (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))) w' ∧ Q'.dual = Sa.z (.inr p) ∧
          Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger dR (oSum o))))
            (symRowState (envRows G) (𝟙_ (SymRanges dR (oSum o))))) Q ∧
          Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger dR (oSum o))))
            (symRowState (envRows G) (𝟙_ (SymRanges dR (oSum o))))) Q' ∧
          Q.s ≫ (w ⊗ₘ w') = Q'.s ∧ Q.r ≫ (w' ⊗ₘ w) = Q'.r) ∧
        -- (a): the even and the odd parts, and the odd wire `Y⁻`
        (∀ i, Sa.pos i = wObj hsep envRangeSums (fun κ => realizeObj (U κ).Z ((U κ).posObj (Sum.map lt lt i))) ∧
          Sa.neg i = wObj hsep envRangeSums (fun κ => realizeObj (U κ).Z ((U κ).negObj (Sum.map lt lt i))) ∧
          ∀ κ, (letI := (U κ).rigid
            (U κ).setting.parity ((U κ).posObj (Sum.map lt lt i)) = 0 ∧
              (U κ).setting.plus ((U κ).negObj (Sum.map lt lt i)) = 0)) ∧
        Sa.L = wObj hsep envRangeSums (fun κ => (U κ).Lobj (Sum.map lt lt) (corner_has_orth_sums envRangeSums)) ∧
        -- (a): `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻`
        (∃ u : 𝟙_ (TargetRanges (symDagger dR (oSum o))) ⟶ Sa.D,
          u ≫ (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))).adjoint u = 𝟙 _ ∧
          (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))).adjoint u ≫ u +
            ∑ i, (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))).adjoint (Sa.posD i) ≫ Sa.posD i +
            ∑ i, ∑ j, (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))).adjoint (Sa.nnD i j) ≫ Sa.nnD i j =
              𝟙 _) ∧
        -- (b): every wire
        (∀ X : TargetRanges (symDagger dR (oSum o)),
          ∃ bl : List (Block (remSigned Sa fun p => liftS (incl dR (envPc d Pc p)) (hall _))
              (wholeEx hsep envRangeSums U (Sum.map lt lt)) X),
            IsIsometryList (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))) bl) ∧
        -- (a) to (c) with the passages of the wires `Z` and their duals
        SquaresReduceSigned (DaggerKaroubi.monoidalDagger (symDagger dR (oSum o))) Sa
          (wholeEx hsep envRangeSums U (Sum.map lt lt))
          (wholeExLetters hsep envRangeSums U (Sum.map lt lt)) (wholeExPair hsep envRangeSums U (Sum.map lt lt)).r
          (wholeExPair hsep envRangeSums U (Sum.map lt lt)).s
          (fun p => liftS (incl dR (envPc d Pc p)) (hall _))) :=
  ⟨fun c _ hc => lemma_43_6_signed_coordinates (envRows G) (envFin G) envRanges envRangeSums (envPc d Pc)
      (envSelfDual selfDual) (envGen hgen) (envZ Z) lt c hc,
    lemma_43_6_strings_formal G Pc selfDual hgen Z lt hPD⟩

end SymPlGH.Paper.OddMoment
