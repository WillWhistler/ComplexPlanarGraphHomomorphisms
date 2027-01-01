module

public import SymPlGH.Paper.Section17ClosuresAtCut
public import SymPlGH.Evaluation.Ordinary.FermionPairCup
public import SymPlGH.Evaluation.Ordinary.FermionPairLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre

/-!
# Lemma 17.21 (ii) and (iii) in the fibre over the pairs at the fermionic cut

At the fermionic cut the face labels are the pairs `J₀`, and the coordinate spaces are those of the fibre over the
pairs (`cutFibreF`).

* `rowClosuresF`: **for a row `W` of colour wires, odd wires, their reverses and moment lines, the coordinates of a
  map from `W ⊗ U` to `W ⊗ U'` (from `U ⊗ W` to `U' ⊗ W`) with `W` closed on the left (on the right) by its cup and the
  adjoint of the cup are the partial trace of the coordinates of the map over the coordinate space of `W`, summed over
  the face labels of the enclosed face** (Lemma 17.21 (iii), and (ii) for the colour wire with further wires beside
  it and closed on either side): the nested cups of the rows are standard in the fibre over the pairs
  (`RegularFermionFibre.pair_cup_standard`).
* `momentLine_finrank`, `momentLine_unique`: **for each face label `a`, the coordinate space of a moment line between
  `a` and one face label `b` has dimension one, and between `a` and the other face labels it is zero** (Lemma 17.21
  (iii)): the face label `b` is the image of `a` under the permutation of the pairs that the line induces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix OrderedCoordinateMatrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (Palette.statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-- **Closures of rows as partial traces in the fibre over the pairs at the cut**, on both sides, for every row of
letters. -/
def RowClosuresF : Prop :=
  (∀ (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period)) {U U' : Word (Palette.PLetter Lf.period)}
      (T : (cutPalB pd).homSpan (.tensor (rowL x xs) U) (.tensor (rowL x xs) U')) (a c : J₀)
      (i' : (cutFibreF pd R Mv).Idx U' a c) (i : (cutFibreF pd R Mv).Idx U a c),
      (cutFibreF pd R Mv).map (closeLeft (rowCupL pd x xs) T) a c i' i =
        ∑ b, ∑ j : (cutFibreF pd R Mv).Idx (rowL x xs) b a,
          (((cutFibreF pd R Mv).J (rowL x xs) U' b c)ᴴ * (cutFibreF pd R Mv).map T b c *
            (cutFibreF pd R Mv).J (rowL x xs) U b c) ⟨a, (j, i')⟩ ⟨a, (j, i)⟩) ∧
  ∀ (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period)) {U U' : Word (Palette.PLetter Lf.period)}
    (T : (cutPalB pd).homSpan (.tensor U (rowR x xs)) (.tensor U' (rowR x xs))) (a c : J₀)
    (i' : (cutFibreF pd R Mv).Idx U' a c) (i : (cutFibreF pd R Mv).Idx U a c),
    (cutFibreF pd R Mv).map (closeRight (rowCupR pd x xs) T) a c i' i =
      ∑ b, ∑ k : (cutFibreF pd R Mv).Idx (rowR x xs) c b,
        (((cutFibreF pd R Mv).J U' (rowR x xs) a b)ᴴ * (cutFibreF pd R Mv).map T a b *
          (cutFibreF pd R Mv).J U (rowR x xs) a b) ⟨c, (i', k)⟩ ⟨c, (i, k)⟩

/-- **The closures of rows are partial traces in the fibre over the pairs** where the COPY cup of the strand is
standard. -/
theorem rowClosuresF
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))) :
    RowClosuresF pd R Mv :=
  ⟨fun x xs _ _ T a c i' i => CupStandard.map_closeLeft (cutFibreF pd R Mv)
      ((cutFermionFibre pd R Mv).pair_cup_standard _ (rowCupL_standard pd R Pl hA x xs)) T a c i' i,
    fun x xs _ _ T a c i' i => CupStandard.map_closeRight (cutFibreF pd R Mv)
      ((cutFermionFibre pd R Mv).pair_cup_standard _ (rowCupR_standard pd R Pl hA x xs)) T a c i' i⟩

/-- **A moment line has one coordinate at each pair of face labels joined by the permutation of the pairs it
induces**, in the fibre over the pairs at the cut. -/
theorem momentLine_finrank (ℓ : LineLetter Lf.period) (a b : J₀) :
    Module.finrank ℂ ((cutFibreF pd R Mv).Idx (.letter (Ribbon.cutL (CompiledLetter.ofLine ℓ))) a b → ℂ) =
      if b = RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (cutLineR pd R Pl ℓ)
        (cutLineR_card pd R Pl ℓ) a then 1 else 0 := by
  rw [Module.finrank_fintype_fun_eq_card]
  exact RegularFermionFibre.pairLine_card (cutFermionFibre pd R Mv) (cutLineR pd R Pl ℓ) (cutLineR_card pd R Pl ℓ)
    a b

/-- **Lemma 17.21 (iii), the moment lines**: for each face label `a`, the coordinate space of a moment line between
`a` and one face label `b` has dimension one, and between `a` and the other face labels it is zero. -/
theorem momentLine_unique (ℓ : LineLetter Lf.period) (a : J₀) :
    ∃! b : J₀, Module.finrank ℂ ((cutFibreF pd R Mv).Idx (.letter (Ribbon.cutL (CompiledLetter.ofLine ℓ))) a b → ℂ) = 1 ∧
      ∀ c, c ≠ b →
        Module.finrank ℂ ((cutFibreF pd R Mv).Idx (.letter (Ribbon.cutL (CompiledLetter.ofLine ℓ))) a c → ℂ) = 0 := by
  refine ⟨RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (cutLineR pd R Pl ℓ)
    (cutLineR_card pd R Pl ℓ) a, ⟨?_, fun c hc => ?_⟩, fun b hb => ?_⟩
  · rw [momentLine_finrank, if_pos rfl]
  · rw [momentLine_finrank, if_neg hc]
  · by_contra hne
    have h := hb.1
    rw [momentLine_finrank, if_neg hne] at h
    exact zero_ne_one h

end SymPlGH.Paper.Section17
