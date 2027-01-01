module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsX
public import SymPlGH.Evaluation.Ordinary.Palette.StateZMaps
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceDualVac
public import SymPlGH.Evaluation.Ordinary.Palette.StateXNeutralRight
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The maps of the source relations at the cut

Theorem 17.23 (realized words: for a role `h : S → T` the matrix `i_T h i_S^*` between the whole
words is used), Lemma 17.20. The palette of the assembly at the cut is read through the
palette of the record on its realized words (`cutReadingB` is a restriction of `stateZReading`, `cutReadingB_G_eq`),
whose maps include the maps of the palette with field lines on states between words of compiled letters, read along
the equalities of the letters (`cutZMap`, `stateZReading_G_cutZMap`). On the letters at the cut the right action
through the split, the left action, the read projection and the edge of the reading, in the ranges of the letters,
read as those maps (`cutG_rightAct_gen`, `cutG_leftAct_gen`, `cutG_proj_gen`, `cutG_edge_gen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The edge of an odd strand as a map of the palette. -/
def edgeXH (o : Bool) :
    (statePalette P words).homSpan (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read' (edgeDiagS P words o), (statePalette P words).read_mem _⟩

/-- The read projection of an odd strand as a map of the palette. -/
def projXH (o : Bool) :
    (statePalette P words).homSpan (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read' (projDiagX P words o), (statePalette P words).read_mem _⟩

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter stateGenH codeFree)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))

open scoped Notation.PD_PW

/-! ## Maps of the palette with field lines on states at the cut -/

/-- **A map of the palette with field lines on states as a map of the palette of the record at the cut**, read along
equalities of its words with words of compiled letters. -/
def cutZMap {X Y X' Y' : Word (PLetter Lf.period)} (hX : X' = X) (hY : Y' = Y) (hX' : codeFree X')
    (hY' : codeFree Y') (A : (statePalette (PD) (PW)).homSpan X Y) : (stateZPalette (PD) (PW) pd.Z).homSpan X' Y' :=
  Palette.zS pd.Z hX' hY' (Palette.castMap hX hY A)

/-- The refined reading of a cast map is the reading of the map. -/
theorem stateZReading_G_cutZMap {X Y X' Y' : Word (PLetter Lf.period)} (hX : X' = X) (hY : Y' = Y)
    (hX' : codeFree X') (hY' : codeFree Y') (A : (statePalette (PD) (PW)).homSpan X Y) :
    (stateZReading pd.Z R).G (cutZMap pd hX hY hX' hY' A) =
      Palette.inclW pd.Z R X' hX' ≫ R.G (Palette.castMap hX hY A) ≫ Palette.outW pd.Z R Y' hY' :=
  Palette.stateZReading_G_zS pd.Z R hX' hY' _

/-- A map of the palette of the assembly at the cut as a map of the palette of the record on its realized words. -/
abbrev cutToZ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) :
    (stateZPalette (PD) (PW) pd.Z).homSpan X Y :=
  ⟨f.1, subPalette_homSpan_le _ _ _ _ _ (subPalette_homSpan_le _ _ _ _ _ f.2)⟩

/-- The cut reading of a map is the refined reading of its image. -/
theorem cutReadingB_G_eq {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) :
    (cutReadingB pd R).G f = (stateZReading pd.Z R).G (cutToZ pd f) :=
  rfl

/-! ## The letters at the cut as compiled letters -/

/-- Equal compiled letters give equal letter words. -/
theorem cutLetter_eq {c e : CompiledLetter Lf.period} (h : c = e) :
    (Word.letter (some c) : Word (PLetter Lf.period)) = .letter (some e) := by rw [h]

/-- Equal compiled letters give equal two-letter words. -/
theorem cutTensor_eq {c e c' e' : CompiledLetter Lf.period} (h : c = e) (h' : c' = e') :
    (Word.tensor (.letter (some c)) (.letter (some c')) : Word (PLetter Lf.period)) =
      .tensor (.letter (some e)) (.letter (some e')) := by rw [h, h']

/-- A compiled letter word is code-free. -/
theorem codeFree_letter (c : CompiledLetter Lf.period) : codeFree (Word.letter (some c) : Word (PLetter Lf.period)) :=
  Option.some_ne_none _

/-- A word of two compiled letters is code-free. -/
theorem codeFree_tensor (c c' : CompiledLetter Lf.period) :
    codeFree (Word.tensor (.letter (some c)) (.letter (some c')) : Word (PLetter Lf.period)) :=
  ⟨Option.some_ne_none _, Option.some_ne_none _⟩

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- The word inclusion of a compiled letter is its cut inclusion. -/
theorem cutInclW_letter (c : CompiledLetter Lf.period) :
    Palette.inclW pd.Z R (.letter (some c)) (codeFree_letter c) = cutIncl pd R c :=
  Category.comp_id _

/-- The word outclusion of a compiled letter is its cut outclusion. -/
theorem cutOutW_letter (c : CompiledLetter Lf.period) :
    Palette.outW pd.Z R (.letter (some c)) (codeFree_letter c) = cutOut pd R c :=
  Category.id_comp _

/-- **The right action through the split on an odd letter at the cut, at letters equal to the compiled ones.** -/
theorem cutG_rightAct_gen (o : Bool) (cx : CompiledLetter Lf.period) (hx : cx = .odd o)
    (ca : CompiledLetter Lf.period) (ha : ca = .even) :
    ((cutReadingB pd R).e _ _).hom ≫ (DaggerKaroubi.monoidalDagger d).adjoint
        (conjAt12 pd R cx _ hx cx _ hx ca _ ha (Palette.splitReadX _ _ R o)) =
      (stateZReading pd.Z R).G (cutZMap pd (cutTensor_eq hx ha) (cutLetter_eq hx) (codeFree_tensor cx ca)
        (codeFree_letter cx) (Palette.rightActH (PD) (PW) o)) := by
  subst hx ha
  have hG : R.G (Palette.rightActH (PD) (PW) o) =
      (DaggerKaroubi.monoidalDagger d).adjoint
        (R.diag (fun g => stateGenH (PD) (PW) g) (Palette.splitDiagS (PD) (PW) o)) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH (PD) (PW) g) (.adjoint (Palette.splitDiagS (PD) (PW) o)))
  rw [stateZReading_G_cutZMap, Palette.castMap_rfl,
    Palette.inclW_tensor pd.Z R _ _ (codeFree_letter _) (codeFree_letter _), cutInclW_letter, cutInclW_letter,
    cutOutW_letter, adjoint_conj12, hG,
    Palette.splitReadX, (DaggerKaroubi.monoidalDagger d).adjoint_comp, R.e_unitary]
  simp only [Category.assoc]
  rfl

/-- **The left action on an odd letter at the cut, at letters equal to the compiled ones.** -/
theorem cutG_leftAct_gen (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx : CompiledLetter Lf.period)
    (hx : cx = .odd o) :
    ((cutReadingB pd R).e _ _).hom ≫ conjAt21 pd R ca _ ha cx _ hx cx _ hx (Palette.leftReadX _ _ R o) =
      (stateZReading pd.Z R).G (cutZMap pd (cutTensor_eq ha hx) (cutLetter_eq hx) (codeFree_tensor ca cx)
        (codeFree_letter cx) (Palette.leftActH (PD) (PW) o)) := by
  subst hx ha
  have hG : R.G (Palette.leftActH (PD) (PW) o) =
      R.diag (fun g => stateGenH (PD) (PW) g) (Palette.leftActDiag (PD) (PW) o) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH (PD) (PW) g) (Palette.leftActDiag (PD) (PW) o))
  have hc : conjAt21 pd R .even .even rfl (.odd o) (.odd o) rfl (.odd o) (.odd o) rfl (Palette.leftReadX _ _ R o) =
      (cutIncl pd R .even ⊗ₘ cutIncl pd R (.odd o)) ≫ Palette.leftReadX _ _ R o ≫ cutOut pd R (.odd o) := rfl
  rw [stateZReading_G_cutZMap, Palette.castMap_rfl,
    Palette.inclW_tensor pd.Z R _ _ (codeFree_letter _) (codeFree_letter _), cutInclW_letter, cutInclW_letter,
    cutOutW_letter, hG, hc, Palette.leftReadX]
  simp only [Category.assoc]
  rfl

/-- **The read projection of an odd letter at the cut, at a letter equal to the compiled one.** -/
theorem cutG_proj_gen (o : Bool) (cx : CompiledLetter Lf.period) (hx : cx = .odd o) :
    cutInclAt pd R cx _ hx ≫ (Palette.pairOpenR _ _ R o ≫ Palette.pairCloseR _ _ R o) ≫ cutOutAt pd R cx _ hx =
      (stateZReading pd.Z R).G (cutZMap pd (cutLetter_eq hx) (cutLetter_eq hx) (codeFree_letter cx)
        (codeFree_letter cx) (Palette.projXH (PD) (PW) o)) := by
  subst hx
  have hG : R.G (Palette.projXH (PD) (PW) o) = Palette.pairOpenR _ _ R o ≫ Palette.pairCloseR _ _ R o :=
    ((R.G_congr rfl).trans (R.G_read' (fun g => stateGenH (PD) (PW) g) (Palette.projDiagX (PD) (PW) o))).trans
      (Palette.projDiagX_read _ _ R o)
  rw [stateZReading_G_cutZMap, Palette.castMap_rfl, cutInclW_letter, cutOutW_letter, hG]
  rfl

/-- **The edge of an odd letter at the reading, in the range of a letter equal to the compiled one.** -/
theorem cutG_edge_gen (o : Bool) (cx : CompiledLetter Lf.period) (hx : cx = .odd o) :
    cutInclAt pd R cx _ hx ≫ Palette.edgeReadX _ _ R o ≫ cutOutAt pd R cx _ hx =
      (stateZReading pd.Z R).G (cutZMap pd (cutLetter_eq hx) (cutLetter_eq hx) (codeFree_letter cx)
        (codeFree_letter cx) (Palette.edgeXH (PD) (PW) o)) := by
  subst hx
  have hG : R.G (Palette.edgeXH (PD) (PW) o) = Palette.edgeReadX _ _ R o :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH (PD) (PW) g) (Palette.edgeDiagS (PD) (PW) o))
  rw [stateZReading_G_cutZMap, Palette.castMap_rfl, cutInclW_letter, cutOutW_letter, hG]
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
