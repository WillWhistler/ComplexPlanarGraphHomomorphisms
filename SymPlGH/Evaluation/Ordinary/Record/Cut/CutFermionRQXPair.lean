module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitBlkX
public import SymPlGH.Evaluation.Ordinary.Palette.StateXPairSupport

/-!
# The pair support of the components of the odd letters at the fermionic cut

Lemmas 17.16, 17.19 and 17.27. Over the labels of the pairs of a fermion, when the pinned grade
readers of the strand have the
pair supports of their grades and the grades compose along the group law, the component at the cut of the controlled
projector of a typed `X` or its dual at a refined tag vanishes off the pair of the label moved by the grade of the tag
(`cutRQX_pairSupport`); at the controlled projectors of the compiled letters this gives the field `hRQXR`
(`cutRQXR_of_pairSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZPointsOf statePinA)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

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
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))
  {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)
  {G : Type} [_root_.Group G] [MulAction G J₀] {gtr : Fin D → G}

include zr zo zs in
/-- **The components at the cut of the controlled projector of a typed `X` or its dual vanish off the pair of the
label moved by the grade of their tag** (Lemmas 17.27 and 17.16), when the pinned grade readers of the strand have
the pair supports of their grades and the grades compose along the group law. -/
theorem cutRQX_pairSupport (o : Bool)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add) (a : ℂ)
    (hgtr : ∀ g h, gtr (add g h) = gtr h * gtr g)
    (hA : ∀ t, Pl.PairLabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) fun x => gtr t • x)
    (hB : Palette.recordZReadX _ _ pd.Z o (Palette.readXNorm c a σ) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.tensor (.letter none)
        (.letter (some (CompiledLetter.odd o)))))
    (w : Fin (D * (m * m))) (b b' : J₀) (s s' : Bool) (hne : b' ≠ gtr (finProdFinEquiv.symm w).1 • b) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ (b, s) (b', s') w = 0 := by
  refine (cutCodeFibre_comp pd R Pl _ ⟨_, hB⟩ (b, s) (b', s') w).trans ?_
  have hpin := Palette.recordZReadX_pinned_compX pd.Z R o O₀ z zr zo zs hpass hσ bs hbs c a w
  have hS := (Palette.compX_pairSupport _ _ R bs O₀ Pl hpassA hc hadd hgtr hA a o
    (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2).conj (Palette.rangeInclX pd.Z R o)
    (Palette.rangeOutX pd.Z R o)
  have h0 := GeneratedReading.fibreMor_eq_zero_of_pairLabel Pl (cutReadingB pd R) hS s s' hne
  exact (congrArg (fun g => (cutReadingB pd R).fibreMor Pl g (b, s) (b', s')) hpin).trans h0

/-- **The field `hRQXR` from the pair supports of the components** (Lemma 17.16): at the controlled projectors of
the compiled letters (`cutRQc`), the component of an odd letter from `(b, 0)` vanishes at both labels of every pair
other than the pair of `b` moved by the grade of the tag, once the components of the odd letters do
(`cutRQX_pairSupport`). -/
theorem cutRQXR_of_pairSupport {Dq : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dq) (tg : Fin Dq → G)
    {cA cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hall : ∀ (o : Bool) (y : CompiledLetter Lf.period), y = .odd o →
      ∀ (hB : cutRQc _ _ pd.Z cA cX cV y ∈ (cutPalB pd).homSpan (.letter (some y))
        (.tensor (.letter none) (.letter (some y)))) (v : Fin Dq) (b b' : J₀) (s : Bool), b' ≠ tg v • b →
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ (b, false) (b', s) v = 0)
    (o : Bool) (v : Fin Dq) (b b' : J₀) (hne : b' ≠ tg v • b) (s : Bool) :
    codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩
      (b, false) (b', s) v = 0 := by
  rw [cutCodeFibre_comp_eq]
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  have e1 : (⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
    Subtype.ext (h_rq _)
  rw [e1]
  exact hall o _ ((compiledLetterIdx Lf.period).symm_apply_apply _) hB v b b' s hne

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
