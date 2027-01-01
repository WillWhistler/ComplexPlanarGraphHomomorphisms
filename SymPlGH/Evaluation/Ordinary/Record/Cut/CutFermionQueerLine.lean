module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLineGrade
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapNatural
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionVacGrade
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The line conjunct of `hqueer` at the fermionic cut

Lemma 17.19, the naturality of the line exchange.

The generated exchange of the strand past a line is natural for the vacuum map (`cutSwapG_natural`), and the vacuum
map reads as the reader of the unit grade, so the transport along the line carries the unit-grade reader at the
partner label to the one at `a` (`CutFieldsFP.hqueer_line`): the line conjunct of `hqueer`, at the coordinate of the
line given by the permutation of its pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  {Mv : FermionMove Pl fo ε}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

open scoped Notation.Tu Notation.αc_G1

/-- **The line conjunct of `hqueer`** Lemma 17.8: the transport along a line carries the reader of the unit
grade at the partner label to the reader at `a`, when the vacuum map reads as the trivial grade reader. -/
theorem CutFieldsFP.hqueer_line (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even)))
    (hQe : R.G Q₀ = gradeOf F.gt F.tagTr₀ 1) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
    (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
    (hc₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
    (he₁ : cutSigIn Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd o)])
    (he₂ : cutSigOut Tu Rf (.exch ℓ o) =
      [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn Tu Rf (.exch ℓ (!o)) =
      [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd (!o))])
    (hf₂ : cutSigOut Tu Rf (.exch ℓ (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
    {a m : J₀} (j : (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a m)
    (hj : ∀ j' : (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a m, j' = j)
    (hR : ∀ c, c ≠ a → IsEmpty ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) c m))
    (z : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) m m → ℂ) :
    (cutFibreF pd R Mv).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j
        (tagGradeSum (R := cutFibreF pd R Mv)
          (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag)
            (cutL .even) 1 m m *ᵥ z) =
      tagGradeSum (R := cutFibreF pd R Mv)
          (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)) (cutGrOfF F.gtag)
            (cutL .even) 1 a a *ᵥ
        (cutFibreF pd R Mv).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j z := by
  rw [F.tagGradeSum_one_eq_liftPair, F.tagGradeSum_one_eq_liftPair]
  have hσG := cutSwapG_natural pd R Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ Q₀
  rw [hQe] at hσG
  exact F.lineAlphaF_gradeOne _ j hj hR hσG z

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
