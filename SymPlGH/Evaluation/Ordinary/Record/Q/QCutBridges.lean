module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutLines

/-!
# The strand maps at the cut from the coupons independent of the record field and from those of a record field

See Lemma 17.27.

The product, the right and the left action on the odd letter and the exchange past a line at the cut were generated
from the coupons of the palette of the assembly, independent of the record field (`mulF`, `actRX`, `actLX`,
`strandSwap`). The same generated maps of the coupons of a record field (`genMul`, `adj12`, `contract12`, `genSwap` of
the coupons `gRZ`) read alike at the cut, so they are equal (`mulF_eq_gRZ`, `actRX_eq_gRZ`, `actLX_eq_gRZ`,
`strandSwap_eq_gRZ`, by the injectivity of the reading).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

include Rd in
/-- **The product of the strand at the cut is the generated product of the copy of a record field.** -/
theorem mulF_eq_gRZ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even]) :
    mulF pd = genMul (F := cutPalB pd) (someL (physLetterT T R)) _ _ _ hw₁ hw₂
      ⟨gRZ T R pd.Z ((physRoles T R).coupon .copy) h, (gRZ_rRealB pd T R _ h).mem⟩ :=
  Palette.reading_G_injective (cutReadingB pd Rd) ((G_mulF pd Rd T R).trans
    (G_genMul (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ hw₁ hw₂ _ (mulCut pd Rd)
      (cutReadingB_G_copy_one pd Rd T R h)).symm)

include Rd in
/-- **The right action of the strand on the odd letter at the cut is the adjoint split of a record field.** -/
theorem actRX_eq_gRZ (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hw₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hw₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even]) :
    actRX pd o = adj12 (F := cutPalB pd) (someL (physLetterT T R)) _ _ _ _ _ hw₁ hw₂
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.split o)) h, (gRZ_rRealB pd T R _ h).mem⟩ :=
  Palette.reading_G_injective (cutReadingB pd Rd) ((G_actRX pd Rd T R o).trans
    (G_adj12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ hw₁ hw₂ _ _
      (cutReadingB_G_split_one pd Rd T R o h)).symm)

include Rd in
/-- **The left action of the strand on the odd letter at the cut is the contraction of the cup and the cap of a
record field.** -/
theorem actLX_eq_gRZ (o : Bool) (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = []) :
    actLX pd o = contract12 (F := cutPalB pd) (someL (physLetterT T R)) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB pd T R _ hcu).mem⟩
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cap (!o))) hca, (gRZ_rRealB pd T R _ hca).mem⟩ := by
  cases o
  · refine Palette.reading_G_injective (cutReadingB pd Rd) ((G_actLX pd Rd T R false).trans ?_)
    refine ((G_contract12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ _ _ _ _
      (cutReadingB_G_cup_one pd Rd T R false hcu) (cutReadingB_G_cap_one pd Rd T R true hca)).trans ?_).symm
    exact congrArg (_ ≫ ·) (cut_contract_at pd Rd false _ (cutL_eq .even) _ (cutL_eq (.odd false)) _
      (cutL_eq (.odd true)) (cutL_eq (.odd false)))
  · refine Palette.reading_G_injective (cutReadingB pd Rd) ((G_actLX pd Rd T R true).trans ?_)
    refine ((G_contract12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ _ _ _ _
      (cutReadingB_G_cup_one pd Rd T R true hcu) (cutReadingB_G_cap_one pd Rd T R false hca)).trans ?_).symm
    exact congrArg (_ ≫ ·) (cut_contract_at pd Rd true _ (cutL_eq .even) _ (cutL_eq (.odd true)) _
      (cutL_eq (.odd false)) (cutL_eq (.odd true)))

include Rd in
/-- **The exchange of the strand past a line at the cut is the generated exchange of the coupons of a record field**,
through the odd letter `X_false`. -/
theorem strandSwap_eq_gRZ (ℓ : LineLetter Lf.period)
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup false))))
    (he : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ false))))
    (hf : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ (!false)))))
    (hc₁ : cutSigIn T R (.cup false) = [(physRoles T R).letter .even])
    (hc₂ : cutSigOut T R (.cup false) =
      [(physRoles T R).letter (.odd false), (physRoles T R).letter (.odd (!false))])
    (he₁ : cutSigIn T R (.exch ℓ false) =
      [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd false)])
    (he₂ : cutSigOut T R (.exch ℓ false) =
      [(physRoles T R).letter (.odd false), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn T R (.exch ℓ (!false)) =
      [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd (!false))])
    (hf₂ : cutSigOut T R (.exch ℓ (!false)) =
      [(physRoles T R).letter (.odd (!false)), (physRoles T R).letter (.line ℓ.1 ℓ.2)]) :
    strandSwap pd ℓ = genSwap (F := cutPalB pd) (someL (physLetterT T R)) _ _ _ _ _ _ _ _ _ _ hc₁ hc₂ he₁ he₂ hf₁
      hf₂
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup false)) hcu, (gRZ_rRealB pd T R _ hcu).mem⟩
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ false)) he, (gRZ_rRealB pd T R _ he).mem⟩
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ (!false))) hf, (gRZ_rRealB pd T R _ hf).mem⟩ :=
  Palette.reading_G_injective (cutReadingB pd Rd) ((G_strandSwap pd Rd T R ℓ).trans
    (cutReadingB_G_genSwap pd Rd T R ℓ false hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂).symm)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
