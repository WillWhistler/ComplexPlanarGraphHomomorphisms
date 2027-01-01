module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutXActLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapLaws

/-!
# The generated maps of a record field at the cut are the maps of the palette

See Lemma 17.27. The coupon maps at refined tags over a
record field are the ones independent of the record field (`gRZ_eq_gRZf`), so the product and the unit of the strand
generated over a record field are the product and the unit of the strand at the cut (`cutMulG_eq_mulF`,
`cutUnitG_eq_unitF`), and they satisfy the strand laws (`cutStrandLaws_of`, from `cut_strandLawsF`); the generated
exchange of the strand past a line satisfies the laws of an exchange against them (`cutSwapLaws_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The product of the strand generated over a record field is the product of the strand at the cut.** -/
theorem cutMulG_eq_mulF (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even]) :
    cutMulG pd T R h hw₁ hw₂ = mulF pd :=
  congrArg (genMul cutLt _ _ (compiledLetterIdx Lf.period .even) (qIdx_input .copy) (qIdx_output .copy))
    (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ h))

/-- **The unit of the strand generated over a record field is the unit of the strand at the cut.** -/
theorem cutUnitG_eq_unitF (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₀ : cutSigIn T R .root = []) (hw₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) :
    cutUnitG pd T R h hw₀ hw₁ = unitF pd :=
  congrArg (genUnit cutLt _ _ (compiledLetterIdx Lf.period .even) (qIdx_input .root) (qIdx_output .root))
    (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ h))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

include Rd in
/-- **The product and the unit of the strand generated over a record field satisfy the strand laws** at the cut
(Lemmas 17.16 and 17.27; `cut_strandLawsF`): the field `hstrand` of the inputs of the records assembly at the cut. -/
theorem cutStrandLaws_of (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) :
    StrandLaws pd (cutMulG pd T R h hw₁ hw₂) (cutUnitG pd T R hr hv₀ hv₁) := by
  rw [cutMulG_eq_mulF pd T R h hw₁ hw₂, cutUnitG_eq_unitF pd T R hr hv₀ hv₁]
  exact cut_strandLawsF pd Rd

include Rd in
/-- **The generated exchange of the strand past a line over a record field satisfies the laws of an exchange** against
the generated product and unit of the strand (Lemma 17.19; `cutSwap_swapLaws`, the product and the unit reading as
those of the strand by `G_mulF`, `G_unitF`): the field `hswap` of the inputs of the records assembly at the cut. -/
theorem cutSwapLaws_of (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (he : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (hc₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (he₁ : cutSigIn T R (.exch ℓ o) = [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd o)])
    (he₂ : cutSigOut T R (.exch ℓ o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn T R (.exch ℓ (!o)) =
      [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd (!o))])
    (hf₂ : cutSigOut T R (.exch ℓ (!o)) =
      [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) :
    SwapLaws (cutSwapG pd T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂)
      (cutMulG pd T R h hw₁ hw₂) (cutUnitG pd T R hr hv₀ hv₁) :=
  cutSwap_swapLaws pd Rd T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ _ _
    ((congrArg (cutReadingB pd Rd).G (cutMulG_eq_mulF pd T R h hw₁ hw₂)).trans (G_mulF pd Rd T R))
    ((congrArg (cutReadingB pd Rd).G (cutUnitG_eq_unitF pd T R hr hv₀ hv₁)).trans (G_unitF pd Rd T R))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
