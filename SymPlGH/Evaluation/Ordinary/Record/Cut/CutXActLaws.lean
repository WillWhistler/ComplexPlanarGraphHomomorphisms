module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActX
public import SymPlGH.Evaluation.Ordinary.Record.ActLawsRead
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreActLawsMat

/-!
# The laws of the actions of the strand on the odd letters at the cut

Section 17 (the left action of the strand on `X` and the right action
through the split), Lemma 17.27 (the left action of the unit is the read projection), Section 17.

At the cut the product `mulF`, the unit `unitF`, the left action `actLX` and the right action `actRX` on the odd letter
are generated maps independent of the record field. Their readings are the product, the unit and the actions of the
reading in the ranges of the letters, where the actions are associative, associative with each other, the unit acts
by the read projection of the odd strand, and the adjoints of the actions are the actions on the legs of the cup
(`leftReadX_assoc`, `splitReadX_assoc`, `leftReadX_split`, `leftActX_unit`, `splitActX_unit`, `leftReadX_frob`,
`splitReadX_frob`). When the read projection of the palette is that of the record palette (`hRP`), the same laws hold
as matrix identities (`cutX_assocL` … `cutX_dagR`), and on every regular fibre of the palette they are the laws
`ActLaws` of the actions with the read projection `RP` (`cutXActLaws`).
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette splitReadX leftReadX mulReadA
  unitReadA pairOpenR pairCloseR leftActX splitActX)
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

/-- The parity of the root. -/
theorem root_parity : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ .root)) := by
  rw [cutRole_qIdx]; trivial

/-- **The unit of the strand at the cut**: the root followed by the unitor of its word. -/
def unitF : (cutPalB pd).homSpan .empty (.letter (cutL .even)) :=
  genUnit cutLt _ _ (compiledLetterIdx Lf.period .even) (qIdx_input .root) (qIdx_output .root)
    (qCoupon pd .root root_parity)

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

include Rd in
/-- **The unit of the strand at the cut reads as the unit of the strand in the range of `A`.** -/
theorem G_unitF (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) :
    (cutReadingB pd Rd).G (unitF pd) = (cutReadingB pd Rd).e₀.hom ≫ unitCut pd Rd :=
  G_genUnit (cutReadingB pd Rd) cutLt _ _ _ (qIdx_input .root) (qIdx_output .root) (qCoupon pd .root root_parity)
    (unitCut pd Rd) ((congrArg (cutReadingB pd Rd).G
      (Subtype.ext (cutCoupon_val pd T R .root root_parity).symm)).trans
        (cutReadingB_G_root_one pd Rd T R root_parity))

/-- **The read projection of an odd letter at the cut reads as the read projection of the odd strand.** -/
theorem G_cutReadProj_at (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o)
    (hm : Palette.cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c))) :
    (cutReadingB pd Rd).G ⟨Palette.cutReadProj pd.Z c, hm⟩ =
      cutInclAt pd Rd c _ hc ≫ (pairOpenR _ _ Rd o ≫ pairCloseR _ _ Rd o) ≫ cutOutAt pd Rd c _ hc := by
  subst hc
  exact Palette.recordZReading_G_readProjX pd.Z Rd o

/-! ## The laws of the actions read in the ranges -/

/-- The left action at the cut is associative, at letters equal to `A` and `X`. -/
theorem cut_leftX_assoc_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (_ ◁ conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o)) ≫
        conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) =
      (α_ _ _ _).inv ≫ (mulCutAt pd Rd cA hA ▷ _) ≫ conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) := by
  subst hA hX
  exact conj_act_assoc (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.leftReadX_assoc _ _ Rd o)

/-- The right action at the cut is associative, at letters equal to `X` and `A`. -/
theorem cut_rightX_assoc_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    ((DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) =
      (α_ _ _ _).hom ≫ (_ ◁ mulCutAt pd Rd cA hA) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) := by
  subst hA hX
  rw [adjoint_conj12]
  exact conj_act_assocR (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.splitReadX_assoc _ _ Rd o)

/-- The left and the right action at the cut are associative with each other. -/
theorem cut_X_assocLR_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (α_ _ _ _).hom ≫
        (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o))) ≫
        conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) =
      (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) := by
  subst hA hX
  rw [adjoint_conj12]
  exact conj_act_assocLR (cutIncl pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut_incl' _) _ _ (Palette.leftReadX_split _ _ Rd o).symm

/-- The unit at the cut acts on the left by the read projection of the odd strand. -/
theorem cut_leftX_unit_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (unitCutAt pd Rd cA hA ▷ _) ≫ conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) =
      (λ_ _).hom ≫ (cutInclAt pd Rd cX _ hX ≫ (pairOpenR _ _ Rd o ≫ pairCloseR _ _ Rd o) ≫ cutOutAt pd Rd cX _ hX) := by
  subst hA hX
  have h := Palette.leftActX_unit _ _ Rd o
  rw [Palette.leftActX_eq] at h
  exact conj_act_unitL (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut_incl' _) _ _ _ (by rw [← h, Iso.hom_inv_id_assoc])

/-- The unit at the cut acts on the right by the read projection of the odd strand. -/
theorem cut_rightX_unit_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (_ ◁ unitCutAt pd Rd cA hA) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) =
      (ρ_ _).hom ≫ (cutInclAt pd Rd cX _ hX ≫ (pairOpenR _ _ Rd o ≫ pairCloseR _ _ Rd o) ≫ cutOutAt pd Rd cX _ hX) := by
  subst hA hX
  rw [adjoint_conj12]
  have h := Palette.splitActX_unit _ _ Rd o
  rw [Palette.splitActX_eq] at h
  exact conj_act_unitR (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut_incl' _) _ _ _ (by rw [← h, Iso.hom_inv_id_assoc])

/-- The adjoint of the left action at the cut is the action on the second leg of the cup. -/
theorem cut_leftX_dag_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (DaggerKaroubi.monoidalDagger d).adjoint (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o)) =
      (λ_ _).inv ≫ ((unitCutAt pd Rd cA hA ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd cA hA)) ▷ _) ≫
        (α_ _ _ _).hom ≫ (_ ◁ conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o)) := by
  subst hA hX
  exact conj_act_dagL (DaggerKaroubi.monoidalDagger d) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o)) (adjoint_cutIncl _) (adjoint_cutIncl _)
    (cutOut_incl' _) (cutOut_incl' _) _ _ _ (Palette.leftReadX_frob _ _ Rd o)

/-- The adjoint of the right action at the cut is the action on the first leg of the cup. -/
theorem cut_rightX_dag_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (DaggerKaroubi.monoidalDagger d).adjoint ((DaggerKaroubi.monoidalDagger d).adjoint
        (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o))) =
      (ρ_ _).inv ≫ (_ ◁ (unitCutAt pd Rd cA hA ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd cA hA))) ≫
        (α_ _ _ _).inv ≫ ((DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ▷ _) := by
  subst hA hX
  rw [adjoint_conj12]
  exact conj_act_dagR (DaggerKaroubi.monoidalDagger d) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o)) (adjoint_cutIncl _) (adjoint_cutIncl _)
    (cutOut_incl' _) (cutOut_incl' _) _ _ _
    (((DaggerKaroubi.monoidalDagger d).adjoint_adjoint _).trans (Palette.splitReadX_frob _ _ Rd o))

/-! ## The laws as matrix identities -/

/-- A record field over the cover of the unit tags. -/
theorem nonempty_cutRecordField :
    Nonempty (PhysRecordField P (physCover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅)) :=
  nonempty_physRecordField_cover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅ PhysTagsC.unit_algebraic
    fun z hz => absurd hz (Finset.notMem_empty z)

/-- The read projection of an odd letter at the cut, as a generated map. -/
abbrev cutRPX (o : Bool) : (cutPalB pd).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))) :=
  ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩

variable (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))

include hRP in
/-- **The read projection of an odd letter at the cut reads as the read projection of the odd strand.** -/
theorem G_cutRPX (o : Bool) :
    (cutReadingB pd Rd).G (cutRPX pd o) =
      cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫ (pairOpenR _ _ Rd o ≫ pairCloseR _ _ Rd o) ≫
        cutOutAt pd Rd _ _ (cutL_eq (.odd o)) :=
  ((cutReadingB pd Rd).G_congr (g := ⟨_, hRP _ ▸ pd.RP_memB _⟩) (hRP _)).trans
    (G_cutReadProj_at pd Rd o _ (cutL_eq (.odd o)) _)

include Rd in
/-- **The left action on the odd letter at the cut is associative** (Lemma 17.9). -/
theorem cutX_assocL (o : Bool) :
    (actLX pd o).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (actLX pd o).1) *
      ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
        (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL (.odd o))))) =
      (actLX pd o).1 * ((mulF pd).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL (.odd o)))
        (.letter (cutL (.odd o))))) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_assoc_of_read (cutReadingB pd Rd) (G_mulF pd Rd _ R) (G_actLX pd Rd _ R o)
    (cut_leftX_assoc_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd in
/-- **The right action on the odd letter at the cut is associative.** -/
theorem cutX_assocR (o : Bool) :
    (actRX pd o).1 * ((actRX pd o).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) =
      (actRX pd o).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL (.odd o))) (.letter (cutL (.odd o)))) ⊗ₖ
        (mulF pd).1) * ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL (.odd o))))
          (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_assocR_of_read (cutReadingB pd Rd) (G_mulF pd Rd _ R) (G_actRX pd Rd _ R o)
    (cut_rightX_assoc_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd in
/-- **The left and the right action on the odd letter at the cut are associative with each other** Lemma 17.8. -/
theorem cutX_assocLR (o : Bool) :
    (actLX pd o).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (actRX pd o).1) *
      ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
        (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) (Index (cutPalB pd).dim (.letter (cutL .even)))) =
      (actRX pd o).1 * ((actLX pd o).1 ⊗ₖ
        (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_assocLR_of_read (cutReadingB pd Rd) (G_actLX pd Rd _ R o) (G_actRX pd Rd _ R o)
    (cut_X_assocLR_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd hRP in
/-- **The unit of the strand acts on the left of the odd letter by its read projection** (Lemma 17.27). -/
theorem cutX_unitL (o : Bool) :
    (actLX pd o).1 * ((unitF pd).1 ⊗ₖ
      (1 : Mat (cutPalB pd).dim (.letter (cutL (.odd o))) (.letter (cutL (.odd o))))) =
      (cutRPX pd o).1 * ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) Unit) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_unitL_of_read (cutReadingB pd Rd) (G_unitF pd Rd _ R) (G_actLX pd Rd _ R o) (G_cutRPX pd Rd hRP o)
    (cut_leftX_unit_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd hRP in
/-- **The unit of the strand acts on the right of the odd letter by its read projection.** -/
theorem cutX_unitR (o : Bool) :
    (actRX pd o).1 * ((1 : Mat (cutPalB pd).dim (.letter (cutL (.odd o))) (.letter (cutL (.odd o)))) ⊗ₖ
      (unitF pd).1) =
      (cutRPX pd o).1 * ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) Unit) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_unitR_of_read (cutReadingB pd Rd) (G_unitF pd Rd _ R) (G_actRX pd Rd _ R o) (G_cutRPX pd Rd hRP o)
    (cut_rightX_unit_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd in
/-- **The adjoint of the left action on the odd letter is the action on the second leg of the cup.** -/
theorem cutX_dagL (o : Bool) :
    (actLX pd o).1ᴴ = ((1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (actLX pd o).1) *
      ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL .even)))
        (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL (.odd o))))) *
      (((mulF pd).1ᴴ * (unitF pd).1) ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL (.odd o)))
        (.letter (cutL (.odd o))))) *
      (ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) Unit))ᴴ := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_dagL_of_read (cutReadingB pd Rd) (G_mulF pd Rd _ R) (G_unitF pd Rd _ R) (G_actLX pd Rd _ R o)
    (cut_leftX_dag_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd in
/-- **The adjoint of the right action on the odd letter is the action on the first leg of the cup.** -/
theorem cutX_dagR (o : Bool) :
    (actRX pd o).1ᴴ = ((actRX pd o).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)))) *
      (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL (.odd o))))
        (Index (cutPalB pd).dim (.letter (cutL .even))) (Index (cutPalB pd).dim (.letter (cutL .even)))))ᴴ *
      ((1 : Mat (cutPalB pd).dim (.letter (cutL (.odd o))) (.letter (cutL (.odd o)))) ⊗ₖ
        ((mulF pd).1ᴴ * (unitF pd).1)) *
      (ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) Unit))ᴴ := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  exact act_dagR_of_read (cutReadingB pd Rd) (G_mulF pd Rd _ R) (G_unitF pd Rd _ R) (G_actRX pd Rd _ R o)
    (cut_rightX_dag_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd in
/-- **The product of the strand at the cut is associative, unital and Frobenius** (Section 17), as matrices:
the strand laws of `mulF` and `unitF`. -/
theorem cut_strandLawsF : StrandLaws pd (mulF pd) (unitF pd) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  have hG := G_mulF pd Rd _ R
  have hU := G_unitF pd Rd _ R
  have hP : (cutReadingB pd Rd).G (⟨1, (cutPalB pd).one_mem _⟩ :
      (cutPalB pd).homSpan (.letter (cutL .even)) (.letter (cutL .even))) = 𝟙 _ := (cutReadingB pd Rd).G_one _
  refine ⟨act_assocR_of_read (cutReadingB pd Rd) hG hG (mulCutAt_assoc pd Rd _ cutL_even_eq), ?_, ?_,
    mul_frob_of_read (cutReadingB pd Rd) hG (mulCut_frobenius' pd Rd).symm⟩
  · have h := act_unitL_of_read (cutReadingB pd Rd) hU hG hP
      (by rw [Category.comp_id]; exact unitCutAt_mul pd Rd _ cutL_even_eq)
    rw [h, Matrix.one_mul]
  · have h := act_unitR_of_read (cutReadingB pd Rd) hU hG hP
      (by rw [Category.comp_id]; exact mulCutAt_unit pd Rd _ cutL_even_eq)
    rw [h, Matrix.one_mul]

/-! ## The laws on the fibres -/

include Rd hRP in
/-- **The laws of the actions of the strand on an odd letter at the cut, on a regular fibre of the palette**: the
fields `ActLaws` with the read projection of the letter. -/
def cutXActLaws {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Rg : RegularFibre (cutPalB pd) J₀) (o : Bool) :
    RegularFibre.ActLaws (Rg.mulFam (mulF pd)) (Rg.cupVec (mulF pd) (unitF pd)) (Rg.unitVec (unitF pd))
      (fun a c => Rg.map (actLX pd o) a c) (fun a c => Rg.map (actRX pd o) a c)
      (fun a c => Rg.map (cutRPX pd o) a c) :=
  Rg.actLawsOfMat (mulF pd) (unitF pd) (actLX pd o) (actRX pd o) (cutRPX pd o) (cutX_assocL pd Rd o)
    (cutX_assocR pd Rd o) (cutX_assocLR pd Rd o) (cutX_unitL pd Rd hRP o) (cutX_unitR pd Rd hRP o)
    (cutX_dagL pd Rd o) (cutX_dagR pd Rd o)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
