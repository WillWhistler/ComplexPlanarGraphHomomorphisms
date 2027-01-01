module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFamilyZero
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The edge of an odd letter at the cut is a nonzero multiple of the edge of the odd strand

Lemma 17.20 (the source `U = S / q^(1/2)` is unitary, and the edge identities).

The presented role of the edge is the scale of the triangle data times its expanded generator
(`Palette.presRole_edge`), so the edge of an odd letter at the cut reads as that scale times the edge of the odd
strand (`cutReadingB_G_edge_scale`, `cutF_edge_scale`). The scale is nonzero (`TriangleData.scale_ne_zero`), so the
adjoint edge after the edge is a nonzero multiple of the read projection (`cutFC_adj_edge_scale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZReading PLetter RoleParity expandGen stateGenH)
open SymPlGH.Evaluation.Odd.Record LabelProp Strand
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) (o : Bool) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (Rf : PhysRecordField P (physCover T extra))

open scoped Notation.PD_PW

/-- **The presented role of an edge is the scale times its expanded generator.** -/
theorem presRole_edge_of (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k)
    (e : k = .edge o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm =
      (PD).tri.scale • expandGen (PD) (PW) (Palette.PalGen.role k hk) := by
  subst e
  exact Palette.presRole_edge (PD) (PW) P.field o hk

/-- **The edge coupon at the cut reads as the scale times the edge of the odd strand** in the range of the letter. -/
theorem cutReadingB_G_edge_scale (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) :
    (cutReadingB pd R).G (cutCoupon (pd := pd) T Rf (.edge o) h) =
      (PD).tri.scale • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_edge T Rf o)).hom ≫
          (cutInclAt pd R (physLetterT T Rf ((physRoles T Rf).letter (.odd o))) _ (cutL_eq (.odd o)) ≫
            Palette.edgeReadX _ _ R o ≫
            cutOutAt pd R (physLetterT T Rf ((physRoles T Rf).letter (.odd o))) _ (cutL_eq (.odd o))) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_edge T Rf o)).inv) :=
  (cutReadingB_G_gRZ_of pd R T Rf _ h _ (presRole_edge_of o _ h (physRoles_roleOf_coupon T Rf (.edge o)))).trans
    (congrArg ((PD).tri.scale • ·) (cutEdge_form_list pd R T Rf o _ _ (cutSigIn_edge T Rf o) (cutSigOut_edge T Rf o)
      _ (physRoles_roleOf_coupon T Rf (.edge o)) h _ _))

/-- **The edge of an odd letter at the cut reads as the scale times the edge of the odd strand.** -/
theorem cutReadingB_G_edgeLetter_scale (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) :
    (cutReadingB pd R).G (edgeLetter (pd := pd) T Rf o h) =
      (PD).tri.scale • (cutInclAt pd R (physLetterT T Rf ((physRoles T Rf).letter (.odd o))) _ (cutL_eq (.odd o)) ≫
            Palette.edgeReadX _ _ R o ≫
            cutOutAt pd R (physLetterT T Rf ((physRoles T Rf).letter (.odd o))) _ (cutL_eq (.odd o))) := by
  refine (G_letterMap (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigIn_edge T Rf o)
    (cutSigOut_edge T Rf o) (cutCoupon (pd := pd) T Rf (.edge o) h)).trans ?_
  rw [cutReadingB_G_edge_scale pd R o T Rf h]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- **The edge at the cut on the fibre over the pairs is the scale times the edge of the odd strand.** -/
theorem cutF_edge_scale (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (a b : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a b =
      (PD).tri.scale • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b := by
  rw [cutFibreF_map_eq, ← RegularFibre.map_smul]
  refine fibreZ_map_congr pd R Mv _ _ ?_ a b
  rw [(stateZReading pd.Z R).G_smul, ← cutG_edge_gen pd R o _ (cutL_eq _)]
  exact (cutReadingB_G_eq pd R _).symm.trans (cutReadingB_G_edgeLetter_scale pd R o T Rf h)

/-- **The adjoint edge after the edge is a nonzero multiple of the read projection** at the cut Lemma 17.20. -/
theorem cutFC_adj_edge_scale (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (a c : J₀) :
    ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c)ᴴ *
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c =
      (star (PD).tri.scale * (PD).tri.scale) • (cutFibreF pd R Mv).map (cutRPX pd o) a c :=
  cutFC_adj_edge pd R Mv o T Rf h hRP _ (cutF_edge_scale pd R Mv o T Rf h) a c

/-- **The scale of the edge is nonzero.** -/
theorem edgeScale_ne_zero : star (PD).tri.scale * (PD).tri.scale ≠ 0 :=
  mul_ne_zero (star_ne_zero.mpr (PD).tri.scale_ne_zero) (PD).tri.scale_ne_zero

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
