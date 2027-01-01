module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeCoupon
public import SymPlGH.Evaluation.Ordinary.FibreSourceRelations
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The source relations of the edge on the fibre over the pairs at the cut

Lemma 17.20: in a fibre (Lemma 17.16), for `z` in `X_(bc)` and homogeneous `a`, `U` is even and `U(a_b z) =
(-1)^(|a||z|) (U z) Φ_c(a_c)`, `U(z a_c) = (-1)^(|a||z|) Ψ_b(a_b) (U z)`.

The fibre over the pairs at the cut is the fibre over the pairs of the reading of the palette of the record on its
realized words (`cutFibreF_map_eq`), whose maps include the maps of the palette with field lines on states read along
the equalities of the letters (`cutZMap`); the fibres of two maps with the same reading agree (`fibreZ_map_congr`).
There the source relations and the relation defining `Φ` on the vacuum (`sourceRightO_palette_vac`,
`sourceLeftU_palette_vac`) hold on the fibre for every family of vectors of the strand in the range of the vacuum
passing the crossing with an operator `G` (`cut_source_right`, `cut_source_left`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter stateGenH codeFree)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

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
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.PD_PW

/-- **The fibre over the pairs of the reading of the palette of the record** on its realized words. -/
abbrev fibreZ : RegularFibre (stateZPalette (PD) (PW) pd.Z) J₀ :=
  ((stateZReading pd.Z R).fermionFibre Mv).pairFibre

/-- **The fibre over the pairs at the cut is the fibre of the palette of the record.** -/
theorem cutFibreF_map_eq {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : J₀) :
    (cutFibreF pd R Mv).map f a b = (fibreZ pd R Mv).map (cutToZ pd f) a b :=
  rfl

/-- **Maps with the same reading have the same fibre.** -/
theorem fibreZ_map_congr {X Y : Word (PLetter Lf.period)} (f g : (stateZPalette (PD) (PW) pd.Z).homSpan X Y)
    (h : (stateZReading pd.Z R).G f = (stateZReading pd.Z R).G g) (a b : J₀) :
    (fibreZ pd R Mv).map f a b = (fibreZ pd R Mv).map g a b := by
  rw [RegularFermionFibre.pairFibre_map, RegularFermionFibre.pairFibre_map]
  congr 1
  funext s
  change (stateZReading pd.Z R).fibreMor Pl ((stateZReading pd.Z R).G f) _ _ =
    (stateZReading pd.Z R).fibreMor Pl ((stateZReading pd.Z R).G g) _ _
  rw [h]

/-! ## The maps of the source relations on the fibre -/

section Maps

variable (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx : CompiledLetter Lf.period)
  (hx : cx = .odd o)

/-- The edge of the odd strand on the letter `cx`. -/
abbrev edgeZ : (stateZPalette (PD) (PW) pd.Z).homSpan (.letter (some cx)) (.letter (some cx)) :=
  cutZMap pd (cutLetter_eq hx) (cutLetter_eq hx) (codeFree_letter cx) (codeFree_letter cx) (Palette.edgeXH (PD) (PW) o)

/-- The read projection of the odd strand on the letter `cx`. -/
abbrev projZ : (stateZPalette (PD) (PW) pd.Z).homSpan (.letter (some cx)) (.letter (some cx)) :=
  cutZMap pd (cutLetter_eq hx) (cutLetter_eq hx) (codeFree_letter cx) (codeFree_letter cx) (Palette.projXH (PD) (PW) o)

/-- The crossing of the strand past the odd strand on the letters `ca`, `cx`. -/
abbrev crossZ :
    (stateZPalette (PD) (PW) pd.Z).homSpan (.tensor (.letter (some ca)) (.letter (some cx)))
      (.tensor (.letter (some cx)) (.letter (some ca))) :=
  cutZMap pd (cutTensor_eq ha hx) (cutTensor_eq hx ha) (codeFree_tensor ca cx) (codeFree_tensor cx ca)
    (stateGenH (PD) (PW) (Palette.crossGenAX (PD) (PW) o))

/-- The right action of the strand on the odd strand through the split. -/
abbrev rightZ :
    (stateZPalette (PD) (PW) pd.Z).homSpan (.tensor (.letter (some cx)) (.letter (some ca))) (.letter (some cx)) :=
  cutZMap pd (cutTensor_eq hx ha) (cutLetter_eq hx) (codeFree_tensor cx ca) (codeFree_letter cx)
    (Palette.rightActH (PD) (PW) o)

/-- The left action of the strand on the odd strand. -/
abbrev leftZ :
    (stateZPalette (PD) (PW) pd.Z).homSpan (.tensor (.letter (some ca)) (.letter (some cx))) (.letter (some cx)) :=
  cutZMap pd (cutTensor_eq ha hx) (cutLetter_eq hx) (codeFree_tensor ca cx) (codeFree_letter cx)
    (Palette.leftActH (PD) (PW) o)

/-- A map of the strand on the letter `ca`. -/
abbrev strandZ (f : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))) :
    (stateZPalette (PD) (PW) pd.Z).homSpan (.letter (some ca)) (.letter (some ca)) :=
  cutZMap pd (cutLetter_eq ha) (cutLetter_eq ha) (codeFree_letter ca) (codeFree_letter ca) f

end Maps

/-- **The source relation on the fibre at the cut** (Section 17): for a family `y` of vectors of the
strand in the range of the vacuum `Q₀` passing the crossing with `G`, `U R_{y_e} U* G P = L_{Ψ y_a}` on `X(a, e)`. -/
theorem cut_source_right_gen (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (cx : CompiledLetter Lf.period) (hx : cx = .odd o)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (y : ∀ a : J₀, (fibreZ pd R Mv).Idx (.letter (some ca)) a a → ℂ)
    (G : ∀ a e : J₀, Matrix ((fibreZ pd R Mv).Idx (.letter (some cx)) a e)
      ((fibreZ pd R Mv).Idx (.letter (some cx)) a e) ℂ)
    (hy : ∀ a, (fibreZ pd R Mv).map (strandZ pd ca ha Q₀) a a *ᵥ y a = y a)
    (hpass : ∀ a e (z : (fibreZ pd R Mv).Idx (.letter (some cx)) a e → ℂ),
      (fibreZ pd R Mv).map (crossZ pd o ca ha cx hx) a e *ᵥ
          ((fibreZ pd R Mv).J (.letter (some ca)) (.letter (some cx)) a e *ᵥ relTensorVec a (y a) z) =
        (fibreZ pd R Mv).J (.letter (some cx)) (.letter (some ca)) a e *ᵥ relTensorVec e (G a e *ᵥ z) (y e))
    (a e : J₀) :
    (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e * (fibreZ pd R Mv).rightMulMat (rightZ pd o ca ha cx hx) (y e) a *
        (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e * G a e *
        (fibreZ pd R Mv).map (projZ pd o cx hx) a e =
      (fibreZ pd R Mv).leftMulMat (leftZ pd o ca ha cx hx)
        ((fibreZ pd R Mv).map (strandZ pd ca ha (Palette.psiH (PD) (PW) o)) a a *ᵥ y a) e := by
  subst ha hx
  refine RegularFibre.source_right_fibre _ _ _ _ _ _ _ _ y G ?_ hy hpass a e
  have h := congrArg Subtype.val (Palette.sourceRightO_palette_vac (PD) o Q₀ hQ)
  dsimp only [Palette.hcomp, Palette.htens, Palette.hid] at h
  have e1 : (Palette.sourceRightOH (PD) (PW) o).1 = (Palette.edgeXH (PD) (PW) o).1 *
      ((Palette.rightActH (PD) (PW) o).1 * (((Palette.edgeXH (PD) (PW) o).1ᴴ ⊗ₖ
        (1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
          (.letter (some CompiledLetter.even)))) *
        ((stateGenH (PD) (PW) (Palette.crossGenAX (PD) (PW) o)).1 *
          ((1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
            (.letter (some CompiledLetter.even))) ⊗ₖ (Palette.projXH (PD) (PW) o).1)))) := by
    simp only [Palette.sourceRightOH, Palette.sourceRightODiag, Palette.edgeXH, Palette.projXH, Palette.rightActH,
      stateGenH, Alphabet.read', Matrix.mul_assoc]
  rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at h
  exact h

/-- **The source relation on the fibre at the cut** (Section 17): for a family `y` of vectors of the
strand in the range of the vacuum `Q₀` passing the crossing with an involution `G`, `U L_{y_a} U* G P = R_{Φ y_e}` on
`X(a, e)`. -/
theorem cut_source_left_gen (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (cx : CompiledLetter Lf.period) (hx : cx = .odd o)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (y : ∀ a : J₀, (fibreZ pd R Mv).Idx (.letter (some ca)) a a → ℂ)
    (G : ∀ a e : J₀, Matrix ((fibreZ pd R Mv).Idx (.letter (some cx)) a e)
      ((fibreZ pd R Mv).Idx (.letter (some cx)) a e) ℂ)
    (hG : ∀ a e, G a e * G a e = 1)
    (hy : ∀ a, (fibreZ pd R Mv).map (strandZ pd ca ha Q₀) a a *ᵥ y a = y a)
    (hpass : ∀ a e (z : (fibreZ pd R Mv).Idx (.letter (some cx)) a e → ℂ),
      (fibreZ pd R Mv).map (crossZ pd o ca ha cx hx) a e *ᵥ
          ((fibreZ pd R Mv).J (.letter (some ca)) (.letter (some cx)) a e *ᵥ relTensorVec a (y a) z) =
        (fibreZ pd R Mv).J (.letter (some cx)) (.letter (some ca)) a e *ᵥ relTensorVec e (G a e *ᵥ z) (y e))
    (a e : J₀) :
    (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e * (fibreZ pd R Mv).leftMulMat (leftZ pd o ca ha cx hx) (y a) e *
        (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e * G a e *
        (fibreZ pd R Mv).map (projZ pd o cx hx) a e =
      (fibreZ pd R Mv).rightMulMat (rightZ pd o ca ha cx hx)
        ((fibreZ pd R Mv).map (strandZ pd ca ha (Palette.phiUH (PD) (PW) o)) e e *ᵥ y e) a := by
  subst ha hx
  refine RegularFibre.source_left_fibre _ _ _ _ _ _ _ y G _ ?_ ?_ hG hy hpass a e
  · have h := congrArg Subtype.val (Palette.sourceLeftU_palette_vac (PD) o Q₀ hQ)
    dsimp only [Palette.hcomp, Palette.htens, Palette.hid] at h
    have e1 : (Palette.sourceLeftUH (PD) (PW) o).1 = (Palette.edgeXH (PD) (PW) o).1 *
        ((Palette.leftActH (PD) (PW) o).1 * (((1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
            (.letter (some CompiledLetter.even))) ⊗ₖ (Palette.edgeXH (PD) (PW) o).1ᴴ) *
          ((stateGenH (PD) (PW) (Palette.crossGenAX (PD) (PW) o)).1ᴴ *
            ((Palette.projXH (PD) (PW) o).1 ⊗ₖ (1 : Mat (statePalette (PD) (PW)).dim
              (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))))))) := by
      simp only [Palette.sourceLeftUH, Palette.sourceLeftUDiag, Palette.edgeXH, Palette.projXH, Palette.leftActH,
        stateGenH, Alphabet.read', Matrix.mul_assoc]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at h
    exact h
  · exact Palette.crossGenAX_isometry (PD) (PW) o

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
