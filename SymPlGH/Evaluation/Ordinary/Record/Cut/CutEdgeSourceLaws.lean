module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StateXProjAbsorb
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The edge carries the units of one side to the units of the other at the cut

Lemma 17.20: `U(a_b z) = (-1)^(|a||z|) (U z) Φ_c(a_c)` and `U(z a_c) = (-1)^(|a||z|) Ψ_b(a_b) (U
z)`, with the component of `Φ` at the new label of that coefficient.

The read projection is absorbed by the edge and the actions (`edgeProj_route`, `rightActProj_route`,
`leftActProj_route`) and the edge is unitary on its range (`edgeUnit_route`, `edgeUnit'_route`). So the source
relations on the fibre (`cut_source_right_gen`, `cut_source_left_gen`) become, for a family `y` of vectors of the
strand in the range of the vacuum passing the crossing with an even involution `G`:

* `U R_{y_e} = L_{Ψ y_a} G U` and `U L_{y_a} = R_{Φ y_e} G U` on `X(a, e)` (`edge_right_gen`, `edge_left_gen`): the
  Ψ-family form, `Ψ y_a = Ψ_a(y_a)` read at the left label only;
* at the cut, with the edge `E = s U` of the record (`cutReadingB_G_edgeLetter`) and the actions `actRX`, `actLX` of
  the strand (`cutF_actRX`, `cutF_actLX`): `E R_{y_e} = L_{Ψ y_a} G E` and `E L_{y_a} = R_{Φ y_e} G E`
  (`cutF_edge_right`, `cutF_edge_left`), and `E* E = E E* = |s|² P` (`cutF_edge_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- A right action absorbing a map of its module input absorbs its fibre. -/
theorem rightMulMat_absorb {N A : Word L} (ν : F.homSpan (.tensor A N) A) (P : F.homSpan A A)
    (h : ν.1 * (P.1 ⊗ₖ (1 : Mat F.dim N N)) = ν.1) {b : Lab} (u : R.Idx N b b → ℂ) (a : Lab) :
    R.rightMulMat ν u a * R.map P a b = R.rightMulMat ν u a := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, rightMulMat_mulVec, rightMulMat_mulVec]
  unfold rightMul
  rw [← map_tensor_one_J R P, mulVec_mulVec, ← R.map_comp]
  congr 2
  exact Subtype.ext h

/-- A left action absorbing a map of its module input absorbs its fibre. -/
theorem leftMulMat_absorb {N A : Word L} (μ : F.homSpan (.tensor N A) A) (P : F.homSpan A A)
    (h : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ P.1) = μ.1) {a : Lab} (u : R.Idx N a a → ℂ) (b : Lab) :
    R.leftMulMat μ u b * R.map P a b = R.leftMulMat μ u b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, leftMulMat_mulVec, leftMulMat_mulVec]
  unfold leftMul
  rw [← map_one_tensor_J R P, mulVec_mulVec, ← R.map_comp]
  congr 2
  exact Subtype.ext h

/-- **An edge carrying one action into the other through the read projection.** From `U R U* G P = L`, `P U = U`,
`U* U = P`, `R P = R`, `G U = U G` and `G² = 1`: `U R = L G U`. -/
theorem edge_of_source {n : Type} [Fintype n] [DecidableEq n] (U Ud Pm Rm Lm G : Matrix n n ℂ)
    (hcore : U * Rm * Ud * G * Pm = Lm) (hPU : Pm * U = U) (hUU : Ud * U = Pm) (hRP : Rm * Pm = Rm)
    (hGU : G * U = U * G) (hG : G * G = 1) : U * Rm = Lm * G * U := by
  rw [← hcore]
  calc U * Rm = U * Rm * (Ud * U) * (G * G) := by rw [hUU, hG, Matrix.mul_one, Matrix.mul_assoc, hRP]
    _ = U * Rm * Ud * (G * U) * G := by
        rw [hGU]
        simp only [Matrix.mul_assoc]
    _ = U * Rm * Ud * G * (Pm * U) * G := by
        rw [hPU]
        simp only [Matrix.mul_assoc]
    _ = U * Rm * Ud * G * Pm * (G * U) := by
        rw [hGU]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter stateGenH codeFree
  RoleParity)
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

/-! ## The edge and the read projection on the fibre -/

section EdgeFacts

variable (o : Bool) (cx : CompiledLetter Lf.period) (hx : cx = .odd o) (a e : J₀)

/-- The fibre of the pair projection is absorbed by the fibre of the edge. -/
theorem fibreZ_proj_edge :
    (fibreZ pd R Mv).map (projZ pd o cx hx) a e * (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e =
      (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e := by
  subst hx
  rw [← RegularFibre.map_comp]
  congr 1
  exact Subtype.ext (Palette.edgeProj_route (PD) (PW) o)

/-- The fibre of the adjoint edge times the edge is the fibre of the pair projection. -/
theorem fibreZ_adj_edge :
    (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e * (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e =
      (fibreZ pd R Mv).map (projZ pd o cx hx) a e := by
  subst hx
  rw [← RegularFibre.map_comp]
  congr 1
  exact Subtype.ext (Palette.edgeUnit_route (PD) (PW) o)

/-- The fibre of the edge times its adjoint is the fibre of the pair projection. -/
theorem fibreZ_edge_adj :
    (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e * (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e =
      (fibreZ pd R Mv).map (projZ pd o cx hx) a e := by
  subst hx
  rw [← RegularFibre.map_comp]
  congr 1
  exact Subtype.ext (Palette.edgeUnit'_route (PD) (PW) o)

/-- The fibre projection is absorbed by right multiplication at the strand. -/
theorem fibreZ_right_proj (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (u : (fibreZ pd R Mv).Idx (.letter (some ca)) e e → ℂ) :
    (fibreZ pd R Mv).rightMulMat (rightZ pd o ca ha cx hx) u a * (fibreZ pd R Mv).map (projZ pd o cx hx) a e =
      (fibreZ pd R Mv).rightMulMat (rightZ pd o ca ha cx hx) u a := by
  subst hx ha
  have h : (rightZ pd o _ rfl _ rfl).1 * ((projZ pd o _ rfl).1 ⊗ₖ
      (1 : Mat (stateZPalette (PD) (PW) pd.Z).dim (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even)))) = (rightZ pd o _ rfl _ rfl).1 :=
    Palette.rightActProj_route (PD) (PW) o
  exact RegularFibre.rightMulMat_absorb (fibreZ pd R Mv) (rightZ pd o _ rfl _ rfl) (projZ pd o _ rfl) h u a

/-- The fibre projection is absorbed by left multiplication at the strand. -/
theorem fibreZ_left_proj (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (u : (fibreZ pd R Mv).Idx (.letter (some ca)) a a → ℂ) :
    (fibreZ pd R Mv).leftMulMat (leftZ pd o ca ha cx hx) u e * (fibreZ pd R Mv).map (projZ pd o cx hx) a e =
      (fibreZ pd R Mv).leftMulMat (leftZ pd o ca ha cx hx) u e := by
  subst hx ha
  have h : (leftZ pd o _ rfl _ rfl).1 * ((1 : Mat (stateZPalette (PD) (PW) pd.Z).dim
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) ⊗ₖ (projZ pd o _ rfl).1) =
      (leftZ pd o _ rfl _ rfl).1 :=
    Palette.leftActProj_route (PD) (PW) o
  exact RegularFibre.leftMulMat_absorb (fibreZ pd R Mv) (leftZ pd o _ rfl _ rfl) (projZ pd o _ rfl) h u e

end EdgeFacts

/-! ## The Ψ-family form of the edge identities on the fibre -/

variable (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx : CompiledLetter Lf.period)
  (hx : cx = .odd o)
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
  (y : ∀ a : J₀, (fibreZ pd R Mv).Idx (.letter (some ca)) a a → ℂ)
  (G : ∀ a e : J₀, Matrix ((fibreZ pd R Mv).Idx (.letter (some cx)) a e)
    ((fibreZ pd R Mv).Idx (.letter (some cx)) a e) ℂ)
  (hG : ∀ a e, G a e * G a e = 1)
  (hGU : ∀ a e, G a e * (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e =
    (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e * G a e)
  (hy : ∀ a, (fibreZ pd R Mv).map (strandZ pd ca ha Q₀) a a *ᵥ y a = y a)
  (hpass : ∀ a e (z : (fibreZ pd R Mv).Idx (.letter (some cx)) a e → ℂ),
    (fibreZ pd R Mv).map (crossZ pd o ca ha cx hx) a e *ᵥ
        ((fibreZ pd R Mv).J (.letter (some ca)) (.letter (some cx)) a e *ᵥ relTensorVec a (y a) z) =
      (fibreZ pd R Mv).J (.letter (some cx)) (.letter (some ca)) a e *ᵥ relTensorVec e (G a e *ᵥ z) (y e))

include hQ hG hGU hy hpass in
/-- **The edge identity for the right action, in the Ψ-family form** (Lemma 17.20):
`U R_{y_e} = L_{Ψ_a(y_a)} G U` on `X(a, e)`. -/
theorem edge_right_gen (a e : J₀) :
    (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e * (fibreZ pd R Mv).rightMulMat (rightZ pd o ca ha cx hx) (y e) a =
      (fibreZ pd R Mv).leftMulMat (leftZ pd o ca ha cx hx)
          ((fibreZ pd R Mv).map (strandZ pd ca ha (Palette.psiH (PD) (PW) o)) a a *ᵥ y a) e * G a e *
        (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e :=
  RegularFibre.edge_of_source _ _ _ _ _ _
    (cut_source_right_gen pd R Mv o ca ha cx hx Q₀ hQ y G hy hpass a e)
    (fibreZ_proj_edge pd R Mv o cx hx a e) (fibreZ_adj_edge pd R Mv o cx hx a e)
    (fibreZ_right_proj pd R Mv o cx hx a e ca ha (y e)) (hGU a e) (hG a e)

include hQ hG hGU hy hpass in
/-- **The edge identity for the left action, in the Φ-family form** (Lemma 17.20):
`U L_{y_a} = R_{Φ_e(y_e)} G U` on `X(a, e)`. -/
theorem edge_left_gen (a e : J₀) :
    (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e * (fibreZ pd R Mv).leftMulMat (leftZ pd o ca ha cx hx) (y a) e =
      (fibreZ pd R Mv).rightMulMat (rightZ pd o ca ha cx hx)
          ((fibreZ pd R Mv).map (strandZ pd ca ha (Palette.phiUH (PD) (PW) o)) e e *ᵥ y e) a * G a e *
        (fibreZ pd R Mv).map (edgeZ pd o cx hx) a e :=
  RegularFibre.edge_of_source _ _ _ _ _ _
    (cut_source_left_gen pd R Mv o ca ha cx hx Q₀ hQ y G hG hy hpass a e)
    (fibreZ_proj_edge pd R Mv o cx hx a e) (fibreZ_adj_edge pd R Mv o cx hx a e)
    (fibreZ_left_proj pd R Mv o cx hx a e ca ha (y a)) (hGU a e) (hG a e)

/-! ## At the cut -/

section Cut

omit hQ hG hGU hy hpass

/-- Maps of a regular fibre with the same fibres have the same right multiplications. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.RegularFibre.rightMulMat_congr {L : Type} {F : Alphabet L} {Lab : Type}
    [Fintype Lab] [DecidableEq Lab] (Rg : RegularFibre F Lab) {N A : Word L} (ν ν' : F.homSpan (.tensor A N) A)
    (h : ∀ a b, Rg.map ν a b = Rg.map ν' a b) {b : Lab} (u : Rg.Idx N b b → ℂ) (a : Lab) :
    Rg.rightMulMat ν u a = Rg.rightMulMat ν' u a := by
  simp only [RegularFibre.rightMulMat, RegularFibre.rightMul, h]

/-- Maps of a regular fibre with the same fibres have the same left multiplications. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.RegularFibre.leftMulMat_congr {L : Type} {F : Alphabet L} {Lab : Type}
    [Fintype Lab] [DecidableEq Lab] (Rg : RegularFibre F Lab) {N A : Word L} (μ μ' : F.homSpan (.tensor N A) A)
    (h : ∀ a b, Rg.map μ a b = Rg.map μ' a b) {a : Lab} (u : Rg.Idx N a a → ℂ) (b : Lab) :
    Rg.leftMulMat μ u b = Rg.leftMulMat μ' u b := by
  simp only [RegularFibre.leftMulMat, RegularFibre.leftMul, h]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))

include T Rf in
/-- **The right action through the split at the cut on the fibre over the pairs.** -/
theorem cutF_actRX (a b : J₀) :
    (cutFibreF pd R Mv).map (actRX pd o) a b =
      (fibreZ pd R Mv).map (rightZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a b :=
  fibreZ_map_congr pd R Mv _ _ (((cutReadingB_G_eq pd R (actRX pd o)).symm.trans (G_actRX pd R T Rf o)).trans
    (cutG_rightAct_gen pd R o _ (cutL_eq _) _ (cutL_eq _))) a b

include T Rf in
/-- **The left action at the cut on the fibre over the pairs.** -/
theorem cutF_actLX (a b : J₀) :
    (cutFibreF pd R Mv).map (actLX pd o) a b =
      (fibreZ pd R Mv).map (leftZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a b :=
  fibreZ_map_congr pd R Mv _ _ (((cutReadingB_G_eq pd R (actLX pd o)).symm.trans (G_actLX pd R T Rf o)).trans
    (cutG_leftAct_gen pd R o _ (cutL_eq _) _ (cutL_eq _))) a b

/-- **The read projection at the cut on the fibre over the pairs.** -/
theorem cutF_RPX (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)) (a b : J₀) :
    (cutFibreF pd R Mv).map (cutRPX pd o) a b = (fibreZ pd R Mv).map (projZ pd o _ (cutL_eq (.odd o))) a b :=
  fibreZ_map_congr pd R Mv _ _ (((cutReadingB_G_eq pd R (cutRPX pd o)).symm.trans (G_cutRPX pd R hRP o)).trans
    (cutG_proj_gen pd R o _ (cutL_eq _))) a b

/-- **The edge at the cut on the fibre over the pairs is a multiple of the edge of the odd strand.** -/
theorem cutF_edge (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) :
    ∃ s : ℂ, ∀ a b : J₀, (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a b =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b := by
  obtain ⟨s, hs⟩ := cutReadingB_G_edgeLetter pd R T Rf o h
  refine ⟨s, fun a b => ?_⟩
  rw [cutFibreF_map_eq, ← RegularFibre.map_smul]
  refine fibreZ_map_congr pd R Mv _ _ ?_ a b
  rw [(stateZReading pd.Z R).G_smul, ← cutG_edge_gen pd R o _ (cutL_eq _)]
  exact (cutReadingB_G_eq pd R _).symm.trans hs

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
