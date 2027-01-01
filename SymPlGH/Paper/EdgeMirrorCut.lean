module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerFamilyCoords
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQFaithChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQEdgeVec
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEdgeScale

/-!
# The edge with the two sides exchanged, at the fermionic cut (Lemma 17.20, second half)

The second half of the edge lemma of the section on a nonzero moment at an odd degree, without a
hypothesis on the map `φ'`. The setting is the fibre over the pairs at the fermionic cut: the strand
(the wire of the algebra `A₀`) acts on an odd letter on the left and on the right, and the edge of the
odd letter is the edge of the lemma. The algebra `A₀` at a label `c` is read through a coordinate
superalgebra `A`: an injective linear map `sc c` onto the range of the vacuum at `c`, carrying the
product, the unit and the parity of `A` to those of the strand, whose homogeneous elements pass the
crossing with the odd letter with their parities.

`edge_mirror_exists`: at every column label `c` there is a linear map `φ'` of `A` to itself such that
the edge, preceded by the left action of a homogeneous `x`, is the right action of `φ'(x)` followed by
the edge (the right action of `φ'(x)` being the right multiplication by `φ'(x)` after the parity of the
odd letter to the power `|x|`); `φ'` preserves the parities;
`φ'(x y) = (-1)^(|x||y|) φ'(y) φ'(x)` for homogeneous `x`, `y`; and `φ'` carries the unit to the unit.
The map is the fibre of the map `Φ` of the strand (`cutPhiF`), read in the coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeMirrorCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (hRP : ∀ x, pd.RP x = SymPlGH.Evaluation.Ordinary.Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀

variable {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))

/-- The product of the strand over the record field. -/
abbrev mulS : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)) :=
  cutMulG pd Tu Rf (by rw [physRoles_roleOf_coupon]; exact trivial) (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)

/-- The unit of the strand over the record field. -/
abbrev unitS : (cutPalB pd).homSpan .empty (.letter (cutL .even)) :=
  cutUnitG pd Tu Rf (by rw [physRoles_roleOf_coupon]; exact trivial) (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)

include hRP R in
/-- The laws of the left and right actions of the strand on an odd letter at the cut. -/
theorem actLaws (o : Bool) :
    LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o))) (mulS pd Rf) (unitS pd Rf) ∧
      RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o))) (mulS pd Rf) (unitS pd Rf) := by
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcapIn : cutSigIn Tu Rf (.cap (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)] := by
    rw [cutSigIn_cap, Bool.not_not]
  have hA := cutXActLaws_of pd R Tu Rf hRP o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca
    (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr (cutSigIn_copy Tu Rf)
    (cutSigOut_copy Tu Rf) (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  refine ⟨?_, ?_⟩
  · rw [actLX_eq_gRZ pd R Tu Rf o hcu hca (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn
      (cutSigOut_cap Tu Rf (!o))]
    exact hA.1
  · rw [actRX_eq_gRZ pd R Tu Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o)]
    exact hA.2

include hRP in
/-- The edge of an odd letter at the cut is unitary up to a nonzero scalar on the range of the read
projection, and the read projection fixes it on both sides. -/
theorem edge_unitary (o : Bool) (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a c : J₀,
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
          ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c)ᴴ =
        κ • (cutFibreF pd R Mv).map (cutRPX pd o) a c ∧
      (cutFibreF pd R Mv).map (cutRPX pd o) a c * (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c =
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c ∧
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c * (cutFibreF pd R Mv).map (cutRPX pd o) a c =
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
  obtain ⟨t, htE⟩ := cutF_edge pd R Mv o Tu Rf h
  have hscale := cutFC_adj_edge_scale pd R Mv o Tu Rf hRP h
  by_cases ht : t = 0
  · refine ⟨1, one_ne_zero, fun a c => ?_⟩
    have hE0 : (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c = 0 :=
      (htE a c).trans (by rw [ht]; exact zero_smul _ _)
    have hP0 : (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0 := by
      have h1 := hscale a c
      rw [hE0, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left edgeScale_ne_zero
    rw [hE0, hP0]
    exact ⟨by rw [Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero], by rw [Matrix.zero_mul],
      by rw [Matrix.zero_mul]⟩
  · refine ⟨star t * t, mul_ne_zero (star_ne_zero.mpr ht) ht, fun a c => ?_⟩
    exact cutFC_edge_unit hRP o Rf h t ht htE a c

include hRP in
/-- **Lemma 17.20, second half: the edge with the two sides exchanged.** At the fermionic cut, let
`A` be a coordinate superalgebra of the strand: injective linear maps `sc c` onto the range of the
vacuum at every label, carrying the product, the unit and the parity of `A` to those of the strand,
such that every homogeneous element of `A` passes the crossing with the odd letter with its parity.
Then at every label `c` there is a linear map `φ'` of `A` to itself such that

* the edge `E`, preceded by the left action of a homogeneous element `x` of degree `|x|`, is the right
  action of `φ'(x)` (the right multiplication after the parity of the odd letter to the power `|x|`)
  followed by `E`;
* `φ'` preserves the parities;
* `φ'(x y) = (-1)^(|x||y|) φ'(y) φ'(x)` for homogeneous `x`, `y`;
* `φ'` carries the unit to the unit. -/
theorem edge_mirror_exists (o : Bool) (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : SymPlGH.Evaluation.Ordinary.Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    {A : FinSuperStarAlgebra}
    (sc : ∀ a : J₀, (Fin A.N → ℂ) →ₗ[ℂ] ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ))
    (hmul : ∀ a x y, sc a (A.mul x y) = (cutFibreF pd R Mv).leftMul (mulS pd Rf) (sc a x) a (sc a y))
    (hunit : ∀ a, sc a A.u = (cutFibreF pd R Mv).unitVec (unitS pd Rf) a)
    (hgr : ∀ a x, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ sc a x =
      sc a (A.γ *ᵥ x))
    (hsurj : ∀ a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
      ∃ x, v = sc a x)
    (hinj : ∀ a x, sc a x = 0 → x = 0)
    (hvac : ∀ x a, cutVacF pd R Mv Q₀ a *ᵥ sc a x = sc a x)
    (hpass : ∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) →
      CutPassesX pd R Mv o (if b then 1 else 0) fun a => sc a x)
    (c : J₀) :
    ∃ φ' : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ a : J₀,
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
            (cutFibreF pd R Mv).leftMulMat (actLX pd o) (sc a x) c =
          (cutFibreF pd R Mv).rightMulMat (actRX pd o) (sc c (φ' x)) a *
            (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c *
            (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) ∧
      (∀ x, φ' (A.γ *ᵥ x) = A.γ *ᵥ φ' x) ∧
      (∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
        φ' (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (φ' y) (φ' x)) ∧
      φ' A.u = A.u := by
  obtain ⟨hL, hRl⟩ := actLaws pd hRP R Rf o
  obtain ⟨κ, hκ, hE⟩ := edge_unitary pd hRP R Mv Rf o h
  set Φ := cutPhiF pd R Mv o c
  have hΦr : ∀ x, ∃ x', Φ *ᵥ sc c x = sc c x' := fun x =>
    hsurj c _ (cutPhiF_range pd R Mv o Q₀ hQ c _ (hvac x c))
  set φ' := RegularFibre.coordMap (cutFibreF pd R Mv) sc c (hinj c) Φ hΦr
  have hsc : ∀ x, sc c (φ' x) = Φ *ᵥ sc c x := RegularFibre.sc_coordMap (cutFibreF pd R Mv) sc c (hinj c) Φ hΦr
  have hlaw : ∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ a : J₀,
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
          (cutFibreF pd R Mv).leftMulMat (actLX pd o) (sc a x) c =
        (cutFibreF pd R Mv).rightMulMat (actRX pd o) (sc c (φ' x)) a *
          (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c *
          (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    intro x b hb a
    have e := cutFC_edge_left pd R Mv o Tu Rf h Q₀ hQ (if b then 1 else 0) (fun a => sc a x)
      (fun a => hvac x a) (hpass x b hb) a c
    rw [cutParPowX_eq_gradPow] at e
    rw [hsc]
    exact e
  have hγφ : ∀ x, φ' (A.γ *ᵥ x) = A.γ *ᵥ φ' x := fun x =>
    RegularFibre.sc_inj (cutFibreF pd R Mv) sc c (hinj c)
      (by rw [hsc, ← hgr, cutPhiF_grading, ← hsc, hgr])
  refine ⟨φ', hlaw, hγφ, fun x y bx by' hx hy => ?_, ?_⟩
  · refine RegularFibre.sc_inj (cutFibreF pd R Mv) sc c (hinj c) ?_
    rw [hsc, _root_.map_smul, hmul c (φ' y) (φ' x), hsc, hsc]
    refine RegularFibre.edge_anti' (cutFibreF pd R Mv) (mulS pd Rf) (cutRPX pd o) (actLX pd o) hL.1
      (actRX pd o) hRl.1 (cutFermionFibre pd R Mv).pairPar (cutF_hparMap pd R Mv) (cutF_hparJ pd R Mv)
      (fun a c => (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) (fun _ _ => κ) (fun _ _ => hκ)
      (fun a c => (hE a c).1) (cutFermion_faithR pd R Mv hRP o) c (fun a => sc a x) (fun a => sc a y)
      (fun a => sc a (A.mul x y)) bx by' _ _ _ (fun a => hmul a x y)
      (fun a => by rw [← hsc]; exact hlaw x bx hx a) (fun a => by rw [← hsc]; exact hlaw y by' hy a)
      (fun a => by rw [← hsc]; exact hlaw _ _ (RegularFibre.γ_mul_bit hx hy) a) ?_
    rw [← cutPhiF_grading, hgr, hy]
    cases by'
    · rfl
    · simp only [↓reduceIte, map_neg, Matrix.mulVec_neg]
      rfl
  · refine RegularFibre.sc_inj (cutFibreF pd R Mv) sc c (hinj c) ?_
    rw [hsc, hunit]
    refine RegularFibre.edge_unit' (cutFibreF pd R Mv) (unitS pd Rf) (cutRPX pd o) (actLX pd o) hL.2.1
      (actRX pd o) hRl.2.1 (fun a c => (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c)
      (fun _ _ => κ) (fun _ _ => hκ) (fun a c => (hE a c).1) (fun a c => (hE a c).2.1) (fun a c => (hE a c).2.2)
      (cutFermion_faithR pd R Mv hRP o) c _ fun a => ?_
    have e := hlaw A.u false (by simp [FinSuperStarAlgebra.γ_u]) a
    simp only [hsc, hunit, RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one] at e
    exact e

end SymPlGH.Paper.EdgeMirrorCut
