module

public import SymPlGH.Paper.EdgeMirrorSuperPoints

/-!
# The edge at the fermionic cut (Lemma 17.20, first half)

The first half of the edge lemma of the section on a nonzero moment at an odd degree, at the fibre
over the pairs at the fermionic cut, the companion of `edge_mirror_exists`. The algebra `A₀` at a
label is read through a coordinate superalgebra `A` (an injective linear map `sc a` onto the range
of the vacuum at `a`, carrying the product, the unit and the parity of `A` to those of the strand,
whose homogeneous elements pass the crossing with the odd letter with their parities).

* `edge_exists`: at every row label `a` there is a linear map `φ` of `A` to itself such that the
  edge, preceded by the right action of a homogeneous `x` (the right multiplication by `x` after the
  parity of the odd letter to the power `|x|`), is the edge followed by the left action of `φ(x)`;
  `φ` preserves the parities; `φ(x y) = (-1)^(|x||y|) φ(y) φ(x)` for homogeneous `x`, `y`; and `φ`
  carries the unit to the unit. The map is the fibre of the map `Ψ` of the strand (`cutPsiF`).
* `edge_superPoints`: the same with `A` the coordinate superalgebra of super points of the strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Paper.EdgeMirrorCut
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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

/-- The parity of the odd letter to a power commutes with the edge. -/
theorem gradPow_edge_comm {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (b : Bool) (a c : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
        (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c =
      (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c *
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
  cases b
  · simp only [RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, Matrix.one_mul]
  · simp only [RegularFibre.gradPow, ↓reduceIte]
    exact cutF_hparMap pd R Mv _ a c

/-- The two forms of the law of the edge with the right action: `E ρ_x = λ_v Γ^b E` if and only if
`E (ρ_x Γ^b) = λ_v E`. -/
theorem edge_right_forms {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (b : Bool) (a c : J₀)
    (X L : Matrix ((cutFibreF pd R Mv).Idx (.letter (cutL (.odd o))) a c)
      ((cutFibreF pd R Mv).Idx (.letter (cutL (.odd o))) a c) ℂ)
    (hX : (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c * X =
      L * (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c *
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
        (X * (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c) =
      L * (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
  have hsq := RegularFibre.gradPow_mul (cutFibreF pd R Mv) (Y := .letter (cutL (.odd o)))
    (cutFermionFibre pd R Mv).pairPar b b a c
  rw [Bool.xor_self] at hsq
  simp only [RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte] at hsq
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, gradPow_edge_comm pd R Mv Rf o h b a c, ← Matrix.mul_assoc,
    Matrix.mul_assoc L, hsq, Matrix.mul_one]

include hRP in
/-- **Lemma 17.20, first half, with the coordinates of `1 ⊗ φ`.** At the fermionic cut, let `A` be a coordinate
superalgebra of the strand: injective linear maps `sc a` onto the range of the vacuum at every
label, carrying the product, the unit and the parity of `A` to those of the strand, such that every
homogeneous element of `A` passes the crossing with the odd letter with its parity. Then at every
label `a` there is a linear map `φ` of `A` to itself such that

* the edge `E`, preceded by the right action of a homogeneous element `x` of degree `|x|` (the right
  multiplication by `x` after the parity of the odd letter to the power `|x|`), is the edge followed by the left action of `φ(x)`;
* `φ` preserves the parities;
* `φ(x y) = (-1)^(|x||y|) φ(y) φ(x)` for homogeneous `x`, `y`;
* `φ` carries the unit to the unit;
* `φ` is read in the coordinates of `A` from the map `Ψ` of the strand (`cutPsiF`), the
  coordinates of `1 ⊗ φ`. -/
theorem edge_exists_coords {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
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
    (a : J₀) :
    ∃ φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ c : J₀,
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
            ((cutFibreF pd R Mv).rightMulMat (actRX pd o) (sc c x) a *
              (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c) =
          (cutFibreF pd R Mv).leftMulMat (actLX pd o) (sc a (φ x)) c *
            (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) ∧
      (∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x) ∧
      (∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
        φ (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (φ y) (φ x)) ∧
      φ A.u = A.u ∧
      (∀ x, sc a (φ x) = cutPsiF pd R Mv o a *ᵥ sc a x) := by
  obtain ⟨hL, hRl⟩ := actLaws pd hRP R Rf o
  obtain ⟨κ, hκ, hE⟩ := edge_unitary pd hRP R Mv Rf o h
  set Ψ := cutPsiF pd R Mv o a
  have hΨr : ∀ x, ∃ x', Ψ *ᵥ sc a x = sc a x' := fun x =>
    hsurj a _ (cutPsiF_range pd R Mv o Q₀ hQ a _ (hvac x a))
  set φ := RegularFibre.coordMap (cutFibreF pd R Mv) sc a (hinj a) Ψ hΨr
  have hsc : ∀ x, sc a (φ x) = Ψ *ᵥ sc a x := RegularFibre.sc_coordMap (cutFibreF pd R Mv) sc a (hinj a) Ψ hΨr
  have hlaw : ∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ c : J₀,
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
          (cutFibreF pd R Mv).rightMulMat (actRX pd o) (sc c x) a =
        (cutFibreF pd R Mv).leftMulMat (actLX pd o) (sc a (φ x)) c *
          (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c *
          (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    intro x b hb c
    have e := cutFC_edge_right pd R Mv o Tu Rf h Q₀ hQ (if b then 1 else 0) (fun a => sc a x)
      (fun a => hvac x a) (hpass x b hb) a c
    rw [cutParPowX_eq_gradPow] at e
    rw [hsc]
    exact e
  have hγφ : ∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x := fun x =>
    RegularFibre.sc_inj (cutFibreF pd R Mv) sc a (hinj a)
      (by rw [hsc, ← hgr, cutPsiF_grading, ← hsc, hgr])
  refine ⟨φ, fun x b hb c => edge_right_forms pd R Mv Rf o h b a c _ _ (hlaw x b hb c), hγφ,
    fun x y bx by' hx hy => ?_, ?_, hsc⟩
  · refine RegularFibre.sc_inj (cutFibreF pd R Mv) sc a (hinj a) ?_
    rw [hsc, _root_.map_smul, hmul a (φ y) (φ x), hsc, hsc, Bool.and_comm]
    refine RegularFibre.edge_anti (cutFibreF pd R Mv) (mulS pd Rf) (cutRPX pd o) (actLX pd o) hL.1
      (actRX pd o) hRl.1 (cutFermionFibre pd R Mv).pairPar (cutF_hparMap pd R Mv) (cutF_hparJ pd R Mv)
      (fun a c => (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) (fun _ _ => κ) (fun _ _ => hκ)
      (fun a c => (hE a c).1) (cutFermion_faithL pd R Mv hRP o) a (fun c => sc c x) (fun c => sc c y)
      (fun c => sc c (A.mul x y)) bx by' _ _ _ (fun c => hmul c x y)
      (fun c => by rw [← hsc]; exact hlaw x bx hx c) (fun c => by rw [← hsc]; exact hlaw y by' hy c)
      (fun c => by rw [← hsc]; exact hlaw _ _ (RegularFibre.γ_mul_bit hx hy) c) ?_
    rw [← cutPsiF_grading, hgr, hx]
    cases bx
    · rfl
    · simp only [↓reduceIte, map_neg, Matrix.mulVec_neg]
      rfl
  · refine RegularFibre.sc_inj (cutFibreF pd R Mv) sc a (hinj a) ?_
    rw [hsc, hunit]
    refine RegularFibre.edge_unit (cutFibreF pd R Mv) (unitS pd Rf) (cutRPX pd o) (actLX pd o) hL.2.1
      (actRX pd o) hRl.2.1 (fun a c => (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c)
      (fun _ _ => κ) (fun _ _ => hκ) (fun a c => (hE a c).1) (fun a c => (hE a c).2.1) (fun a c => (hE a c).2.2)
      (cutFermion_faithL pd R Mv hRP o) a _ fun c => ?_
    have e := hlaw A.u false (by simp [FinSuperStarAlgebra.γ_u]) c
    simp only [hsc, hunit, RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one] at e
    exact e

include hRP in
/-- **Lemma 17.20, first half: the edge.** At the fermionic cut, let `A` be a coordinate
superalgebra of the strand: injective linear maps `sc a` onto the range of the vacuum at every
label, carrying the product, the unit and the parity of `A` to those of the strand, such that every
homogeneous element of `A` passes the crossing with the odd letter with its parity. Then at every
label `a` there is a linear map `φ` of `A` to itself such that

* the edge `E`, preceded by the right action of a homogeneous element `x` of degree `|x|` (the right
  multiplication by `x` after the parity of the odd letter to the power `|x|`), is the edge followed by the left action of `φ(x)`;
* `φ` preserves the parities;
* `φ(x y) = (-1)^(|x||y|) φ(y) φ(x)` for homogeneous `x`, `y`;
* `φ` carries the unit to the unit. -/
theorem edge_exists {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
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
    (a : J₀) :
    ∃ φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ c : J₀,
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
            ((cutFibreF pd R Mv).rightMulMat (actRX pd o) (sc c x) a *
              (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c) =
          (cutFibreF pd R Mv).leftMulMat (actLX pd o) (sc a (φ x)) c *
            (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) ∧
      (∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x) ∧
      (∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
        φ (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (φ y) (φ x)) ∧
      φ A.u = A.u := by
  obtain ⟨φ, h1, h2, h3, h4, -⟩ := edge_exists_coords pd hRP R Mv Rf o h Q₀ hQ sc hmul hunit hgr hsurj hinj hvac hpass a
  exact ⟨φ, h1, h2, h3, h4⟩

include hRP in
/-- **Lemma 17.20, second half, with the coordinates of `1 ⊗ φ'`.** At the fermionic cut, let
`A` be a coordinate superalgebra of the strand: injective linear maps `sc c` onto the range of the
vacuum at every label, carrying the product, the unit and the parity of `A` to those of the strand,
such that every homogeneous element of `A` passes the crossing with the odd letter with its parity.
Then at every label `c` there is a linear map `φ'` of `A` to itself such that

* the edge `E`, preceded by the left action of a homogeneous element `x` of degree `|x|`, is `E`
  followed by the right action of `φ'(x)` (the right multiplication after the parity of the odd letter
  to the power `|x|`);
* `φ'` preserves the parities;
* `φ'(x y) = (-1)^(|x||y|) φ'(y) φ'(x)` for homogeneous `x`, `y`;
* `φ'` carries the unit to the unit;
* `φ'` is read in the coordinates of `A` from the map `Φ` of the strand (`cutPhiF`), the
  coordinates of `1 ⊗ φ'`. -/
theorem edge_mirror_exists_coords {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool) (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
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
      φ' A.u = A.u ∧
      (∀ x, sc c (φ' x) = cutPhiF pd R Mv o c *ᵥ sc c x) := by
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
  refine ⟨φ', hlaw, hγφ, fun x y bx by' hx hy => ?_, ?_, hsc⟩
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

end SymPlGH.Paper.EdgeCut
