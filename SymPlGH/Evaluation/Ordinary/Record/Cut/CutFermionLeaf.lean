module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLineLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutVecUnitLawsB
public import SymPlGH.Evaluation.Ordinary.Record.LeafCapAt
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLeafCut

/-!
# The unit law of the odd leaf at the cut, over the pairs

Theorem 17.23 (if `z` in `X` is the image of the unit vector of a line, then `z a = alpha(a) z`, and an adjoint
endpoint has the dual expression), Lemma 17.27 (a line endpoint on `X` satisfies `z a = alpha(a) z`.
After removing the implementer it commutes with every matrix unit), Lemma 17.27 (at a line endpoint the
two slots are connected by the endpoint matrix).

The inverse of the neutral isomorphism of a line (`fibreLineUnpass`) is again multiplicative, unital, preserves the star
and is even, so it carries the units at `a` to their conjugates at `τ a` by a homogeneous implementer
(`lineUnpassImplF`). The odd leaf of a line is the cap of the odd letter after the endpoint of the line on the odd
weight (`cut_leaf_cap_at`). For the units `x'` conjugated at `τ a` by this implementer, the odd weight carries the left
multiplication by `x'_{τ a}` to the left multiplication by `α_a x'_{τ a} = x_a`; with the laws of the cap for `x'`
and `x` and the root, the leaf sees the left unit conjugated by the inverse implementer as the right unit
(`cutF_unitOddLeaf`, the field `hmOddLeaf`), the sign of the line coordinate carried by the twist of the implementer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Ordinary.TypedRecord (SwapLaws)
open scoped Matrix Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {Ll N : Word L} (τ : Lab ≃ Lab)
  (hL : ∀ b c, Fintype.card (R.Idx Ll b c) = if c = τ b then 1 else 0)
  {s : F.homSpan (.tensor Ll N) (.tensor N Ll)} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N}
  (hS : SwapLaws s μ η)

include hS in
/-- Unpassing a line preserves the neutral multiplication. -/
theorem fibreLineUnpass_mul (a : Lab) (v v' : R.Idx N a a → ℂ) :
    R.fibreLineUnpass τ hL s a (R.leftMul μ v a v') =
      R.leftMul μ (R.fibreLineUnpass τ hL s a v) (τ a) (R.fibreLineUnpass τ hL s a v') := by
  conv_lhs => rw [← R.fibreLinePass_inv τ hL hS a v, ← R.fibreLinePass_inv τ hL hS a v']
  rw [← R.fibreLinePass_mul τ hL hS, R.inv_fibreLinePass τ hL hS]

include hS in
/-- Unpassing a line preserves the unit. -/
theorem fibreLineUnpass_unit (a : Lab) : R.fibreLineUnpass τ hL s a (R.unitVec η a) = R.unitVec η (τ a) := by
  rw [← R.fibreLinePass_unit τ hL hS a, R.inv_fibreLinePass τ hL hS]

variable (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hfrob : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

include hS hηL hηR hfrob in
/-- Unpassing a line commutes with the star. -/
theorem fibreLineUnpass_starL (a : Lab) (v : R.Idx N a a → ℂ) :
    R.fibreLineUnpass τ hL s a (R.starL (R.cupVec μ η) v) = R.starL (R.cupVec μ η) (R.fibreLineUnpass τ hL s a v) := by
  conv_lhs => rw [← R.fibreLinePass_inv τ hL hS a v]
  rw [← R.fibreLinePass_starL τ hL hS hηL hηR hfrob, R.inv_fibreLinePass τ hL hS]

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

include hS hparMap hparJ in
/-- Unpassing a line commutes with the grading. -/
theorem fibreLineUnpass_grading (a : Lab) (v : R.Idx N a a → ℂ) :
    gradingOp (par N (τ a) (τ a)) *ᵥ R.fibreLineUnpass τ hL s a v =
      R.fibreLineUnpass τ hL s a (gradingOp (par N a a) *ᵥ v) := by
  conv_rhs => rw [← R.fibreLinePass_inv τ hL hS a v]
  rw [R.fibreLinePass_grading τ hL par hparMap hparJ, R.inv_fibreLinePass τ hL hS]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp sgn)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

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
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
  (τ : LineLetter Lf.period → J₀ ≃ J₀)
  (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
    Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
  (upar : Blk → Fin B → ZMod 2)

/-- The property of an implementer of the inverse of the neutral isomorphism of the line `ℓ` at `a`. -/
def LineUnpassSpec (ℓ : LineLetter Lf.period) (a : J₀) (I : UnitImpl Blk B) : Prop :=
  (∀ i p q, (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a (x i p q a) =
    I.conj (fun j r s => x j r s (τ ℓ a)) i p q) ∧
  ∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 → upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q

open Classical in
/-- **The implementer of the inverse of the neutral isomorphism of a line at `a`**: one with `LineUnpassSpec`, the
trivial implementer if there is none. -/
def lineUnpassImplF (ℓ : LineLetter Lf.period) (a : J₀) : UnitImpl Blk B :=
  if h : ∃ I, LineUnpassSpec pd R Mv x τ hτ upar ℓ a I then h.choose else UnitImpl.refl Blk B

/-- The unpassing implementer of a line at the fermionic cut is homogeneous for the unit parities. -/
theorem lineUnpassImplF_homog (ℓ : LineLetter Lf.period) (a : J₀) (i : Blk) (r p q s : Fin B)
    (h : (lineUnpassImplF pd R Mv x τ hτ upar ℓ a).W i r p * (lineUnpassImplF pd R Mv x τ hτ upar ℓ a).Wi i q s ≠ 0) :
    upar ((lineUnpassImplF pd R Mv x τ hτ upar ℓ a).blk i) r + upar i p =
      upar ((lineUnpassImplF pd R Mv x τ hτ upar ℓ a).blk i) s + upar i q := by
  classical
  unfold lineUnpassImplF at h ⊢
  split_ifs at h ⊢ with hex
  · exact hex.choose_spec.2 i r p q s h
  · exact UnitImpl.refl_homog' Blk B upar i r p q s h

/-- The implementer of the odd leaf of the line `ℓ` at `(a, c)`: the inverse line implementer at `a`, twisted by the
sign of the line coordinate at `(a, τ a)`. -/
abbrev lineImplLeaf (ℓ : LineLetter Lf.period) (a : J₀) : UnitImpl Blk B :=
  (lineUnpassImplF pd R Mv x τ hτ upar ℓ a).twist upar (lineParF pd R Mv τ hτ ℓ a)

/-- The inverse of the neutral isomorphism of a line at the cut as a linear map. -/
def lineUnpassF (ℓ : LineLetter Lf.period) (a : J₀) :
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) →ₗ[ℂ]
      ((cutFibreF pd R Mv).Idx (.letter qStrandL) (τ ℓ a) (τ ℓ a) → ℂ) where
  toFun := (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a
  map_add' y y' := by
    funext j
    simp only [RegularFibre.fibreLineUnpass, RegularFibre.relTensorVec_add_left', mulVec_add, Pi.add_apply]
  map_smul' c y := by
    funext j
    simp only [RegularFibre.fibreLineUnpass, RegularFermionFibre.relTensorVec_smul_left, mulVec_smul, Pi.smul_apply,
      RingHom.id_apply]

/-- The units conjugated at every label by the inverse line implementer at `a`. -/
abbrev unitUnpass (ℓ : LineLetter Lf.period) (a : J₀) :
    Blk → Fin B → Fin B → ∀ b : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) b b → ℂ :=
  fun i p q b => (lineUnpassImplF pd R Mv x τ hτ upar ℓ a).conj (fun j r s => x j r s b) i p q

/-- Conjugating the unit of the leaf by the line implementer. -/
theorem conj_unitLeaf (ℓ : LineLetter Lf.period) (a : J₀) (y : PLetter Lf.period) (i : Blk) (p q : Fin B)
    (a' b' : J₀) :
    unitConjF (lineImplLeaf pd R Mv x τ hτ upar ℓ a) (cutUnitLF pd R Mv x) y i p q a' b' =
      sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ ℓ a) •
        cutUnitLF pd R Mv (unitUnpass pd R Mv x τ hτ upar ℓ a) y i p q a' b' := by
  simp only [unitConjF, UnitImpl.twist_conj]
  by_cases hc : CutCarrier y
  · have e : (fun (j : Blk) (r s : Fin B) => cutUnitLF pd R Mv x y j r s a' b') =
        fun j r s => (cutFibreF pd R Mv).leftMulMat (qActL pd y) (x j r s a') b' :=
      funext fun j => funext fun r => funext fun s => vecUnitL_carrier hc j r s a' b'
    rw [e, leftMulMat_conj]
    simp only [cutUnitLF, vecUnitL, hc, ↓reduceIte]
  · simp only [cutUnitLF, vecUnitL, hc, ↓reduceIte, UnitImpl.conj, smul_zero, Finset.sum_const_zero]

variable {x}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
  {Q : ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ}
  (hC : NeutralChart pd R Mv x Q) (hL : LinePassesNeutral pd R Mv τ hτ Q)
  (hxpar : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a =
    sgn (upar i p + upar i q) • x i p q a)
  (hB : 0 < B)

include hx hC hL hxpar hB in
/-- **The inverse line implementer carries the units through the inverse of the neutral isomorphism.** -/
theorem lineUnpassImplF_spec (ℓ : LineLetter Lf.period) (hS : SwapLaws (strandSwap pd ℓ) (mulF pd) (unitF pd))
    (a : J₀) (i : Blk) (p q : Fin B) :
    (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a (x i p q a) =
      (lineUnpassImplF pd R Mv x τ hτ upar ℓ a).conj (fun j r s => x j r s (τ ℓ a)) i p q := by
  classical
  have hst := cut_strandLawsF pd R
  have hex : ∃ I, LineUnpassSpec pd R Mv x τ hτ upar ℓ a I := by
    refine (cutFibreF pd R Mv).exists_unitImpl_of_injective hx (cutFermionFibre pd R Mv).pairPar upar hB a (τ ℓ a)
      (hC.inj _) (hC.inj _) (lineUnpassF pd R Mv τ hτ ℓ a) (fun y y' h => ?_)
      (fun X => ((hC.range _ _).mp (hL.unpass ℓ a _ ((hC.range _ _).mpr ⟨X, rfl⟩))).imp fun _ h => h.symm)
      (fun y y' => ?_) ?_
      (fun y => ?_) (fun b i p q => hxpar i p q b) (fun y => ?_)
    · have h2 := congrArg ((cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a) h
      simpa only [lineUnpassF, LinearMap.coe_mk, AddHom.coe_mk, RegularFibre.fibreLinePass_inv _ _ _ hS] using h2
    · exact (cutFibreF pd R Mv).fibreLineUnpass_mul (τ ℓ) (hτ ℓ) hS a y y'
    · exact (cutFibreF pd R Mv).fibreLineUnpass_unit (τ ℓ) (hτ ℓ) hS a
    · exact (cutFibreF pd R Mv).fibreLineUnpass_starL (τ ℓ) (hτ ℓ) hS hst.2.1 hst.2.2.1 hst.2.2.2 a y
    · exact ((cutFibreF pd R Mv).fibreLineUnpass_grading (τ ℓ) (hτ ℓ) hS (cutFermionFibre pd R Mv).pairPar
        (fun f a b => (cutFermionFibre pd R Mv).pair_hparMap f a b) (cutFermionFibre pd R Mv).pair_hparJ a y)
  unfold lineUnpassImplF
  split_ifs
  exact hex.choose_spec.1 i p q

include hx hC hL hxpar hB in
/-- **The odd leaf sees the left unit conjugated by the inverse line implementer as the right unit** (the field
`hmOddLeaf`; Lemmas 17.19 and 17.27). -/
theorem cutF_unitOddLeaf (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o' : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.oddLeaf r o')))) (i : Blk) (p q : Fin B)
    (a c : J₀) :
    cutRoleF T Rf (cutPlainF pd R Mv) (.oddLeaf r o') h a c *
        (cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
            (cutSigIn T Rf (.oddLeaf r o')) a c *
          cutShape T Rf (cutPlainF pd R Mv) (unitConjF (lineImplLeaf pd R Mv x τ hτ upar (r, o') a)
            (cutUnitLF pd R Mv x)) (cutSigIn T Rf (.oddLeaf r o')) 1 i p q a c) =
      cutRoleF T Rf (cutPlainF pd R Mv) (.oddLeaf r o') h a c *
        cutShape T Rf (cutPlainF pd R Mv) (cutUnitRF pd R Mv x) (cutSigIn T Rf (.oddLeaf r o')) 1 i p q a c := by
  obtain ⟨o, rfl⟩ : ∃ o, o' = !o := ⟨!o', (Bool.not_not o').symm⟩
  set ℓ : LineLetter Lf.period := (r, !o)
  set sg := sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ ℓ a)
  have hS := strandSwap_swapLaws pd R T Rf ℓ
  have hst := cut_strandLawsF pd R
  set x' := unitUnpass pd R Mv x τ hτ upar ℓ a
  have hP : cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
      (cutSigIn T Rf (.oddLeaf r (!o))) a c = sg • 1 :=
    shapeAt_zero_scalar _ _ _ _ _ _ (lineSigIn_oddLeaf T Rf r (!o)) _ a c fun b =>
      line_grading pd R Mv τ hτ ℓ (upar i p + upar i q) a b
  have hlen : (1 : ℕ) < (cutSigIn T Rf (.oddLeaf r (!o))).length := by
    rw [lineSigIn_oddLeaf T Rf r (!o)]; simp
  have hsc : cutShape T Rf (cutPlainF pd R Mv) (unitConjF (lineImplLeaf pd R Mv x τ hτ upar ℓ a)
      (cutUnitLF pd R Mv x)) (cutSigIn T Rf (.oddLeaf r (!o))) 1 i p q a c =
      sg • cutShape T Rf (cutPlainF pd R Mv) (cutUnitLF pd R Mv x') (cutSigIn T Rf (.oddLeaf r (!o))) 1 i p q a c := by
    simp only [cutShape]
    rw [show (fun z a' b' => unitConjF (lineImplLeaf pd R Mv x τ hτ upar ℓ a) (cutUnitLF pd R Mv x)
        (someL (physLetterT T Rf) z) i p q a' b') = fun z a' b' => sg •
          cutUnitLF pd R Mv x' (someL (physLetterT T Rf) z) i p q a' b' from
        funext fun z => funext fun a' => funext fun b' => conj_unitLeaf pd R Mv x τ hτ upar ℓ a _ i p q a' b']
    exact (cutFibreF pd R Mv).shapeAt_smul_lt _ (cutPlainF pd R Mv) _ sg _ 1 hlen a c
  have hsg : sg * sg = 1 := SymPlGH.Algebra.Super.sgn_mul_self _
  rw [hP, hsc]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, hsg, one_smul]
  -- the parities of the coupons around the leaf
  have hF : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.oddField r o))) := by
    rw [physRoles_roleOf_coupon] at h ⊢
    exact Palette.oddLeaf_parity_field r (!o) h o
  have hκ : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.cap o))) := by
    rw [physRoles_roleOf_coupon]; trivial
  have hη : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; trivial
  obtain ⟨hk1, hg⟩ := cutReadingB_G_oddLeaf_one pd R T Rf r (!o) h
  obtain ⟨hk2, hFd⟩ := cutReadingB_G_oddField_one pd R T Rf r o hF
  -- the image of the conjugated units under the neutral isomorphism at `a` is the units at `a`
  have huv : (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a (x' i p q (τ ℓ a)) = x i p q a := by
    show (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a
      ((lineUnpassImplF pd R Mv x τ hτ upar ℓ a).conj (fun j r s => x j r s (τ ℓ a)) i p q) = _
    rw [← lineUnpassImplF_spec pd R Mv τ hτ upar hx hC hL hxpar hB ℓ hS, RegularFibre.fibreLinePass_inv _ _ _ hS]
  have hM := (cut_cap_laws (pd := pd) (Rd := R) (T := T) (R := Rf) (actL := qActL pd) (actR := qActR pd)
    (qActL_even pd) (qActR_even pd) (qActL_odd pd) (qActR_odd pd) o hκ).1
  refine leaf_cap_of_read_at (cutReadingB pd R) (someL (physLetterT T Rf)) (cutFibreF pd R Mv) (cutPlainF pd R Mv)
    _ _ _ _ _ _ _ _ (lineSigIn_oddLeaf T Rf r (!o)) (lineSigOut_oddLeaf T Rf r (!o)) (cutSigIn_cap T Rf o)
    (cutSigOut_cap T Rf o) (lineSigIn_oddField T Rf r o) (lineSigOut_oddField T Rf r o) (cutSigIn_root T Rf)
    (cutSigOut_root T Rf) (cutCoupon (pd := pd) T Rf (.oddLeaf r (!o)) h) (cutCoupon (pd := pd) T Rf (.cap o) hκ)
    (cutCoupon (pd := pd) T Rf (.oddField r o) hF) (cutCoupon (pd := pd) T Rf .root hη) _ _ _ _ hg
    (cutReadingB_G_cap_one pd R T Rf o hκ) hFd (cutReadingB_G_root_one pd R T Rf hη)
    (cut_leaf_cap_at pd R r o hk1 hk2 _ (cutL_eq _) _ (cutL_eq _) _ (cutL_eq _) _ (cutL_eq _))
    (fun z a' b' => cutUnitLF pd R Mv x' (someL (physLetterT T Rf) z) i p q a' b')
    (fun z a' b' => cutUnitRF pd R Mv x' (someL (physLetterT T Rf) z) i p q a' b')
    (fun z a' b' => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a' b')
    (fun z a' b' => cutUnitRF pd R Mv x (someL (physLetterT T Rf) z) i p q a' b') a c ?_ ?_ ?_ ?_ ?_
  · -- the cap balances the right unit of its first letter against the left unit of its second
    exact RegularFibre.balance_in (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv) _
      (fun z => qActR pd (someL (physLetterT T Rf) z)) (fun z => qActL pd (someL (physLetterT T Rf) z)) (x' i p q)
      (cutCoupon T Rf (.cap o) hκ) hM _ _ _ [] (cutSigIn_cap T Rf o)
      (vecUnitR_carrier (cutCarrier_odd o) i p q) (vecUnitL_carrier (cutCarrier_odd (!o)) i p q) a c
  · exact (cutF_unitCap T hx Rf o hκ i p q a c).2
  · intro b
    have key := RegularFibre.pass_head_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv)
      (fun z a b => cutUnitLF pd R Mv x' (someL (physLetterT T Rf) z) i p q a b)
      (fun z => qActL pd (someL (physLetterT T Rf) z)) (fun z => qPass pd (someL (physLetterT T Rf) z))
      (x' i p q) (fun b' => (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) b' (x' i p q (τ ℓ b')))
      (fun z a b => (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        ((cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a (x' i p q (τ ℓ a))) b)
      (cutCoupon T Rf (.oddField r o) hF)
      (cut_oddField_passHead pd R T Rf (qActL pd) (qActL_even pd) (qActL_odd pd) r o hF)
      _ _ _ _ [] (cutSigIn_oddField T Rf r o) (cutSigOut_oddField T Rf r o)
      (qPass_unit (x := x') pd R Mv τ hτ ℓ i p q)
      (fun a b => vecUnitL_carrier cutCarrier_even i p q a b) (fun _ _ => rfl) a b
    have hc := shapeAt_zero_congr (cutPlainF pd R Mv).fibre (someL (physLetterT T Rf))
      (fun z a' b' => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a' b')
      (fun z a' b' => (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        ((cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a' (x' i p q (τ ℓ a'))) b')
      _ _ _ (lineSigOut_oddField T Rf r o) a b fun b' => Or.inr (by
        rw [huv]; exact vecUnitL_carrier (cutCarrier_odd o) i p q a b')
    rw [hc]
    exact key
  · intro b
    exact RegularFibre.tail_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv) _
      (fun z => qActR pd (someL (physLetterT T Rf) z)) (x' i p q) (cutCoupon T Rf (.oddField r o) hF)
      (cut_oddField_tail pd R T Rf (qActR pd) (qActR_even pd) (qActR_odd pd) r o hF) _ _
      [(physRoles T Rf).letter (.line r (!o))] [] (cutSigIn_oddField T Rf r o) (cutSigOut_oddField T Rf r o)
      (fun a b => vecUnitR_carrier cutCarrier_even i p q a b)
      (fun a b => vecUnitR_carrier (cutCarrier_odd o) i p q a b) a b
  · intro b
    exact (shapeAt_point_of_read (cutReadingB pd R) (cutFibreF pd R Mv) (cutPlainF pd R Mv) (someL (physLetterT T Rf))
      (fun z a b => cutUnitLF pd R Mv x' (someL (physLetterT T Rf) z) i p q a b)
      (fun z a b => cutUnitRF pd R Mv x' (someL (physLetterT T Rf) z) i p q a b) _ _ ((physRoles T Rf).letter .even)
      (cutSigIn_root T Rf) (cutSigOut_root T Rf) _ (unitF pd) (unitCut pd R)
      (cutReadingB_G_root_one pd R T Rf hη) (G_unitF pd R T Rf) (fun a b => cutUnitF_unit pd R Mv i p q a b) b b).symm

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
