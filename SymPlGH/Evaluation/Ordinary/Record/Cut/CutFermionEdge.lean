module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsBalanced
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeSourceUnits
public import SymPlGH.Evaluation.Ordinary.Record.EdgeLetterField
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The edge at the cut on the fibre over the pairs

Lemma 17.20 (Lemma 17.20 and the), Lemma 17.27;
Lemma 17.16.

The edge `E` of an odd letter at the cut is a map of the letter (`edgeLetter`), the same at every record field
(`edgeLetter_val_eq`). On the fibre over the pairs `X(a, c)` it carries the right units of its input into the span of
the left units after the parity of the input to the power of the degree, and the left units into the span of the
right units (the edge identities, the passage of the neutral coefficient with its sign, Lemma 17.16); and
`E* E = E E*` is a nonzero real multiple of the read projection, or `E = 0` (`CutEdgeSourceF`). From
these facts the units of the two
sides correspond blockwise through homogeneous implementers (`exists_edgeImpl`): the right unit `(i, q, p)` goes to the
conjugated left unit `(i, p, q)` with the sign `(-1)^(π_p (π_p + π_q))` of the supertranspose and the parity to the
power `π_p + π_q` (`cutEdgeImplR_spec`), and the left unit `(i, q, p)` to the conjugated right unit
(`cutEdgeImplL_spec`). These are the implementers and the unit law of the edge (`cutUnitEdgeF`, a `UnitEdgeF`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Algebra.Super (gradingOp sgn sgn_mul_self zmod2_cases)
open scoped Matrix

/-! ## Operators at the head of a word -/

section Head

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Operators at the head of a word compose as the operators of the letter.** -/
theorem shapeAt_zero_mul (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b)
      (Φ.Idx (.letter (σ x)) a b) ℂ) (w : List (Fin n)) (x : Fin n) (u : List (Fin n)) (hw : w = x :: u)
    (a c : J₀) :
    shapeAt Φ σ (fun z a' b' => H z a' b' * H' z a' b') w 0 a c = shapeAt Φ σ H w 0 a c * shapeAt Φ σ H' w 0 a c := by
  subst hw
  simp only [shapeAt, relKron]
  have hJ := (Φ.j_unitary (.letter (σ x)) (ofList σ u) a c).1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Φ.J (.letter (σ x)) (ofList σ u) a c)ᴴ (Φ.J (.letter (σ x)) (ofList σ u) a c), hJ,
    Matrix.one_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← blockDiagonal'_mul]
  congr 2
  funext b
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Head

/-- The power of a grading by a family of degrees is the grading by the multiplied degrees. -/
theorem gradingOp_pow {ι : Type} [Fintype ι] [DecidableEq ι] (par : ι → ZMod 2) (e : ZMod 2) :
    gradingOp (fun s => e * par s) = gpow (gradingOp par) e := by
  rcases zmod2_cases e with rfl | rfl
  · rw [gpow_zero]
    simp only [zero_mul]
    unfold gradingOp
    simp [SymPlGH.Algebra.Super.sgn_zero]
  · rw [gpow_one]
    simp only [one_mul]

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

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
  (Mv : FermionMove Pl fo ε)

open scoped Notation.Tu Notation.RgF Notation.PpF_parF

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ) (upar : Blk → Fin B → ZMod 2)

/-! ## The edge on the fibre of its letter -/

/-- **The edge on the fibre of its letter** at a pair of labels. -/
abbrev cutEdgeF {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a c : J₀) :
    Matrix ((RgF).Idx (.letter (cutL (.odd o))) a c) ((RgF).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  (RgF).map (edgeLetter Tu Rf o h) a c

/-- The grading of the fibre of an odd letter. -/
abbrev cutGrX (o : Bool) (a c : J₀) :
    Matrix ((RgF).Idx (.letter (cutL (.odd o))) a c) ((RgF).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  gradingOp (parF (.letter (cutL (.odd o))) a c)

/-- The read projection of an odd letter on its fibre. -/
abbrev cutPX (o : Bool) (a c : J₀) :
    Matrix ((RgF).Idx (.letter (cutL (.odd o))) a c) ((RgF).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  (RgF).map (cutRPX pd o) a c

/-- The left units on the fibre of an odd letter. -/
abbrev cutLuX (o : Bool) (a c : J₀) (i : Blk) (p q : Fin B) :
    Matrix ((RgF).Idx (.letter (cutL (.odd o))) a c) ((RgF).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  cutUnitLF pd R Mv x (cutL (.odd o)) i p q a c

/-- The right units on the fibre of an odd letter, their matrix indices exchanged. -/
abbrev cutRuX (o : Bool) (a c : J₀) (i : Blk) (p q : Fin B) :
    Matrix ((RgF).Idx (.letter (cutL (.odd o))) a c) ((RgF).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  cutUnitRF pd R Mv x (cutL (.odd o)) i q p a c

/-- **The source facts of the edge at the cut** (Section 17): on the fibre
of its letter at every pair of labels the edge is zero or `E* E = E E* = κ P` for a real `κ ≠ 0`, and it carries the
right units into the span of the left units and the left units into the span of the right units, after the parity
to the power of the degree of the unit. -/
structure CutEdgeSourceF : Prop where
  unitary : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a c : J₀),
    cutEdgeF pd R Mv Rf o h a c = 0 ∨ ∃ κ : ℂ,
      (cutEdgeF pd R Mv Rf o h a c)ᴴ * cutEdgeF pd R Mv Rf o h a c = κ • cutPX pd R Mv o a c ∧
      cutEdgeF pd R Mv Rf o h a c * (cutEdgeF pd R Mv Rf o h a c)ᴴ = κ • cutPX pd R Mv o a c ∧
      κ ≠ 0 ∧ star κ = κ
  right : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a c : J₀) (i : Blk) (p q : Fin B),
    ∃ K : BlockAlg Blk B, cutEdgeF pd R Mv Rf o h a c * cutRuX pd R Mv x o a c i p q =
      repU (cutLuX pd R Mv x o a c) K * gpow (cutGrX pd R Mv o a c) (upar i p + upar i q) * cutEdgeF pd R Mv Rf o h a c
  left : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a c : J₀) (i : Blk) (p q : Fin B),
    ∃ K : BlockAlg Blk B, cutEdgeF pd R Mv Rf o h a c * cutLuX pd R Mv x o a c i p q =
      repU (cutRuX pd R Mv x o a c) K * gpow (cutGrX pd R Mv o a c) (upar i p + upar i q) * cutEdgeF pd R Mv Rf o h a c

variable {pd R Mv x upar}

/-! ## The units on the fibre of an odd letter -/

section Units

variable (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
  (hx : RegularFibre.VecUnits ((RgF).mulFam (mulF pd)) ((RgF).cupVec (mulF pd) (unitF pd))
    ((RgF).unitVec (unitF pd)) x)
  (hxpar : ∀ i p q a, gradingOp (parF (.letter qStrandL) a a) *ᵥ x i p q a = sgn (upar i p + upar i q) • x i p q a)

include hRP hx in
/-- The left units of an odd letter at the fermionic cut form a unit system for its projection. -/
theorem cutLuX_unitSys (o : Bool) (a c : J₀) : UnitSys (cutPX pd R Mv o a c) (cutLuX pd R Mv x o a c) :=
  have h := cutF_matrixUnitActsX (pd := pd) (R := R) (Mv := Mv) (x := x) hx hRP o
  ⟨fun i p q i' p' q' => h.mulL a c i p q i' p' q', h.sumL a c, fun i p q => h.adjL a c i p q⟩

include hRP hx in
/-- The right units of an odd letter at the fermionic cut form a unit system for its projection. -/
theorem cutRuX_unitSys (o : Bool) (a c : J₀) : UnitSys (cutPX pd R Mv o a c) (cutRuX pd R Mv x o a c) := by
  have h := cutF_matrixUnitActsX (pd := pd) (R := R) (Mv := Mv) (x := x) hx hRP o
  refine ⟨fun i p q i' p' q' => ?_, h.sumR a c, fun i p q => h.adjR a c i q p⟩
  rw [h.mulR]
  by_cases hc : i = i' ∧ q = p'
  · rw [ite_eq_left ⟨hc.1, hc.2.symm⟩, ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.symm⟩), ite_eq_right hc]

include hxpar in
/-- The left units of an odd letter at the fermionic cut are graded. -/
theorem cutLuX_graded (o : Bool) (a c : J₀) : GradedFam (cutGrX pd R Mv o a c) upar (cutLuX pd R Mv x o a c) :=
  fun i p q => (cutF_unitPar (pd := pd) (R := R) (Mv := Mv) (x := x) upar hxpar (.odd o) (Or.inr ⟨o, rfl⟩) i p q a c).1

include hxpar in
/-- The right units of an odd letter at the fermionic cut are graded. -/
theorem cutRuX_graded (o : Bool) (a c : J₀) : GradedFam (cutGrX pd R Mv o a c) upar (cutRuX pd R Mv x o a c) :=
  fun i p q => by
    rw [add_comm (upar i p)]
    exact (cutF_unitPar (pd := pd) (R := R) (Mv := Mv) (x := x) upar hxpar (.odd o) (Or.inr ⟨o, rfl⟩) i q p a c).2

/-- The source data of the edge at the fermionic cut. -/
theorem cut_source_data {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a c : J₀) {κ : ℂ}
    (h₁ : (cutEdgeF pd R Mv Rf o h a c)ᴴ * cutEdgeF pd R Mv Rf o h a c = κ • cutPX pd R Mv o a c)
    (h₂ : cutEdgeF pd R Mv Rf o h a c * (cutEdgeF pd R Mv Rf o h a c)ᴴ = κ • cutPX pd R Mv o a c)
    (hκ : κ ≠ 0) (hκr : star κ = κ) :
    SourceData (cutPX pd R Mv o a c) (cutGrX pd R Mv o a c) (cutEdgeF pd R Mv Rf o h a c) κ where
  sq := SymPlGH.Algebra.Super.gradingOp_mul_self
  adj := by
    simp only [cutGrX, gradingOp, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    exact SymPlGH.Algebra.Super.star_sgn _
  comm_P := ((cutFermionFibre pd R Mv).pair_hparMap (cutRPX pd o) a c).symm
  comm_E := ((cutFermionFibre pd R Mv).pair_hparMap (edgeLetter Tu Rf o h) a c).symm
  left := h₁
  right := h₂
  ne := hκ
  real := hκr

end Units

/-! ## The implementers of the edge -/

section Impl

variable (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
  (hx : RegularFibre.VecUnits ((RgF).mulFam (mulF pd)) ((RgF).cupVec (mulF pd) (unitF pd))
    ((RgF).unitVec (unitF pd)) x)
  (hxpar : ∀ i p q a, gradingOp (parF (.letter qStrandL) a a) *ᵥ x i p q a = sgn (upar i p + upar i q) • x i p q a)
  (hB : 0 < B) (S : CutEdgeSourceF pd R Mv x upar)

/-- The unit law of the edge from the right units to the left units, for an implementer. -/
def EdgeLawR (o : Bool) (a c : J₀) (I : UnitImpl Blk B) : Prop :=
  (∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 →
    upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q) ∧
  ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B),
    cutEdgeF pd R Mv Rf o h a c * cutRuX pd R Mv x o a c i p q =
      sgn (upar i p * (upar i p + upar i q)) •
        (I.conj (cutLuX pd R Mv x o a c) i p q * gpow (cutGrX pd R Mv o a c) (upar i p + upar i q) *
          cutEdgeF pd R Mv Rf o h a c)

/-- The unit law of the edge from the left units to the right units, for an implementer. -/
def EdgeLawL (o : Bool) (a c : J₀) (I : UnitImpl Blk B) : Prop :=
  (∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 →
    upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q) ∧
  ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B),
    cutEdgeF pd R Mv Rf o h a c * cutLuX pd R Mv x o a c i q p =
      sgn (upar i p * (upar i p + upar i q)) •
        (I.conj (fun j r s => cutRuX pd R Mv x o a c j s r) i p q * gpow (cutGrX pd R Mv o a c) (upar i p + upar i q) *
          cutEdgeF pd R Mv Rf o h a c)

/-- The edge at any record field is the edge at a given one. -/
theorem cutEdgeF_eq {extra extra' : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (Rf' : PhysRecordField P (physCover Tu extra')) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (h' : RoleParity (physRoleOf Tu Rf' ((physRoles Tu Rf').coupon (.edge o)))) (a c : J₀) :
    cutEdgeF pd R Mv Rf o h a c = cutEdgeF pd R Mv Rf' o h' a c := by
  unfold cutEdgeF
  rw [edgeLetter_val_eq Tu Rf Rf' o h h']

include hRP hx hxpar hB S in
/-- **The edge has homogeneous implementers from the right units to the left units** (Section 17). -/
theorem exists_cutEdgeImplR (o : Bool) (a c : J₀) : ∃ I : UnitImpl Blk B, EdgeLawR (pd := pd) (R := R) (Mv := Mv)
    (x := x) (upar := upar) o a c I := by
  by_cases hex : ∃ (extra : Finset ℂ) (Rf : PhysRecordField P (physCover Tu extra)),
      RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))
  · obtain ⟨extra₀, Rf₀, h₀⟩ := hex
    rcases S.unitary Rf₀ o h₀ a c with hz | ⟨κ, h₁, h₂, hκ, hκr⟩
    · refine ⟨UnitImpl.refl Blk B, UnitImpl.refl_homog' Blk B upar, fun Rf h i p q => ?_⟩
      rw [cutEdgeF_eq Rf Rf₀ o h h₀, hz, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
    · obtain ⟨I, hI, hlaw⟩ := exists_edgeImpl (cut_source_data Rf₀ o h₀ a c h₁ h₂ hκ hκr) hB
        (cutRuX_unitSys hRP hx o a c) (cutRuX_graded hxpar o a c) (cutLuX_unitSys hRP hx o a c)
        (cutLuX_graded hxpar o a c) (S.right Rf₀ o h₀ a c) (S.left Rf₀ o h₀ a c)
      refine ⟨I, hI, fun Rf h i p q => ?_⟩
      rw [cutEdgeF_eq Rf Rf₀ o h h₀]
      exact hlaw i p q
  · exact ⟨UnitImpl.refl Blk B, UnitImpl.refl_homog' Blk B upar, fun Rf h => absurd ⟨_, Rf, h⟩ hex⟩

include hRP hx hxpar hB S in
/-- **The edge has homogeneous implementers from the left units to the right units** (Section 17). -/
theorem exists_cutEdgeImplL (o : Bool) (a c : J₀) : ∃ I : UnitImpl Blk B, EdgeLawL (pd := pd) (R := R) (Mv := Mv)
    (x := x) (upar := upar) o a c I := by
  by_cases hex : ∃ (extra : Finset ℂ) (Rf : PhysRecordField P (physCover Tu extra)),
      RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))
  · obtain ⟨extra₀, Rf₀, h₀⟩ := hex
    rcases S.unitary Rf₀ o h₀ a c with hz | ⟨κ, h₁, h₂, hκ, hκr⟩
    · refine ⟨UnitImpl.refl Blk B, UnitImpl.refl_homog' Blk B upar, fun Rf h i p q => ?_⟩
      rw [cutEdgeF_eq Rf Rf₀ o h h₀, hz, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
    · obtain ⟨I, hI, hlaw⟩ := exists_edgeImpl (cut_source_data Rf₀ o h₀ a c h₁ h₂ hκ hκr) hB
        (cutLuX_unitSys hRP hx o a c) (cutLuX_graded hxpar o a c) (cutRuX_unitSys hRP hx o a c)
        (cutRuX_graded hxpar o a c) (S.left Rf₀ o h₀ a c) (S.right Rf₀ o h₀ a c)
      refine ⟨(I.swapT).twist upar 1, UnitImpl.twist_homog _ upar 1 (UnitImpl.swapT_homog I upar hI),
        fun Rf h i p q => ?_⟩
      rw [cutEdgeF_eq Rf Rf₀ o h h₀, UnitImpl.twist_conj, UnitImpl.swapT_conj, hlaw i q p,
        add_comm (upar i q) (upar i p), Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [mul_one, ← SymPlGH.Algebra.Super.sgn_add]
      congr 1
      generalize upar i p = s; generalize upar i q = t; revert s t; decide
  · exact ⟨UnitImpl.refl Blk B, UnitImpl.refl_homog' Blk B upar, fun Rf h => absurd ⟨_, Rf, h⟩ hex⟩

/-- **The implementer of the edge from the right units to the left units** at a pair of labels. -/
def cutEdgeImplR (o : Bool) (a c : J₀) : UnitImpl Blk B :=
  Classical.choose (exists_cutEdgeImplR hRP hx hxpar hB S o a c)

/-- **The implementer of the edge from the left units to the right units** at a pair of labels. -/
def cutEdgeImplL (o : Bool) (a c : J₀) : UnitImpl Blk B :=
  Classical.choose (exists_cutEdgeImplL hRP hx hxpar hB S o a c)

/-- The right implementer of the edge at the fermionic cut satisfies the right edge law. -/
theorem cutEdgeImplR_spec (o : Bool) (a c : J₀) :
    EdgeLawR (pd := pd) (R := R) (Mv := Mv) (x := x) (upar := upar) o a c (cutEdgeImplR hRP hx hxpar hB S o a c) :=
  Classical.choose_spec (exists_cutEdgeImplR hRP hx hxpar hB S o a c)

/-- The left implementer of the edge at the fermionic cut satisfies the left edge law. -/
theorem cutEdgeImplL_spec (o : Bool) (a c : J₀) :
    EdgeLawL (pd := pd) (R := R) (Mv := Mv) (x := x) (upar := upar) o a c (cutEdgeImplL hRP hx hxpar hB S o a c) :=
  Classical.choose_spec (exists_cutEdgeImplL hRP hx hxpar hB S o a c)


include hRP hx hxpar hB S in
/-- **The unit law of the edge on the words of its coupon** (the field `hmEdge`; Lemmas 17.20 and 17.27).
-/
theorem cutF_unitEdge {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutRoleF Tu Rf (PpF) (.edge o) h a c * cutShape Tu Rf (PpF) (cutUnitRF pd R Mv x) (cutSigIn Tu Rf (.edge o)) 0
        i q p a c =
      sgn (upar i p * (upar i p + upar i q)) •
        (cutShape Tu Rf (PpF) (unitConjF (cutEdgeImplR hRP hx hxpar hB S o a c) (cutUnitLF pd R Mv x))
            (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
          cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
            cutRoleF Tu Rf (PpF) (.edge o) h a c) ∧
    cutRoleF Tu Rf (PpF) (.edge o) h a c * cutShape Tu Rf (PpF) (cutUnitLF pd R Mv x) (cutSigIn Tu Rf (.edge o)) 0
        i q p a c =
      sgn (upar i p * (upar i p + upar i q)) •
        (cutShape Tu Rf (PpF) (unitConjF (cutEdgeImplL hRP hx hxpar hB S o a c) (cutUnitRF pd R Mv x))
            (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
          cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
            cutRoleF Tu Rf (PpF) (.edge o) h a c) := by
  set σ := someL (physLetterT Tu Rf)
  set xl := (physRoles Tu Rf).letter (.odd o)
  have hout := cutSigOut_edge Tu Rf o
  constructor
  · have key := RegularFibre.shapeAt_letterMap (RgF) σ (PpF) _ _ xl (cutSigIn_edge Tu Rf o) hout
      (cutCoupon Tu Rf (.edge o) h)
      (fun z a' b => sgn (upar i p * (upar i p + upar i q)) •
        (unitConjF (cutEdgeImplR hRP hx hxpar hB S o a c) (cutUnitLF pd R Mv x) (σ z) i p q a' b *
          gradingOp fun s : (RgF).Idx (.letter (σ z)) a' b => (upar i p + upar i q) * parF _ a' b s))
      (fun z a' b => cutUnitRF pd R Mv x (σ z) i q p a' b) a c (by
        have hl := (cutEdgeImplR_spec hRP hx hxpar hB S o a c).2 Rf h i p q
        rw [gradingOp_pow, Matrix.smul_mul, Matrix.mul_assoc]
        exact (hl.trans (by rw [Matrix.mul_assoc]; rfl)).symm)
    have hS := shapeAt_zero_smul (PpF).fibre σ (fun z a' b =>
        unitConjF (cutEdgeImplR hRP hx hxpar hB S o a c) (cutUnitLF pd R Mv x) (σ z) i p q a' b *
          gradingOp fun s : (RgF).Idx (.letter (σ z)) a' b => (upar i p + upar i q) * parF _ a' b s)
      _ xl [] hout (sgn (upar i p * (upar i p + upar i q))) a c
    rw [shapeAt_zero_mul (PpF).fibre σ _ _ _ xl [] hout a c] at hS
    rw [hS, Matrix.smul_mul] at key
    exact key.symm
  · have key := RegularFibre.shapeAt_letterMap (RgF) σ (PpF) _ _ xl (cutSigIn_edge Tu Rf o) hout
      (cutCoupon Tu Rf (.edge o) h)
      (fun z a' b => sgn (upar i p * (upar i p + upar i q)) •
        (unitConjF (cutEdgeImplL hRP hx hxpar hB S o a c) (cutUnitRF pd R Mv x) (σ z) i p q a' b *
          gradingOp fun s : (RgF).Idx (.letter (σ z)) a' b => (upar i p + upar i q) * parF _ a' b s))
      (fun z a' b => cutUnitLF pd R Mv x (σ z) i q p a' b) a c (by
        have hl := (cutEdgeImplL_spec hRP hx hxpar hB S o a c).2 Rf h i p q
        rw [gradingOp_pow, Matrix.smul_mul, Matrix.mul_assoc]
        exact (hl.trans (by rw [Matrix.mul_assoc]; rfl)).symm)
    have hS := shapeAt_zero_smul (PpF).fibre σ (fun z a' b =>
        unitConjF (cutEdgeImplL hRP hx hxpar hB S o a c) (cutUnitRF pd R Mv x) (σ z) i p q a' b *
          gradingOp fun s : (RgF).Idx (.letter (σ z)) a' b => (upar i p + upar i q) * parF _ a' b s)
      _ xl [] hout (sgn (upar i p * (upar i p + upar i q))) a c
    rw [shapeAt_zero_mul (PpF).fibre σ _ _ _ xl [] hout a c] at hS
    rw [hS, Matrix.smul_mul] at key
    exact key.symm

/-- **The edge with its implementers at the cut** (Lemmas 17.20 and 17.27): the input `UnitEdgeF` of the
balanced constructor, from the source facts of the edge. -/
def cutUnitEdgeF : UnitEdgeF pd R Mv upar (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) where
  edgeΨ := cutEdgeImplR hRP hx hxpar hB S
  edgeΦ := cutEdgeImplL hRP hx hxpar hB S
  hΨ o a c := (cutEdgeImplR_spec hRP hx hxpar hB S o a c).1
  hΦ o a c := (cutEdgeImplL_spec hRP hx hxpar hB S o a c).1
  hmEdge Rf o h i p q a c := cutF_unitEdge hRP hx hxpar hB S Rf o h i p q a c

end Impl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
