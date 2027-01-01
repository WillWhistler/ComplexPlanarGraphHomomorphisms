module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerPass
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerFamilyCoords
public import SymPlGH.Evaluation.Ordinary.FibreActSquare
public import SymPlGH.Evaluation.Symmetric.FermionQueerFibre
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFibreFix
public import SymPlGH.Decision.Spaces.Graded.Presented
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import SymPlGH.Evaluation.Symmetric.FermionSuperCompLinear
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The homogeneous spanning family of the strand from the super points at the fermionic cut

Lemmas 17.16, 17.19, 17.20 and 17.27.

Let orthonormal even and odd points of the strand resolve the range of the vacuum, read by the coordinates of a
superalgebra whose parity is the parity of the points and whose product is the product of the points. The component
map `superComp` is linear, injective, onto the range of the vacuum and carries the product, the unit and the parity to
those of the fibre (`leftMul_superComp`, `superComp_unit`, `superComp_gradingOp`); the components of homogeneous
coordinate vectors pass the crossings with their parities (`cutPassesX_superComp_even`, `cutPassesX_superComp_odd`);
the actions of the strand on the odd letters are module actions (`CutFieldsFP.cutActLaws`) and the edges are unitary
up to their scalars on both sides (`CutFieldsFP.cutEdge_adj_unit`). When the blocks of the superalgebra have one
dimension, the images of the coordinate basis vectors with the components of the block units are then a homogeneous
spanning family of the strand (`StrandSpanFamily.ofSuperComp`, by `StrandSpanFamily.ofCoords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf RoleParity statePinA)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  {Mv : FermionMove Pl fo ε}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

open scoped Notation.Tu Notation.PD_PW Notation.wA Notation.RQX Notation.kX Notation.wX Notation.TfF

section Coords

/-- **The parity of the coordinates is the diagonal of the signs of the points.** -/
theorem coordParity_eq_diagonal {m m' : ℕ} {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar k) * x (eqv k)) :
    A.γ = Matrix.diagonal fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (fun _ => 0) (fun _ => 1) (eqv.symm k)) := by
  ext r c
  have h := hγ (Pi.single c 1) (eqv.symm r)
  rw [Equiv.apply_symm_apply, Matrix.mulVec_single_one] at h
  change A.γ r c = _ at h
  rw [h, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    simp
  · simp [hrc]

end Coords

variable (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
  (h : ∀ o, RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
  (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {m m' : ℕ}
  {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL))}
  {V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL))}
  (hu : ∀ i i', U i' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ) (hs0 : s ≠ 0)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar k) * x (eqv k))
  (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
    ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (R.G Q₀))
  (hU : ∀ i, U i ≫ strandConj pd R (R.G Q₀) = U i) (hV : ∀ j, V j ≫ strandConj pd R (R.G Q₀) = V j)
  (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)

set_option hygiene false in
local notation "scS" => fun a : J₀ => (cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) U V eqv s a

include F Rf in
/-- **The laws of the actions of the strand on an odd letter at the cut** (Lemma 17.20): the left and right actions
are module actions for the generated product and unit of the strand, unital up to the read projection. -/
theorem CutFieldsFP.cutActLaws (o : Bool) :
    LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
        (cutMulG pd Tu Rf (by rw [physRoles_roleOf_coupon]; exact trivial) (cutSigIn_copy Tu Rf)
          (cutSigOut_copy Tu Rf))
        (cutUnitG pd Tu Rf (by rw [physRoles_roleOf_coupon]; exact trivial) (cutSigIn_root Tu Rf)
          (cutSigOut_root Tu Rf)) ∧
      RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
        (cutMulG pd Tu Rf (by rw [physRoles_roleOf_coupon]; exact trivial) (cutSigIn_copy Tu Rf)
          (cutSigOut_copy Tu Rf))
        (cutUnitG pd Tu Rf (by rw [physRoles_roleOf_coupon]; exact trivial) (cutSigIn_root Tu Rf)
          (cutSigOut_root Tu Rf)) := by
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
  have hA := F.hactX Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca (cutSigIn_cup Tu Rf o)
    (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
    (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  refine ⟨?_, ?_⟩
  · rw [actLX_eq_gRZ pd R Tu Rf o hcu hca (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn
      (cutSigOut_cap Tu Rf (!o))]
    exact hA.1
  · rw [actRX_eq_gRZ pd R Tu Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o)]
    exact hA.2

include hγ in
/-- **The coordinate basis vectors are homogeneous**, odd exactly at the odd points. -/
theorem coordParity_single (k : Fin A.N) :
    A.γ *ᵥ (Pi.single k 1 : Fin A.N → ℂ) = if (eqv.symm k).isRight then -Pi.single k 1 else Pi.single k 1 := by
  rw [coordParity_eq_diagonal eqv hγ, Matrix.diagonal_mulVec_single]
  rcases hk : eqv.symm k with i | j <;> simp [SymPlGH.Algebra.Super.sgn, Pi.single_neg]

include F Rf in
/-- **The edge at the cut is unitary up to its scalar on both sides**: from `E^* E = κ P` with `κ ≠ 0`, also
`E E^* = κ P`, `P E = E` and `E P = E` (the edge is a multiple of the edge of the record palette, zero or unitary up
to a nonzero scalar). -/
theorem CutFieldsFP.cutEdge_adj_unit (o : Bool) {κ : ℂ} (hκ : κ ≠ 0)
    (hEE : ∀ a c, ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c)ᴴ *
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c =
        κ • (cutFibreF pd R Mv).map (cutRPX pd o) a c) (a c : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c *
        ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c)ᴴ =
      κ • (cutFibreF pd R Mv).map (cutRPX pd o) a c ∧
    (cutFibreF pd R Mv).map (cutRPX pd o) a c * (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c =
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c ∧
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c * (cutFibreF pd R Mv).map (cutRPX pd o) a c =
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c := by
  obtain ⟨t, htE⟩ := cutF_edge pd R Mv o Tu Rf (h o)
  by_cases ht : t = 0
  · have hE0 : (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c = 0 :=
      (htE a c).trans (by rw [ht]; exact zero_smul _ _)
    have hP0 : (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0 := by
      have h1 := hEE a c
      rw [hE0, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
      exact ((smul_eq_zero.mp h1.symm).resolve_left hκ)
    rw [hE0, hP0]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, smul_zero, and_self]
  · obtain ⟨h1, h2, h3⟩ := cutFC_edge_unit F.hRP o Rf (h o) t ht htE a c
    refine ⟨?_, h2, h3⟩
    rw [h1, ← cutFC_adj_edge pd R Mv o Tu Rf (h o) F.hRP t htE a c, hEE a c]

include F Rf hQ hu hw hs0 hγ hsum hU hV h₁f in
/-- **The homogeneous spanning family of the strand from the super points** (Lemmas 17.16, 17.19, 17.20 and 17.27):
the components of the coordinate basis vectors, with the components of the block units of
the coordinate superalgebra, when its blocks have one dimension, the even points pass the crossings literally and
the odd points with the half-braiding of `B`, the edges are unitary up to nonzero scalars and the actions of the
strand on the odd letters are faithful. -/
def StrandSpanFamily.ofSuperComp {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
    (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ mulCut pd R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ mulCut pd R = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
    (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ mulCut pd R = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
    (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ mulCut pd R = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
    (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
    (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : unitCut pd R = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k) (Z : A.EvenBlocks) (hk : ∀ l l', Z.k l = Z.k l')
    (hg : ∀ o i, (Palette.stateZReading pd.Z R).PointPasses (U i)
      ((Palette.stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ o j, (Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (V j)
      ((Palette.stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    {κ : Bool → ℂ} (hκ : ∀ o, κ o ≠ 0)
    (hEE : ∀ o a c, ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c)ᴴ *
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c =
        κ o • (cutFibreF pd R Mv).map (cutRPX pd o) a c)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    StrandSpanFamily pd R Mv Q₀ :=
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have ePM := cutPointMul_eq (pd := pd) (R := R) Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
  have hη' : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) = ∑ k, e (.inl k) • U k := by
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf), Iso.inv_hom_id_assoc]
    exact hη
  StrandSpanFamily.ofCoords pd R Mv Tu Rf h Q₀ hQ scS (fun k => (eqv.symm k).isRight) (coordParity_single eqv hγ)
    (fun a x => (cutReadingB pd R).superComp_gradingOp Mv (B.leftFermion Mv) U V eqv s hγ x a)
    (fun a v hv => superComp_onto_vacRange (B.leftFermion Mv) U V eqv s hs0 Q₀ hsum a v hv)
    (fun a x h0 => (cutReadingB pd R).superComp_eq_zero Mv (B.leftFermion Mv) eqv s hu hw hs0 x a h0)
    (fun o a v hv => cutPsiF_range pd R Mv o Q₀ hQ a v hv) (fun o a v hv => cutPhiF_range pd R Mv o Q₀ hQ a v hv)
    (fun x a => cutSuperComp_vac (B.leftFermion Mv) U V eqv s Q₀ hU hV x a)
    (fun o _ hx => cutPassesX_superComp_even pd R Mv o B (hg o) (hq o) eqv s hγ hx)
    (fun o _ hx => cutPassesX_superComp_odd pd R Mv o B (hg o) (hq o) eqv s hγ hx)
    (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf))
    (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf))
    (fun a x y => ((cutReadingB pd R).leftMul_superComp Mv (B.leftFermion Mv)
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)) U V (fun i j => by rw [ePM]; exact hee i j)
      (fun i j => by rw [ePM]; exact heo i j) (fun i j => by rw [ePM]; exact hoe i j)
      (fun i j => by rw [ePM]; exact hoo i j) hshape eqv s hmulA x y a).symm)
    (fun a => (cutReadingB pd R).superComp_unit Mv (B.leftFermion Mv) U V eqv s hs0 _ hη' he hue a)
    (fun o => (F.cutActLaws Rf o).1) (fun o => (F.cutActLaws Rf o).2) hκ
    (fun o a c => (F.cutEdge_adj_unit Rf h o (hκ o) (hEE o) a c).1)
    (fun o a c => (F.cutEdge_adj_unit Rf h o (hκ o) (hEE o) a c).2.1)
    (fun o a c => (F.cutEdge_adj_unit Rf h o (hκ o) (hEE o) a c).2.2) hfaithR hfaithL Z hk

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
