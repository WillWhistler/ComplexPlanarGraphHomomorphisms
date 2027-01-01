module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputsSuper
public import SymPlGH.Paper.Section17LoopWeightsFermionOne

/-!
# Inputs at the fermionic cut from super points, with the weights of the loop at every label

The weights of the loop at every label carried through `CutFieldsFP.inputs_superPts_weightsAll` (Lemma 17.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZReading PLetter RoleParity gradeOf statePinA)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.SuperStar
open Matrix OrderedCoordinateMatrix
open scoped Matrix Kronecker
open SymPlGH.Algebra.Super (gradingOp sgn)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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

open scoped Notation.Tu Notation.PD_PW

section Laws

end Laws

/-! ## The inputs from super points -/

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

open scoped Notation.RgF Notation.CF SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.RQX Notation.kX
  Notation.wN Notation.wX Notation.dK
set_option hygiene false in
local notation "xS" => fun (l : Fin Zb.r) (p q : Fin B) (b : J₀) =>
  (cutReadingB pd R).superComp Mv (Bf.leftFermion Mv) U V eqv s (c l p q) b

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The inputs of the records assembly at the fermionic cut from super points, with the weights of the loop at every label** (Lemma 17.27, type M; Lemmas 17.16,
17.19 and 17.20): from the regular facts at the cut without multiplicity,
orthonormal even and odd points of the strand resolving the vacuum range of the fibres over the pairs, with the
coordinates of a finite super star algebra, homogeneous star matrix units of its even blocks of dimension `B²` with a
parity pattern for each block, the passages of the points through the crossings past the odd letters, a record field
with the laws of the strand,
and the data of the tags of the units. -/
theorem CutFieldsFP.inputs_superPts_weightsAll (F : CutFieldsFP pd R Mv O) (hW : CutFieldsFP.WeightsAll F) (hμ : F.μ = 1)
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {m m' : ℕ}
    (U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL)))
    (V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL)))
    (hu : ∀ i i', U i' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hw : ∀ j j', V j' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ} (hs : s ≠ 0)
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
    (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
      ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
      ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
    (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
      ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
    (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul (mulF pd) =
      ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
    (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
    (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (unitF pd) =
      ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0) (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar k) * x (eqv k))
    -- the homogeneous matrix units of the even blocks
    (Zb : A.EvenBlocks) {B : ℕ} [NeZero B] (hk : ∀ l, Zb.k l = B ^ 2) (hmT : F.mT = B * B)
    {c : Fin Zb.r → Fin B → Fin B → Fin A.N → ℂ} (hc : FinSuperStarAlgebra.StarMatrixUnits A c)
    (hcz : ∀ l, ∑ p, c l p p = Zb.z l) (upar : Fin Zb.r → Fin B → ZMod 2)
    (hγc : ∀ l p q, A.γ *ᵥ c l p q = (sgn (upar l p) * sgn (upar l q)) • c l p q)
    -- the record field with the laws of the strand
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hcR : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hrR : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even])
    -- the vacuum range
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t₁) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t₁) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀)
    (hU : ∀ i, U i ≫ strandConj pd R (R.G Q₀) = U i) (hV : ∀ j, V j ≫ strandConj pd R (R.G Q₀) = V j)
    (hres : ∀ (b : J₀) (t : Bool) (h : Pl.obj (b, false) ⟶ (cutReadingB pd R).w (.letter qStrandL) ⊗ Pl.obj (b, t)),
      h ≫ (strandConj pd R (R.G Q₀) ▷ Pl.obj (b, t)) = h →
        h ≫ ((∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
          ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j) ▷ Pl.obj (b, t)) = h)
    -- the passages of the points through the crossings past the odd letters
    (hpU : ∀ o i, (stateZReading pd.Z R).PointPasses (U i)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hpV : ∀ o j, (stateZReading pd.Z R).OddPointPasses Bf.toHalfBraiding (V j)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    -- the commutation of the pinned controlled projectors of `X` with the multiplications by the points
    (hEL : ∀ o v i, (cutReadingB pd R).pointLMul (actLX pd o) (U i) ≫ kX[o, v] =
      kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (U i))
    (hWL : ∀ o v j, (fo ◁ kX[o, v]) ≫ (V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
        (cutReadingB pd R).G (actLX pd o) =
      (V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v])
    (hER : ∀ o v i, (cutReadingB pd R).pointRMul (actRX pd o) (U i) ≫ kX[o, v] =
      kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (U i))
    (hWR : ∀ o v j, (kX[o, v] ▷ fo) ≫ (wX[o] ◁ V j) ≫ ((cutReadingB pd R).e _ _).inv ≫
        (cutReadingB pd R).G (actRX pd o) =
      (wX[o] ◁ V j) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v])
    -- the tags of the units
    (eB : Fin Zb.r → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hl : ∀ k, F.mulIdx F.t₀ k = k) (hr : ∀ k, F.mulIdx k F.t₀ = k) (hz : ∀ i, eB i ≫ F.gt F.t₀ = eB i)
    (blkOf : cutGy F.nT (cutL .even) → Fin Zb.r × Fin Zb.r) (hιblk : ∀ g, blkOf (F.ιA _ g) = (blkOf g).swap)
    (hT4 : ∀ g, F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
      Palette.lmulA _ _ R (eB (blkOf g).1) ≫ Palette.rmulA _ _ R (eB (blkOf g).2))
    (hlinkL : ∀ i (b c' : J₀), ∑ p, cutUnitLF pd R Mv xS (cutL .even) i p p b c' =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c')
    (hlinkR : ∀ i (b c' : J₀), ∑ p, cutUnitRF pd R Mv xS (cutL .even) i p p b c' =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c')
    (blkXv : Bool → Fin Dp → Fin Zb.r × Fin Zb.r)
    (hRQXblk : ∀ (o : Bool) (v : Fin Dp) (b c' : J₀),
      codeCompOf CF RQX[o] b c' v =
        (∑ p, cutUnitLF pd R Mv xS (cutL (.odd o)) (blkXv o v).1 p p b c') *
          (∑ q, cutUnitRF pd R Mv xS (cutL (.odd o)) (blkXv o v).2 q q b c') * codeCompOf CF RQX[o] b c' v) :
    ∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀), SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore := by
  -- the laws of the product of the strand
  have hSL := strandLaws_mulF_unitF pd R Rf hcR hrR hw₁ hw₂ hv₀ hv₁ (F.hstrand Rf hcR hrR hw₁ hw₂ hv₀ hv₁)
  have hFR := mulF_frobeniusR pd hSL
  obtain ⟨-, hηL, hηR, hF⟩ := hSL
  -- the matrix-unit vectors
  have hQ₀ := F.read_eq_gradeOf_one_of_pin Q₀ hQ O₀ hvac hcg hgt htr
  have hx := F.vecUnits_superComp_vac (Bf.leftFermion Mv) hu hw eqv s hee heo hoe hoo hshape hmulA Rf hcR hw₁ hw₂
    (mulF_eq_gRZ pd R Tu Rf hcR hw₁ hw₂) hs hηL hηR hF hFR hη he hue Q₀ hQ₀ hres hU hV hc
  have hC : NeutralChart pd R Mv xS (cutVacF pd R Mv Q₀) := by
    rw [show cutVacF pd R Mv Q₀ = _ from funext (cutVacF_eq_liftPair (pd := pd) (R := R) (Mv := Mv) Q₀)]
    exact neutralChart_superComp (Bf.leftFermion Mv) hu hw eqv s hs Q₀ hres hU hV Zb hk hx hcz
  have hxpar : ∀ l p q b, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) b b) *ᵥ xS l p q b =
      sgn (upar l p + upar l q) • xS l p q b := fun l p q b =>
    GeneratedReading.superComp_units_par Mv (cutReadingB pd R) (Bf.leftFermion Mv) eqv s hγ
      (par := upar) hγc l p q b
  -- the edge
  have hxQ : ∀ l p q b, cutVacF pd R Mv Q₀ b *ᵥ xS l p q b = xS l p q b := fun l p q b =>
    cutSuperComp_vac (Bf.leftFermion Mv) U V eqv s Q₀ hU hV (c l p q) b
  have hxpass : ∀ o l p q, CutPassesX pd R Mv o (upar l p + upar l q) (xS l p q) := fun o l p q =>
    cutPassesX_superComp pd R Mv o Bf (hpU o) (hpV o) eqv s (upar l p + upar l q)
      (superComp_support_par hγ (by rw [hγc l p q, SymPlGH.Algebra.Super.sgn_add]))
  have S := cutEdgeSourceF_of F.hRP Q₀ hQ (fun b v hv => ((hC.range b v).mp hv).imp fun _ hK => hK.symm) hxQ hxpass
  have E := cutUnitEdgeF F.hRP hx hxpar (NeZero.pos B) S
  -- the tags
  have TG := UnitTagsF.ofVecUnits pd R Mv O (Bf.leftFermion Mv) U V hEL hWL hER hWR F hx eB hl hr hz blkOf hιblk hT4
    hlinkL hlinkR blkXv hRQXblk Rf hcR hw₁ hw₂
    (fun l p q b => cutSuperComp_pointSpan (Bf.leftFermion Mv) U V eqv s (c l p q) b)
    (fun i => by rw [← hQ₀]; exact hU i) (fun j => by rw [← hQ₀]; exact hV j)
  exact F.inputs_one_weightsAll pd R Mv O (hW := hW) hμ hmT
    (fun ℓ => RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ))
    (fun ℓ b c' => RegularFermionFibre.pairLine_card (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) b c')
    upar hx hC (linePassesNeutral_cutVacF pd R Mv Tu Rf _ _ Q₀) hxpar TG E

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
