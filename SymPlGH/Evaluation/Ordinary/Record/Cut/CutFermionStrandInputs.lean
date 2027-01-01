module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperWiring
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs at the fermionic cut from super points of the read strand

Lemma 17.27 (type Q, rule 3); Lemma 17.16;
Lemma 17.19. The odd central involution in the form of the core from super
points of the read strand (`CutFieldsFP.hqueerCore_of_strand`) and the odd units give inputs at the fermionic cut
(`CutFieldsFP.nonempty_inputs_of_strand`).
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
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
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
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Oz

set_option maxHeartbeats 7400000 in
/-- **The record tags carry inputs at the fermionic cut from super points of the read strand** (Lemma 17.27, rule 3;
Lemmas 17.16, 17.19 and 17.20). -/
theorem CutFieldsFP.nonempty_inputs_of_strand {D zm : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    (z : Fin zm → (𝟙_ _ ⟶ R.w αA)) (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)
    (F : CutFieldsFP pd R Mv Oz)
    (U : OddUnitsF pd R Mv Oz F.tagTr (TfF) (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {Pr : R.w αA ⟶ R.w αA} (hPr : R.G Q₀ = Pr)
    {m m' : ℕ} {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M e)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hε : (DaggerKaroubi.monoidalDagger d).adjoint ε.hom = ε.inv)
    (h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) ≠ 0)
    {c₀ : ℂ} (hpin : R.diag (Palette.recordGenMapX (PD) (PW) 0) Palette.vacPinDiag =
      c₀ • superProj (DaggerKaroubi.monoidalDagger d) Ue Vo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips Ue Vo (Palette.strandCrossRead R)) (hscale : Palette.pzScale (PD) * c₀ ^ 20 = s * star s)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    (hμZ : F.μ = 2 → ∃ (l : Fin Zb.r) (B : ℕ), 0 < B ∧ Zb.k l = 2 * B ^ 2)
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : ∀ o, RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    {cA cc a cV σ : ℂ}
    (h_rq : ∀ x, pd.RQ x =
      cutRQc _ _ pd.Z cA (Palette.readXNorm cc a σ) cV ((compiledLetterIdx Lf.period).symm x))
    (hpassZ : ∀ (o : Bool) b, R.PointPasses (z b)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hσ : σ ≠ 0) (bs : Fin zm → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, Palette.starStateR _ _ R (bs i) = bs i) (hbstarL : ∀ i, Palette.starState _ _ R (bs i) = bs i)
    (hEL : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (Ue i) =
      Palette.leftActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (Ue i) =
      Palette.splitActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i, Palette.prodStates _ _ R (bs j) (Ue i) = Palette.prodStates _ _ R (Ue i) (bs j))
    (hWL : ∀ o k j, (fo ◁ R.pinned O₀ (Palette.stateReadX _ _ o) k) ≫ Palette.leftActXW _ _ R o (Vo j) =
      Palette.leftActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hWR : ∀ o k j, (R.pinned O₀ (Palette.stateReadX _ _ o) k ▷ fo) ≫ Palette.splitActXW _ _ R o (Vo j) =
      Palette.splitActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcentW : ∀ i j, Palette.prodWS _ _ R (Vo j) (bs i) = Palette.prodSW _ _ R (bs i) (Vo j))
    {Dv : ℕ} (Ov : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) Dv)
    {t : Fin Dv} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = Ov.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R Ov t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀)
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ o i, (Palette.stateZReading pd.Z R).PointPasses (Ue i ≫ cutOutEven pd R _ cutL_even_eq)
      ((Palette.stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ o j, (Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding
      (Vo j ≫ cutOutEven pd R _ cutL_even_eq)
      ((Palette.stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    {κ : Bool → ℂ} (hκ : ∀ o, κ o ≠ 0)
    (hEE : ∀ o a c, ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c)ᴴ *
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c =
        κ o • (cutFibreF pd R Mv).map (cutRPX pd o) a c)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    Nonempty (CutRecordInputs (Tu)) :=
  F.nonempty_inputs_of_queer U (F.hqueerCore_of_strand O₀ z zr zo zs Q₀ hQ hPr hP eqv hs laws hn h₁f hε h1 hpin
    hc₀ hX hscale Zb hμZ Rf h h_rq hpassZ hσ bs hbs hbstar hbstarL hEL hER hcent hWL hWR hcentW Ov hvac hcg hgt htr B
    hg hq hκ hEE hfaithL hfaithR)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
