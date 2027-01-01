module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsTypeM
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputsSuper
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperLinks
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperWiring
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockData
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordFieldEdge
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperBlockPoints
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs at the fermionic cut of type M from super points of the read strand

Lemma 17.27 (type M); Lemma 17.19;
Lemma 17.16. Let super points of the read strand have a coordinate
superalgebra whose graded blocks have dimension `B²` (type M), with homogeneous star matrix units and a parity
pattern for each block. The components of the points resolve the vacuum range of the fibres over the pairs, since
the projections of the points sum to the vacuum projection; when the grades act freely on the labels they resolve
the whole fibres (`cutStrand_htot_of_free`). The regular facts at the cut exist with multiplicity one and the data of
their tags (`exists_cutFieldsFP_superAt`); the components of the matrix units are the vector units, their diagonal
sums are the components of the block states (`cutSuper_hlinkL`, `cutSuper_hlinkR`, `cutSuper_hRQXblk`), and the
inputs at the fermionic cut follow (`CutFieldsFP.nonempty_inputs_superPts`; `nonempty_cutRecordInputs_superAt_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart statePalette PointsOrth GradeFactorsA GradedMulR statePinA
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity gradeOf)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Algebra.Super (sgn)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Tu

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-! ## The resolution of the fibres over the pairs -/

section Total

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}

end Total

/-! ## The inputs at the cut of type M -/

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.zpS_fdS Notation.cbS_cCS_etc Notation.pdS

include Mv in
/-- **The inputs at the fermionic cut of type M from super points of the read strand** (Lemma 17.27, type M;
Lemmas 17.16, 17.19 and 17.20 and Theorem 17.23): for super points of the read strand whose coordinate superalgebra
has graded blocks of dimension `B²` with homogeneous star matrix units and a parity pattern for each block, at a
chart of the record code letter at the projection onto the normalized graded block points, the passages of the
points, block states fixed by the two involutions of the strand and the remaining laws at the chart, the record tags
carry inputs at the fermionic cut: the regular facts exist with multiplicity one (`exists_cutFieldsFP_superAt`), and
the components of the matrix units give the inputs (`CutFieldsFP.nonempty_inputs_superPts`). -/
theorem nonempty_cutRecordInputs_superAt_one
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {D : ℕ} [NeZero D] (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
      (R.w (Word.letter (none : PLetter Lf.period))) D)
    -- the super points of the read strand and their coordinate superalgebra
    (Q₀ : (statePalette (PD) (PW)).homSpan αA αA)
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {Pr : R.w αA ⟶ R.w αA} (hPr : R.G Q₀ = Pr)
    {m m' : ℕ} {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n) (hm0 : m ≠ 0)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    -- the coordinate superalgebra of the points, its graded blocks of type M and their homogeneous matrix units
    {A : FinSuperStarAlgebra} (e : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hmulA : ∀ x y k, A.mul x y (e k) = ∑ a, ∑ b, s * M a b k * x (e a) * y (e b))
    (hγ : ∀ x k, (A.γ *ᵥ x) (e k) = sgn (GeneratedReading.ptPar k) * x (e k))
    (hue : ∀ k, A.u (e k) = s⁻¹ * eu k) (hsp : A.m * A.mᴴ = 1)
    (hMp : ∀ k a b, s • M (.inl a) (.inl b) (.inl k) = A.m (e (.inl k)) (e (.inl a), e (.inl b)))
    (hev : ∀ k, s⁻¹ • eu (.inl k) = A.u (e (.inl k)))
    (Zb : A.EvenBlocks) (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {B : ℕ} [NeZero B] {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk)
    (hDk : Dk = B ^ 2)
    {cu : Fin Zb.r → Fin B → Fin B → Fin A.N → ℂ} (hcu : StarMatrixUnits A cu) (hcz : ∀ l, ∑ p, cu l p p = Zb.z l)
    (upar : Fin Zb.r → Fin B → ZMod 2)
    (hγc : ∀ l p q, A.γ *ᵥ cu l p q = (sgn (upar l p) * sgn (upar l q)) • cu l p q)
    (hNmul : (pointsProj dK Ue ⊗ₘ pointsProj dK Ue) ≫ Palette.mulReadA _ _ R ≫ pointsProj dK Ue =
      (pointsProj dK Ue ⊗ₘ pointsProj dK Ue) ≫ Palette.mulReadA _ _ R)
    (hNunit : unitReadA _ _ R ≫ pointsProj dK Ue = unitReadA _ _ R)
    (hfixL : ∀ l, Palette.starState _ _ R (superBlockState Zb e Ue s l) = superBlockState Zb e Ue s l)
    (hfixR : ∀ l, Palette.starStateR _ _ R (superBlockState Zb e Ue s l) = superBlockState Zb e Ue s l)
    (hPZ : R.G (Palette.statePZ (PD) (PW)) = pointsProj dK zpS)
    (hpu : PointsPass R Ue)
    -- the grade pins of the palette at the opened points of the code
    (cg : ℂ) (hcg : cg ≠ 0) (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) Ue (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    -- the passages of the opened points of the code and the readers of the grades
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _)
    (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₀)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    -- the constants of the record
    (cCounit : ℂ) (hcCopy : (cCS * cCS)⁻¹ ∈ algNum) (hcA : Palette.readBNorm cg cbS ∈ algNum)
    (hcX : Palette.readXNorm c a cbS ∈ algNum) (hcV : (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr) (hgrP : Pl.PairGradeSupport gr gtr)
    (hcorner : ∀ (w : Fin (D * (Zb.r * Zb.r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ 1 ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, true) n₁)
    (hOps : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj),
      OpsLiteral ((Palette.recordZReading Z R).openedCodeFibre Pl
        (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
        (barePlain ((Palette.recordZReading Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ Z (cCS * cCS)⁻¹ cCounit))
    (x₀ : J₀) (Y : Type) (yL : J₀ → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hdepR : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj)
      (n : ℕ) (N : Mat (cutPalB (pdS (cutScaleOf sT sF))).dim (kWord (ι := CompiledLetter Lf.period) n) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) N)
      (hN : N ∈ (cutPalB (pdS (cutScaleOf sT sF))).homSpan (kWord (ι := CompiledLetter Lf.period) n) .empty)
      (w : PIdx (D * (Zb.r * Zb.r)) (kWord (ι := CompiledLetter Lf.period) n)),
      ∃ g : Y → ℂ, ∀ b : J₀ × Bool,
        rval (cutCodeFibreR (pdS (cutScaleOf sT sF)) R Pl (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs))
          b N hN w = g (yL b.1))
    (hwtR : ∀ (sT sF : ℂ) (g : Y → ℂ), ∑ b : J₀ × Bool,
        loopWeight (cutPlainR (pdS (cutScaleOf sT sF)) R Pl).fibre (pdS (cutScaleOf sT sF)).ω
          (pdS (cutScaleOf sT sF)).ω_memB (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1)))
    -- the record field, the passages of the points and the commutations of the pinned readers
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hcR : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hrR : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even])
    (hxp : ∀ (o : Bool) i, R.PointPasses (Ue i)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hEL : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (Ue i) =
      Palette.leftActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (Ue i) =
      Palette.splitActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i, Palette.prodStates _ _ R (superBlockState Zb e Ue s j) (Ue i) =
      Palette.prodStates _ _ R (Ue i) (superBlockState Zb e Ue s j))
    (hWL : ∀ o k j, (fo ◁ R.pinned O₀ (Palette.stateReadX _ _ o) k) ≫ Palette.leftActXW _ _ R o (Vo j) =
      Palette.leftActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hWR : ∀ o k j, (R.pinned O₀ (Palette.stateReadX _ _ o) k ▷ fo) ≫ Palette.splitActXW _ _ R o (Vo j) =
      Palette.splitActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcentW : ∀ i j, Palette.prodWS _ _ R (Vo j) (superBlockState Zb e Ue s i) =
      Palette.prodSW _ _ R (superBlockState Zb e Ue s i) (Vo j))
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ sT sF : ℂ, ∀ o i, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).PointPasses
      (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
      ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
        (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ sT sF : ℂ, ∀ o j, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).OddPointPasses Bf.toHalfBraiding
      (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
      ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
        (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o))))) :
    Nonempty (CutRecordInputs (Tu)) := by
  have horth := Palette.SuperPoints.pointsOrth_even R hP
  have hmul := Palette.SuperPoints.mulCoords_even R hP
  have hunit := Palette.SuperPoints.unitCoords_even R hP
  have hD : Dk ≠ 0 := hDk ▸ pow_ne_zero 2 (NeZero.ne B)
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hN : A.N ≠ 0 := by
    have hc' := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc'
    omega
  have hm : Zb.r ≠ 0 := (Zb.r_pos hN).ne'
  have hblkd : ∀ l, ∑ p, (fdS) l p p = superBlockState Zb e Ue s l := fun l => by
    have he' : (∑ p, fun n => s * cu l p p (e (.inl n))) = fun n => s * Zb.z l (e (.inl n)) := by
      funext n
      rw [Finset.sum_apply, ← Finset.mul_sum, ← hcz l, Finset.sum_apply]
    exact (map_sum (coordPt Ue) _ _).symm.trans (congrArg (coordPt Ue) he')
  obtain ⟨sT, sF, zr, zo, zs, F, ⟨hμ, hmT, hgt, htr⟩, hl', hr', hz, ⟨blkOf, hιblk, hT4⟩, hRQXblkR⟩ :=
    exists_cutFieldsFP_superAt R Mv Z hZalg hZproj O₀ horth hmul hunit hNmul hNunit hsp Zb e hodd hk hD hs hMp hev
      hfixL hfixR hPZ hpu hm cg HF hgm hl hr hP0 hcomm hassoc hcancel gtr hgtr htm ht₀ hA hpassA hc hadd ha hpin
      htotal hvac Q₀ hQ hQ₀ hgr hadj hidem hKK hlet hcopy cCounit hcCopy hcA hcX hcV (fdS) hblkd hgrS hgrP 1
      (Or.inl rfl) hcorner hOps x₀ Y yL hqw hdepR hwtR
  have hmT' : F.mT = B * B := by rw [hmT, mul_one]
  have hpm : (cutReadingB (pdS (cutScaleOf sT sF)) R).pointMul (mulF (pdS (cutScaleOf sT sF))) =
      mulCut (pdS (cutScaleOf sT sF)) R := by
    rw [GeneratedReading.pointMul, G_mulF (pdS (cutScaleOf sT sF)) R Tu Rf, Iso.inv_hom_id_assoc]
  have hpu' : (cutReadingB (pdS (cutScaleOf sT sF)) R).e₀.inv ≫
      (cutReadingB (pdS (cutScaleOf sT sF)) R).G (unitF (pdS (cutScaleOf sT sF))) =
      unitCut (pdS (cutScaleOf sT sF)) R := by
    rw [G_unitF (pdS (cutScaleOf sT sF)) R Tu Rf, Iso.inv_hom_id_assoc]
  have hP' := (CutSuperPoints.ofStrand (pdS (cutScaleOf sT sF)) R Q₀ hPr hP eqv hs laws hn).points
  have h_rq := cutPd_RQ Z hZalg hZproj (cCS * cCS)⁻¹ cCounit (Palette.readBNorm cg cbS) (Palette.readXNorm c a cbS)
    (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ (cutScaleOf sT sF)
  have hpassZ : ∀ (o : Bool) (l : Fin Zb.r), R.PointPasses ((zpS) l)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))) :=
    fun o l => Palette.pointPasses_coordPt (fun i => hxp o i) _
  have hbs : ∀ l : Fin Zb.r, superBlockState Zb e Ue s l = (cbS) • (zpS) l := fun l => by
    beta_reduce
    rw [centrePt, ← map_smul]
    refine congrArg (coordPt Ue) (funext fun k => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, evenBlockCoord]
    field_simp
  have hEL' := cutPinX_hEL (pdS (cutScaleOf sT sF)) R O₀ (zpS) zr zo zs Tu Rf h_rq hpassZ (mul_ne_zero hs hsD)
    (superBlockState Zb e Ue s) hbs hfixR hfixL Ue hEL hcent
  have hWL' := cutPinX_hWL (pdS (cutScaleOf sT sF)) R O₀ (zpS) zr zo zs Tu Rf h_rq hpassZ (mul_ne_zero hs hsD)
    (superBlockState Zb e Ue s) hbs hfixR hfixL Vo hWL hcentW
  have hER' := cutPinX_hER (pdS (cutScaleOf sT sF)) R O₀ (zpS) zr zo zs Tu Rf h_rq hpassZ (mul_ne_zero hs hsD)
    (superBlockState Zb e Ue s) hbs hfixR hfixL Ue hER hcent
  have hWR' := cutPinX_hWR (pdS (cutScaleOf sT sF)) R O₀ (zpS) zr zo zs Tu Rf h_rq hpassZ (mul_ne_zero hs hsD)
    (superBlockState Zb e Ue s) hbs hfixR hfixL Vo hWR hcentW
  have hres : ∀ (b : J₀) (t : Bool) (h : Pl.obj (b, false) ⟶
      (cutReadingB (pdS (cutScaleOf sT sF)) R).w (.letter qStrandL) ⊗ Pl.obj (b, t)),
      h ≫ (strandConj (pdS (cutScaleOf sT sF)) R (R.G Q₀) ▷ Pl.obj (b, t)) = h →
      h ≫ ((∑ i, (DaggerKaroubi.monoidalDagger d).adjoint
          (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) ≫
            (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) +
        ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint
          (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) ≫
            (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)) ▷ Pl.obj (b, t)) = h :=
    fun b t h hh => by
      have e : (∑ i, (DaggerKaroubi.monoidalDagger d).adjoint
          (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) ≫
            (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) +
          ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint
            (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) ≫
              (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)) =
          strandConj (pdS (cutScaleOf sT sF)) R (R.G Q₀) := hP'.total.symm
      rw [e]
      exact hh
  have hU : ∀ i, (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) ≫
      strandConj (pdS (cutScaleOf sT sF)) R (R.G Q₀) = Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq :=
    fun i => hP'.U_comp_proj h₁f i
  have hV := CutSuperPoints.V_comp_strand Q₀ (CutSuperPoints.ofStrand (pdS (cutScaleOf sT sF)) R Q₀ hPr hP eqv hs
    laws hn) h₁f
  have hlinkL := cutSuper_hlinkL (pdS (cutScaleOf sT sF)) R Mv (Bf.leftFermion Mv) Ue
    (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (fun _ => rfl) e s cu Zb.z hcz hodd Tu Rf
  have hlinkR := cutSuper_hlinkR (pdS (cutScaleOf sT sF)) R Mv (Bf.leftFermion Mv) Ue
    (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (fun _ => rfl) e s cu Zb.z hcz hodd Tu Rf
  have hRQX := cutSuper_hRQXblk (pdS (cutScaleOf sT sF)) R Mv (Bf.leftFermion Mv) Ue
    (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (fun _ => rfl) e s cu Zb.z hcz hodd Tu Rf
    _ (fun v => finProdFinEquiv.symm (finProdFinEquiv.symm v).2) hRQXblkR
  have key := F.nonempty_inputs_superPts (pdS (cutScaleOf sT sF)) R Mv _ hμ Bf
    (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
    (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) hP'.orthU hP'.orthV e hs
    (fun i j => by rw [hpm]; exact hP'.ee i j) (fun i j => by rw [hpm]; exact hP'.eo i j)
    (fun i j => by rw [hpm]; exact hP'.oe i j) (fun i j => by rw [hpm]; exact hP'.oo i j) hP'.coeff_shape
    hmulA (hpu'.trans hP'.unit) hP'.unit_odd hue
    hγ Zb (fun l => (hk l).trans hDk) hmT' hcu hcz upar hγc Rf hcR hrR hw₁ hw₂ hv₀ hv₁ Q₀ hQ O₀ hvac hcg hgt
    htr hU hV hres (hg sT sF) (hq sT sF) hEL' hWL' hER' hWR' (superBlockState Zb e Ue s) hl' hr' hz blkOf hιblk hT4
    hlinkL hlinkR (fun _ v => finProdFinEquiv.symm (finProdFinEquiv.symm v).2) hRQX
  exact key

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
