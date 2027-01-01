module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperCarry
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionPinActs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerPass
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperPointsTyped
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentreScale
public import SymPlGH.Evaluation.Symmetric.FermionSuperCentre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The wiring of super points of the read strand at the fermionic cut

Lemmas 17.16 and 17.19;
Lemma 17.27 (type Q).

Let orthonormal even and odd points `U`, `V` of the read strand carry the read product and unit in coordinates `M`,
`e` (`SuperPoints`), whose rescaled coordinates form a special dagger Frobenius matrix algebra with a unit of squared
norm the dimension. Then:
* their cup coordinates are unitary (`cupCoeff_unitary_even`, `cupCoeff_unitary_odd`) and their odd centre coordinates
  cancel (`oddCentre_cancels`), so, when the vacuum pin reads as a real multiple of the projection onto the points and
  the points flip under the read crossing of the strand, the centre projection is supported on the points, kills the
  odd points and acts on the even points by the separability operator; hence the graded blocks of the coordinate
  superalgebra have one type (`SuperPoints.exists_typedDiagonalUnits_of_read`);
* followed by the projection onto the range of `A`, they are super points of the strand at the cut
  (`CutSuperPoints.ofStrand`), whose even and odd points are `U i ≫ cutOutEven`, `V j ≫ cutOutEven`, the form in
  which the pins of the controlled projectors of the typed `X` commute with their multiplications
  (`cutPinX_hEL`, `cutPinX_hER`, `cutPinX_hWL`, `cutPinX_hWR`);
* so the record tags carry inputs at the fermionic cut (`CutFieldsFP.nonempty_inputs_of_strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}

/-- **The sign matrix of the parity of the points fixes the even coordinate vectors.** -/
theorem coordParity_single_even {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (i : Fin m) :
    coordParity eqv *ᵥ Pi.single (eqv (.inl i)) (1 : ℂ) = Pi.single (eqv (.inl i)) 1 := by
  funext x
  rw [Matrix.mulVec_diagonal]
  by_cases hx : x = eqv (.inl i)
  · subst hx
    simp [SymPlGH.Algebra.Super.sgn]
  · simp [hx]

/-- **The graded blocks of the coordinate superalgebra of super points of the read strand have one dimension and one
type** (Lemma 17.19): matrix type (`μ = 1`) or queer type (`μ = 2`, an odd central self-adjoint involution
`c`), when the vacuum pin reads as a real multiple `c₀` of the projection onto the points with `pzScale c₀^20 = s s̄`
and the points flip under the read crossing of the strand with itself. -/
theorem SuperPoints.exists_typedDiagonalUnits_of_read
    (hP : SuperPoints d ε Pr U Wo (mulReadA P words R) (unitReadA P words R) M e) {n : ℕ}
    (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) {c₀ : ℂ}
    (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c₀ • superProj d U Wo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips U Wo (strandCrossRead R)) (hscale : pzScale P * c₀ ^ 20 = s * star s)
    (h1 : 𝟙 (𝟙_ Q) ≠ 0) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) :
    ∃ (μ B : ℕ) (Du : SuperDiagonalUnits (hP.coordAlgebra eqv s laws hn) Zb B), (μ = 1 ∨ μ = 2) ∧ 0 < B ∧
      (∀ l, Zb.k l = μ * B ^ 2) ∧
      (μ = 1 → ∀ l p x, (hP.coordAlgebra eqv s laws hn).γ *ᵥ x = -x →
        (hP.coordAlgebra eqv s laws hn).mul ((hP.coordAlgebra eqv s laws hn).mul (Du.y l p) x) (Du.y l p) = 0) ∧
      (μ = 2 → ∃ c : Fin (hP.coordAlgebra eqv s laws hn).N → ℂ,
        (hP.coordAlgebra eqv s laws hn).γ *ᵥ c = -c ∧ (hP.coordAlgebra eqv s laws hn).Central c ∧
        (hP.coordAlgebra eqv s laws hn).mul c c = (hP.coordAlgebra eqv s laws hn).u ∧
        (hP.coordAlgebra eqv s laws hn).sstar c = c ∧
        ∀ l p x, (hP.coordAlgebra eqv s laws hn).γ *ᵥ x = -x → ∃ ν : ℂ,
          (hP.coordAlgebra eqv s laws hn).mul ((hP.coordAlgebra eqv s laws hn).mul (Du.y l p) x) (Du.y l p) =
            ν • (hP.coordAlgebra eqv s laws hn).mul (Du.y l p) c) := by
  have ho : SuperPointsOrth d U Wo := superPointsOrth_of_smul hP.orthU hP.orthV
  have hM : SuperMulCoords d U Wo ε (strandMulRead R) M :=
    superMulCoords_of_closure ho hP.ee hP.eo hP.oe hP.oo
  have hCe := fun b n' => cupCoeff_unitary_even eqv laws hn hs hP.shapeM hP.shapeE b n'
  have hCo := fun b n' => cupCoeff_unitary_odd eqv laws hn hs hP.shapeM hP.shapeE b n'
  have hcan : OddCentreCancels M := fun j k =>
    oddCentre_cancels eqv hs laws hn (hP.parity_mul eqv s) (hP.parity_unit eqv s) hP.shapeM j k
  have h0 : ∀ a b k, M (.inl a) (.inr b) (.inl k) = 0 := fun a b k => by rw [hP.shapeM]; rfl
  have h0' : ∀ a b k, M (.inr a) (.inl b) (.inl k) = 0 := fun a b k => by rw [hP.shapeM]; rfl
  have hγ : ∀ i, (hP.coordAlgebra eqv s laws hn).γ *ᵥ Pi.single (eqv (.inl i)) 1 = Pi.single (eqv (.inl i)) 1 :=
    coordParity_single_even eqv
  have hmul : MulCoords R U (fun k ab => M (.inl ab.1) (.inl ab.2) (.inl k)) := fun a b k => by
    have h := hM.ee a b k
    simp only [GeneratedReading.tensorPoint, OpenedPoints.tensorPt, Category.assoc] at h ⊢
    exact h
  exact SymPlGH.Evaluation.Ordinary.Palette.SuperPoints.exists_typedDiagonalUnits hP eqv s laws hn ho.even
    (statePZ_superSupport R hpin hc₀ ho hf0)
    (statePZ_superOdd R hpin hc₀ ho hf0 hε hM hX e hP.unit hP.shapeE hCe hCo hcan)
    (fun i => statePZ_superPoint_one R hpin hc₀ ho hf0 hε hM hX e hP.unit hP.shapeE hCe hCo
      (A := hP.coordAlgebra eqv s laws hn) (hP.coordEquiv eqv s laws hn) hs hscale rfl h0 h0' i (hγ i))
    hmul h1 hs Zb

end SymPlGH.Evaluation.Ordinary.Palette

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
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

variable (pd R) in
/-- **Super points of the strand at the cut from super points of the read strand** (Lemma 17.16): orthonormal
even and odd points of the read strand resolving the reading `Pr` of `Q₀`, with the read product and unit in the
coordinates `M`, `e`, followed by the projection onto the range of `A`; with a special dagger Frobenius matrix algebra
of the rescaled coordinates whose unit has squared norm the dimension. -/
def CutSuperPoints.ofStrand
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    {Pr : R.w αA ⟶ R.w αA} (hQ : R.G Q₀ = Pr) {m m' : ℕ}
    {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {V : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr U V (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M e)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) : CutSuperPoints pd R ε Q₀ where
  m := m
  m' := m'
  U k := U k ≫ cutOutEven pd R _ cutL_even_eq
  V k := V k ≫ cutOutEven pd R _ cutL_even_eq
  M := M
  e := e
  points := by
    have h := hP.conj (cutOutEven pd R _ cutL_even_eq) (cutInclEven pd R _ cutL_even_eq)
      (cutOutEven_incl pd R _ cutL_even_eq) (adjoint_cutOutEven pd R _ cutL_even_eq)
    rw [← hQ, ← strandConjAt_eq, ← mulCutAt_eq, ← unitCutAt_eq] at h
    exact h
  n := n
  eqv := eqv
  s := s
  hs := hs
  laws := laws
  hn := hn

variable (pd R) in
/-- **The product points of the opened points of the code and the block points**, read in the range of the letters
of the record. -/
def cutStrandZPoints {D zm : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    (z : Fin zm → (𝟙_ _ ⟶ R.w αA)) (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj) :
    OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) (D * (zm * zm)) :=
  Palette.recordZPointsOf pd.Z R O₀ z zr zo zs

open scoped Notation.Oz

set_option hygiene false in
local notation "SpS" => CutSuperPoints.ofStrand pd R Q₀ hPr hP eqv hs laws hn

/-- **The odd central involution of the records at the fermionic cut from super points of the read strand**
(Lemma 17.27 type Q; Lemmas 17.16, 17.19 and 17.20), in the form of the core. The super points of
the strand at the cut are the read points followed by the projection onto the range of `A`
(`CutSuperPoints.ofStrand`); the pins of the controlled projectors of the typed `X` at the product points of the
opened points and the block points commute with their multiplications (`cutPinX_hEL`, `cutPinX_hER`, `cutPinX_hWL`,
`cutPinX_hWR`); the coordinate superalgebra has one type, queer at multiplicity two
(`SuperPoints.exists_typedDiagonalUnits_of_read`, and `n² = 2 m²` has no solution); its odd components pass the
crossings (`cutPassesX_superComp_odd`); and the components of the coordinate basis vectors span the range of the
vacuum (`StrandSpanFamily.ofSuperPoints`). -/
theorem CutFieldsFP.hqueerCore_of_strand {D zm : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    (z : Fin zm → (𝟙_ _ ⟶ R.w αA)) (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)
    (F : CutFieldsFP pd R Mv Oz)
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
    F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ, F.QueerBlock u ∧ F.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar u v v' ∧
          ∀ o, CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v o) ∧
            CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v' o) := by
  obtain ⟨μ, B', Du, hμ12, -, hk, -, hQc⟩ := Palette.SuperPoints.exists_typedDiagonalUnits_of_read R hP eqv hs laws
    hn h₁f hε hpin hc₀ hX hscale h1 Zb
  have hc : F.μ = 2 → ∃ c : Fin (CutSuperPoints.coordAlgebra Q₀ (SpS)).N → ℂ,
      (CutSuperPoints.coordAlgebra Q₀ (SpS)).γ *ᵥ c = -c ∧ (CutSuperPoints.coordAlgebra Q₀ (SpS)).Central c ∧
      (CutSuperPoints.coordAlgebra Q₀ (SpS)).mul c c = (CutSuperPoints.coordAlgebra Q₀ (SpS)).u ∧
      (CutSuperPoints.coordAlgebra Q₀ (SpS)).sstar c = c := by
    intro hμ
    obtain ⟨l, B, hB, hkl⟩ := hμZ hμ
    rcases hμ12 with rfl | rfl
    · exact (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq (a := B') hB (by rw [← hkl, hk l, one_mul])).elim
    · obtain ⟨c, hc1, hc2, hc3, hc4, -⟩ := hQc rfl
      exact ⟨c, hc1, hc2, hc3, hc4⟩
  have hγS := (SpS).points.coordAlgebra_γ (SpS).eqv (SpS).s (SpS).laws (SpS).hn
  have hEL' := cutPinX_hEL pd R O₀ z zr zo zs Tu Rf h_rq hpassZ hσ bs hbs hbstar hbstarL Ue hEL hcent
  have hWL' := cutPinX_hWL pd R O₀ z zr zo zs Tu Rf h_rq hpassZ hσ bs hbs hbstar hbstarL Vo hWL hcentW
  have hER' := cutPinX_hER pd R O₀ z zr zo zs Tu Rf h_rq hpassZ hσ bs hbs hbstar hbstarL Ue hER hcent
  have hWR' := cutPinX_hWR pd R O₀ z zr zo zs Tu Rf h_rq hpassZ hσ bs hbs hbstar hbstarL Vo hWR hcentW
  have hpass := fun (c : Fin (CutSuperPoints.coordAlgebra Q₀ (SpS)).N → ℂ)
      (hc : (CutSuperPoints.coordAlgebra Q₀ (SpS)).γ *ᵥ c = -c) (o : Bool) =>
    cutPassesX_superComp_odd pd R Mv o B (U := (SpS).U) (V := (SpS).V) (A := CutSuperPoints.coordAlgebra Q₀ (SpS))
      (hg o) (hq o) (CutSuperPoints.coordEquiv Q₀ (SpS)) (SpS).s hγS hc
  have SF := StrandSpanFamily.ofSuperPoints F Q₀ hQ (SpS) h₁f Rf h B Zb (fun l l' => (hk l).trans (hk l').symm) hg hq
    hκ hEE hfaithR hfaithL
  have key := F.hqueerCore_of_superPoints Q₀ hQ (SpS) h₁f (B.leftFermion Mv) hEL' hWL' hER' hWR' hc Ov hvac hcg
    hgt htr hpass SF hfaithL hfaithR
  exact key

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
