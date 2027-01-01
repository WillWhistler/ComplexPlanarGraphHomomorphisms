module

public import SymPlGH.Paper.EdgeAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSectorVac
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperPins
public import SymPlGH.Util.WithoutInfoTrees

/-!
# Section 17.6, Lemma 17.17, at every fermionic cut

At the fibres of the cut over which the records are assembled (the quantifiers of
`CutFermionSharedAt`), in the coordinates of the fibre over the pairs (`cutFibreF`):

* (CR1)–(CR4) (`CoordsAreMatrices`);
* the coordinate space of the wire `A₀` (the range of the vacuum) between two different face labels
  is zero;
* (CR5′) for every wire: for every compiled letter `c`, the coordinates of the passage of the strand
  through `c` (`crossLZ`) are the signed exchange `ξ ⊗ z ↦ (-1)^(|ξ||z|) z ⊗ ξ` on the components `ξ`
  of homogeneous elements of the coordinate superalgebra of the super points; for even `ξ` (CR5) they
  are the exchange (`coords_at`).

The passages come from the passages of the points through the crossings of the palette, for every
letter (`crossLZ_pointPasses`, `crossLZ_oddPointPasses`, `cut_passage_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeCut

open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.CoordsMatrices

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity ZChart)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Statement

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀
/-- **(CR5′) for every letter at the fermionic cut**: for super points of the strand whose even points
pass the passage through a letter `c` literally and whose odd points pass it with the half-braiding
of the fermion, the coordinates of the passage send `ξ ⊗ z` to `(-1)^(|ξ||z|) z ⊗ ξ` for the
components `ξ` of a homogeneous element of the coordinate superalgebra. -/
theorem cut_passage_letter (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (c : CompiledLetter Lf.period)
    (hU : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd _ (cutL_eq .even) _ c (cutL_eq c))))
    (hV : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd _ (cutL_eq .even) _ c (cutL_eq c))))
    (x : Fin (CutSuperPoints.coordAlgebra Q₀ Sp).N → ℂ) (bx : Bool)
    (hx : (CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x = if bx then -x else x) (b e : J₀)
    (z : (fibreZ pd R Mv).Idx (.letter (cutL c)) b e → ℂ) :
    (fibreZ pd R Mv).map (crossLZ pd _ (cutL_eq .even) _ c (cutL_eq c)) b e *ᵥ
        ((fibreZ pd R Mv).J (.letter qStrandL) (.letter (cutL c)) b e *ᵥ
          relTensorVec b ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V
            (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s b x) z) =
      (fibreZ pd R Mv).J (.letter (cutL c)) (.letter qStrandL) b e *ᵥ relTensorVec e
        ((if bx then gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL c)) b e) else 1) *ᵥ z)
        ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s e x) := by
  have h := passage_superComp Mv (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R) B
    (crossLZ pd _ (cutL_eq .even) _ c (cutL_eq c)) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hU hV
    (Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn) x bx hx b e z
  simp only [← superComp_cut_eq pd R Mv] at h
  exact h

set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdA" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (SymPlGH.Evaluation.Ordinary.Palette.readBNorm cg cbS)
  (SymPlGH.Evaluation.Ordinary.Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹
  (cutScaleOf sT sF)
set_option hygiene false in
local notation "AA" => hP.coordAlgebra eqv s laws hn
set_option hygiene false in
local notation "scA" => (cutReadingB (pdA) R).superCompLin Mv (Bf.leftFermion Mv)
  (fun k => Ue k ≫ cutOutEven (pdA) R _ cutL_even_eq) (fun k => Vo k ≫ cutOutEven (pdA) R _ cutL_even_eq)
  (hP.coordEquiv eqv s laws hn) s

without_info_trees
/-- **The shared data of the records at the cut, with Lemma 17.17 at
its fibres**: at every chart of the record code letter and every scale, (CR1)–(CR4) in the fibre over the
pairs, the zero coordinate space of `A₀` between different face labels, and (CR5′) for every letter. -/
def CoordsShared {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (∀ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = SymPlGH.Evaluation.Ordinary.Palette.statePZ (PD) (PW)) (sT sF : ℂ),
      CoordsAreMatrices (cutFibreF (pdA) R Mv) ∧
      (∀ a b : J₀, a ≠ b → ∀ v : (cutFibreF (pdA) R Mv).Idx (.letter qStrandL) a b → ℂ,
        cutVacAt (pdA) R Mv sh.Q₀ a b *ᵥ v = v → v = 0) ∧
      (∀ (cl : CompiledLetter Lf.period) (x : Fin (AA).N → ℂ) (bx : Bool), (AA).γ *ᵥ x = (if bx then -x else x) →
        ∀ (b e : J₀) (z : (fibreZ (pdA) R Mv).Idx (.letter (cutL cl)) b e → ℂ),
          (fibreZ (pdA) R Mv).map (crossLZ (pdA) _ (cutL_eq .even) _ cl (cutL_eq cl)) b e *ᵥ
              ((fibreZ (pdA) R Mv).J (.letter qStrandL) (.letter (cutL cl)) b e *ᵥ relTensorVec b (scA b x) z) =
            (fibreZ (pdA) R Mv).J (.letter (cutL cl)) (.letter qStrandL) b e *ᵥ relTensorVec e
              ((if bx then gradingOp ((cutFermionFibre (pdA) R Mv).pairPar (.letter (cutL cl)) b e) else 1) *ᵥ z)
              (scA e x)))

without_info_trees
/-- Lemma 17.17 at the fibres of the shared data of the records at the cut. -/
def coordsShared_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))
    (hs : s ≠ 0) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hpU : SymPlGH.Evaluation.Ordinary.Palette.PointsPass R Ue)
    (hpV : ∀ (b : PLetter Lf.period) (j : Fin m'), R.OddPointPasses Bf.toHalfBraiding (Vo j)
      (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) b))) :
    CoordsShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨sh, ⟨fun Z hZalg hZproj sT sF =>
    ⟨coordsAreMatrices _,
      fun a b hab v hv => cut_vac_off_zero (pdA) R Mv sh.Q₀ (CutSuperPoints.ofStrand (pdA) R sh.Q₀ sh.hPr hP eqv hs laws hn)
        Bf hab v hv,
      fun cl x bx hx b e z => cut_passage_letter R Mv (pdA) sh.Q₀ (CutSuperPoints.ofStrand (pdA) R sh.Q₀ sh.hPr hP eqv hs laws hn)
        Bf cl (fun i => crossLZ_pointPasses (pdA) R _ cutL_even_eq _ cl (cutL_eq cl) (hpU _ i))
        (fun j => crossLZ_oddPointPasses (pdA) R _ cutL_even_eq _ cl (cutL_eq cl) _ (hpV _ j)) x bx hx b e z⟩⟩⟩

end Statement

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (CoordsShared …)` from `Nonempty (FermionCutShared …)`, `s ≠ 0`, the absence
of arrows from the unit to the fermion and the passages of the points through the crossings of the strand: applies `coordsShared_of`, with the arguments of the type of the
shared data, inside the given `Nonempty`. -/
local elab "finish_coords " hsh:ident hs:ident hf:ident hu:ident hv:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_coords: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_coords: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``FermionCutShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``FermionCutShared 51 do
    throwError "finish_coords: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let hsE := mkFVar (← getFVarId hs)
  let hfE := mkFVar (← getFVarId hf)
  let huE := mkFVar (← getFVarId hu)
  let hvE := mkFVar (← getFVarId hv)
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `sh α fun sh =>
    mkLambdaFVars #[sh] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``coordsShared_of) (a ++ #[sh, hsE, hfE, huE, hvE])))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hshE, f]))
  replaceMainGoal []

section Top

attribute [local instance] SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.group
  SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.fintype

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

without_info_trees
/-- **"The coordinates are matrices" at every fermionic cut.** At every presentation with a nonzero
moment at an odd degree, at every opening datum, every braided cut fermion over a neutral fermion
label and every set of super points of the neutral sector at the cut (the quantifiers of
`CutFermionSharedAt`), the shared data of the records exist and at every chart of the record code
letter: (CR1)–(CR4) hold in the fibre over the pairs; the coordinate space of `A₀` between two
different face labels is zero; and for every letter the coordinates of the passage of the strand
through it are the signed exchange on the components of homogeneous elements (CR5′), the exchange on
even ones (CR5). -/
theorem coords_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@CoordsShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hsh := cutFermionSharedAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  note_app hsh' := (hsh) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  have hs : ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have h₁f := hp.1
  finish_coords hsh' hs h₁f hpU hpV

end Top

end SymPlGH.Paper.EdgeCut
