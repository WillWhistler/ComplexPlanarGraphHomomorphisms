module

public import SymPlGH.Paper.EdgeCalculusCut
public import SymPlGH.Paper.EdgeMirrorAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSectorVac
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperPins
public import SymPlGH.Util.WithoutInfoTrees

/-!
# Lemma 17.20 at every fermionic cut: both halves

The edge lemma at the fibres of the cut over which the records are assembled: at every opening
datum, every braided cut fermion over a neutral fermion label, and every set of super points of the
neutral sector at the cut (with the data shared by the records, `FermionCutShared`), at every chart
of the record code letter and every label, both maps of the lemma exist on the coordinate
superalgebra `A` of the points (`edge_at`):

* `φ`: the edge, preceded by the right action of a homogeneous `x` (the right multiplication by `x`
  after the parity of the odd letter to the power `|x|`), is the edge followed by the left action of `φ(x)`;
* `φ'`: the edge, preceded by the left action of `x`, is the edge followed by the right action of
  `φ'(x)`;
* `1 ⊗ φ` and `1 ⊗ φ'` (the maps `Ψ`, `Φ` of the strand) carry `A₀` into itself and the unit to
  the unit, and `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{A₀A₀}`, `Φ ∇ = ∇ (Φ ⊗ Φ) P_{A₀A₀}`;
* both preserve the parities, both satisfy `φ(x y) = (-1)^(|x||y|) φ(y) φ(x)` for homogeneous `x`,
  `y` for the product of `A`, and both carry the unit to the unit;
* the coordinates of `φ`, `φ'` are those of `Ψ`, `Φ` (`cutPsiF`, `cutPhiF`): `1 ⊗ φ`, `1 ⊗ φ'` are these maps;
* in the coordinates the right action of a homogeneous `x`, defined with the passage of `x` past the odd letter, is
  the right multiplication by `x` after the parity of the odd letter to the power `|x|` (`rightAction_coords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeCut

open SymPlGH.Paper.EdgeMirrorCut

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
/-- **The shared data of the records at the cut, with both halves of Lemma 17.20 at its fibres**:
the shared data `sh`, and at every chart of the record code letter, every scale, every odd letter `o`
and every label `y`, linear maps `φ` and `φ'` of the coordinate superalgebra `A` of the super points
such that the edge, preceded by the right action of a homogeneous `x` (after the parity of the odd
letter to the power `|x|`), is the edge followed by the left action of `φ(x)`, and the edge, preceded
by the left action of `x`, is the edge followed by the right action of `φ'(x)`; both preserve the
parities; `φ(x y) = (-1)^(|x||y|) φ(y) φ(x)` and `φ'(x y) = (-1)^(|x||y|) φ'(y) φ'(x)` for homogeneous
`x`, `y`; `φ(1) = 1`, `φ'(1) = 1`; and the maps `Ψ`, `Φ` of the strand (`1 ⊗ φ`, `1 ⊗ φ'`) carry
`A₀` into itself, carry the unit to the unit, and satisfy `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{A₀A₀}`,
`Φ ∇ = ∇ (Φ ⊗ Φ) P_{A₀A₀}` on `A₀ ⊗ A₀` (`EdgeCalculus`, `EdgeMirrorCalculus`); the coordinates of `φ` and `φ'`
at `y` are those of `Ψ` and `Φ` (`cutPsiF`, `cutPhiF`), so that `1 ⊗ φ` and `1 ⊗ φ'` are these maps of the calculus;
and in the coordinates the right action of a homogeneous `x` (the passage of `x` from the left of the odd letter to
its right, followed by the action) is the right multiplication by `x` after the parity of the odd letter to the power
`|x|`. -/
def EdgeShared {D : ℕ} [NeZero D]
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
      (hZproj : Z.proj = SymPlGH.Evaluation.Ordinary.Palette.statePZ (PD) (PW)) (sT sF : ℂ) (o : Bool) (y : J₀),
      (∃ φ : (Fin (AA).N → ℂ) →ₗ[ℂ] (Fin (AA).N → ℂ),
        (∀ x (b : Bool), (AA).γ *ᵥ x = (if b then -x else x) → ∀ e : J₀,
          (cutFibreF (pdA) R Mv).map (edgeLetter (pd := pdA) Tu sh.Rf o (sh.h o)) y e *
              ((cutFibreF (pdA) R Mv).rightMulMat (actRX (pdA) o) (scA e x) y *
                (cutFibreF (pdA) R Mv).gradPow (Y := .letter (cutL (.odd o)))
                  (cutFermionFibre (pdA) R Mv).pairPar b y e) =
            (cutFibreF (pdA) R Mv).leftMulMat (actLX (pdA) o) (scA y (φ x)) e *
              (cutFibreF (pdA) R Mv).map (edgeLetter (pd := pdA) Tu sh.Rf o (sh.h o)) y e) ∧
        (∀ x, φ ((AA).γ *ᵥ x) = (AA).γ *ᵥ φ x) ∧
        (∀ x x' (bx bx' : Bool), (AA).γ *ᵥ x = (if bx then -x else x) →
          (AA).γ *ᵥ x' = (if bx' then -x' else x') →
          φ ((AA).mul x x') = (if bx && bx' then -1 else 1 : ℂ) • (AA).mul (φ x') (φ x)) ∧
        φ (AA).u = (AA).u ∧
        (∀ x, scA y (φ x) = cutPsiF (pdA) R Mv o y *ᵥ scA y x)) ∧
      (∃ φ' : (Fin (AA).N → ℂ) →ₗ[ℂ] (Fin (AA).N → ℂ),
        (∀ x (b : Bool), (AA).γ *ᵥ x = (if b then -x else x) → ∀ a : J₀,
          (cutFibreF (pdA) R Mv).map (edgeLetter (pd := pdA) Tu sh.Rf o (sh.h o)) a y *
              (cutFibreF (pdA) R Mv).leftMulMat (actLX (pdA) o) (scA a x) y =
            (cutFibreF (pdA) R Mv).rightMulMat (actRX (pdA) o) (scA y (φ' x)) a *
              (cutFibreF (pdA) R Mv).gradPow (Y := .letter (cutL (.odd o)))
                (cutFermionFibre (pdA) R Mv).pairPar b a y *
              (cutFibreF (pdA) R Mv).map (edgeLetter (pd := pdA) Tu sh.Rf o (sh.h o)) a y) ∧
        (∀ x, φ' ((AA).γ *ᵥ x) = (AA).γ *ᵥ φ' x) ∧
        (∀ x x' (bx bx' : Bool), (AA).γ *ᵥ x = (if bx then -x else x) →
          (AA).γ *ᵥ x' = (if bx' then -x' else x') →
          φ' ((AA).mul x x') = (if bx && bx' then -1 else 1 : ℂ) • (AA).mul (φ' x') (φ' x)) ∧
        φ' (AA).u = (AA).u ∧
        (∀ x, scA y (φ' x) = cutPhiF (pdA) R Mv o y *ᵥ scA y x)) ∧
      EdgeCalculus (pdA) sh.Rf o sh.Q₀ ∧ EdgeMirrorCalculus (pdA) sh.Rf o sh.Q₀ ∧
      (∀ x (b : Bool), (AA).γ *ᵥ x = (if b then -x else x) → ∀ (a e : J₀)
        (z : (cutFibreF (pdA) R Mv).Idx (.letter (cutL (.odd o))) a e → ℂ),
        (cutFibreF (pdA) R Mv).map (actRX (pdA) o) a e *ᵥ
            ((fibreZ (pdA) R Mv).map (crossZ (pdA) o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a e *ᵥ
              ((cutFibreF (pdA) R Mv).J (.letter qStrandL) (.letter (cutL (.odd o))) a e *ᵥ
                relTensorVec a (scA a x) z)) =
          (cutFibreF (pdA) R Mv).rightMulMat (actRX (pdA) o) (scA e x) a *ᵥ
            ((cutFibreF (pdA) R Mv).gradPow (Y := .letter (cutL (.odd o)))
              (cutFermionFibre (pdA) R Mv).pairPar b a e *ᵥ z)))

without_info_trees
/-- Both halves of Lemma 17.20 at the fibres of the shared data of the records at the cut. -/
def edgeShared_of {D : ℕ} [NeZero D]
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
    EdgeShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨sh, ⟨fun Z hZalg hZproj sT sF o y =>
    ⟨edge_superPoints_coords _ (fun _ => rfl) R Mv sh.Rf o (sh.h o) sh.Q₀ sh.hQ
      (CutSuperPoints.ofStrand _ R sh.Q₀ sh.hPr hP eqv hs laws hn) h₁f Bf (sh.hg Z hZalg hZproj sT sF o)
      (sh.hq Z hZalg hZproj sT sF o) y,
    edge_mirror_superPoints_coords _ (fun _ => rfl) R Mv sh.Rf o (sh.h o) sh.Q₀ sh.hQ
      (CutSuperPoints.ofStrand _ R sh.Q₀ sh.hPr hP eqv hs laws hn) h₁f Bf (sh.hg Z hZalg hZproj sT sF o)
      (sh.hq Z hZalg hZproj sT sF o) y,
    edge_calculus_superPoints _ (fun _ => rfl) R Mv sh.Rf o (sh.h o) sh.Q₀ sh.hQ
      (CutSuperPoints.ofStrand _ R sh.Q₀ sh.hPr hP eqv hs laws hn) h₁f Bf (sh.hg Z hZalg hZproj sT sF o)
      (sh.hq Z hZalg hZproj sT sF o)
      (fun i => crossAZ_pointPasses _ R _ cutL_even_eq (hpU _ i))
      (fun j => crossAZ_oddPointPasses _ R _ cutL_even_eq _ (hpV _ j)),
    edge_mirror_calculus_superPoints _ (fun _ => rfl) R Mv sh.Rf o (sh.h o) sh.Q₀ sh.hQ
      (CutSuperPoints.ofStrand _ R sh.Q₀ sh.hPr hP eqv hs laws hn) h₁f Bf (sh.hg Z hZalg hZproj sT sF o)
      (sh.hq Z hZalg hZproj sT sF o)
      (fun i => crossAZ_pointPasses _ R _ cutL_even_eq (hpU _ i))
      (fun j => crossAZ_oddPointPasses _ R _ cutL_even_eq _ (hpV _ j)),
    fun x b hb a e z => rightAction_coords _ R Mv o sh.Q₀
      (CutSuperPoints.ofStrand _ R sh.Q₀ sh.hPr hP eqv hs laws hn) Bf (sh.hg Z hZalg hZproj sT sF o)
      (sh.hq Z hZalg hZproj sT sF o) x b hb a e z⟩⟩⟩

end Statement

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (EdgeShared …)` from `Nonempty (FermionCutShared …)`, `s ≠ 0`, the absence
of arrows from the unit to the fermion and the passages of the points through the crossings of the strand: applies `edgeShared_of`, with the arguments of the type of the
shared data, inside the given `Nonempty`. -/
local elab "finish_edge " hsh:ident hs:ident hf:ident hu:ident hv:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_edge: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_edge: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``FermionCutShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``FermionCutShared 51 do
    throwError "finish_edge: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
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
      (mkAppN (mkConst ``edgeShared_of) (a ++ #[sh, hsE, hfE, huE, hvE])))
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
/-- **Lemma 17.20 at every fermionic cut.** At every presentation with a nonzero moment at an odd
degree, at every opening datum, every braided cut fermion over a neutral fermion label and every set
of super points of the neutral sector at the cut (the quantifiers of `CutFermionSharedAt`), the
shared data of the records exist and at every chart of the record code letter, every odd letter and
every label the maps `φ` and `φ'` of the coordinate superalgebra exist: the edge preceded by the
right action of `x` is the edge followed by the left action of `φ(x)`, the edge preceded by the left
action of `x` is the edge followed by the right action of `φ'(x)`, both maps are even, reverse
products with the sign `(-1)^(|x||y|)`, and carry `1` to `1`; and the maps `Ψ`, `Φ` of the strand
(`1 ⊗ φ`, `1 ⊗ φ'`) carry `A₀` into itself and the unit to the unit, and `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{A₀A₀}`,
`Φ ∇ = ∇ (Φ ⊗ Φ) P_{A₀A₀}` on `A₀ ⊗ A₀`, and they are the maps `1 ⊗ φ`, `1 ⊗ φ'`: their coordinates are those of
`φ`, `φ'`; in the coordinates the right action of a homogeneous `x` is the right multiplication by `x` after the parity
of the odd letter to the power `|x|`. -/
theorem edge_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@EdgeShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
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
  finish_edge hsh' hs h₁f hpU hpV

end Top

end SymPlGH.Paper.EdgeCut
