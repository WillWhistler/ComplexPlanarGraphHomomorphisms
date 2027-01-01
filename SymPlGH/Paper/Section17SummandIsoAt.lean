module

public import SymPlGH.Paper.EdgeAt
public import SymPlGH.Paper.Section17SummandIso

/-!
# Lemma 17.20 at every fermionic cut, with its clause on the summands

The edge lemma at the fibres of the cut over which the records are assembled (`edge_at`), with its last clause: the
graded blocks of the coordinate superalgebra `A` of the super points (the summands of `A₀`) having one dimension
(Lemma 17.20, the quantifier `∀ l, Zb.k l = Dk`), for every summand `k` with unit `η_k` the map
`x ↦ η_k φ(x)` is an isomorphism from exactly one summand onto the summand `k` that reverses products with the sign
`-1` when two odd elements are exchanged, and it is zero on the other summands; likewise for `φ'`
(`edge_summands_at`, from `summands_receive`).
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
/-- **The shared data of the records at the cut, with Lemma 17.20 and its clause on the summands at its fibres**:
the shared data `sh`, and at every chart of the record code letter, every scale, every odd letter `o` and every label
`y`, the maps `φ` and `φ'` of the coordinate superalgebra `A` of the super points of `EdgeShared` (the edge, preceded
by the right action of `x`, is the edge followed by the left action of `φ(x)`; the edge, preceded by the left action
of `x`, is the edge followed by the right action of `φ'(x)`; both even, reversing products with the sign
`(-1)^(|x||y|)`, carrying `1` to `1`; `1 ⊗ φ` and `1 ⊗ φ'` in the calculus, read in the coordinates from `Ψ` and `Φ`; the right action
in the coordinates), and for every summand `k` with unit `η_k` the map
`x ↦ η_k φ(x)` is an isomorphism from exactly one summand onto `k` that reverses products with the sign `-1` when
two odd elements are exchanged, and is zero on the other summands; likewise for `φ'` (`SummandsReceive`). -/
def EdgeSummandsShared {D : ℕ} [NeZero D]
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
        φ (AA).u = (AA).u ∧ (∀ x, scA y (φ x) = cutPsiF (pdA) R Mv o y *ᵥ scA y x) ∧
        SymPlGH.Paper.Section17.SummandsReceive Zb φ) ∧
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
        φ' (AA).u = (AA).u ∧ (∀ x, scA y (φ' x) = cutPhiF (pdA) R Mv o y *ᵥ scA y x) ∧
        SymPlGH.Paper.Section17.SummandsReceive Zb φ') ∧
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
/-- Lemma 17.20 with its clause on the summands, from both halves of the lemma (`EdgeShared`). -/
def edgeSummandsShared_of {D : ℕ} [NeZero D]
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
    (es : EdgeShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))
    (hk : ∀ l, Zb.k l = Dk) :
    EdgeSummandsShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨es.1, ⟨fun Z hZalg hZproj sT sF o y => by
    obtain ⟨⟨φ, h1, h2, h3, h4, h5⟩, ⟨φ', g1, g2, g3, g4, g5⟩, hc1, hc2, hra⟩ := es.2.down Z hZalg hZproj sT sF o y
    exact ⟨⟨φ, h1, h2, h3, h4, h5, SymPlGH.Paper.Section17.summands_receive Zb hk φ h2 h3 h4⟩,
      ⟨φ', g1, g2, g3, g4, g5, SymPlGH.Paper.Section17.summands_receive Zb hk φ' g2 g3 g4⟩, hc1, hc2, hra⟩⟩⟩

end Statement

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (EdgeSummandsShared …)` from `Nonempty (EdgeShared …)`: applies `edgeSummandsShared_of`, with
the arguments of the type of the given data, inside the given `Nonempty`. -/
local elab "finish_summands " h:ident hk:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_summands: goal is not Nonempty: {gty}"
  let hE := mkFVar (← getFVarId h)
  let hkE := mkFVar (← getFVarId hk)
  let nty := (← instantiateMVars (← inferType hE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_summands: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``EdgeShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``EdgeShared 51 do
    throwError "finish_summands: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `es α fun es =>
    mkLambdaFVars #[es] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``edgeSummandsShared_of) ((a.push es).push hkE)))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hE, f]))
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
/-- **Lemma 17.20 at every fermionic cut, with its clause on the summands.** At every presentation with a nonzero
moment at an odd degree, at every opening datum, every braided cut fermion over a neutral fermion label and every
set of super points of the neutral sector at the cut (the quantifiers of `CutFermionSharedAt`), the shared data of
the records exist and at every chart of the record code letter, every odd letter and every label the maps `φ` and
`φ'` of the coordinate superalgebra exist, with the properties of `edge_at`, and, the graded blocks having the one
dimension `Dk` of the quantifiers, for every summand `k` with unit `η_k` the map `x ↦ η_k φ(x)` is an isomorphism from exactly one
summand onto `k` that reverses products with the sign `-1` when two odd elements are exchanged and is zero on the
other summands; likewise for `φ'`. -/
theorem edge_summands_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@EdgeSummandsShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have he := edge_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app h := (he) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  finish_summands h hk

end Top

end SymPlGH.Paper.EdgeCut
