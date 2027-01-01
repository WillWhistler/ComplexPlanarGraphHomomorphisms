module

public import SymPlGH.Paper.Section17SummandIsoAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtGU

/-!
# Lemma 17.20 at every fermionic cut, at all graded blocks

At the quantifiers of `CutFermionSharedG` with the graded blocks of the coordinate superalgebra arbitrary
(`CutFermionSharedGU`), their one dimension exists (Lemma 17.20, from the pins of the cut) and the edge lemma with its
clause on the summands holds at it (`edge_summands_uniform_at`).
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


section TopU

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

open Lean Meta Elab Tactic in
/-- `note_blockDim h := hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale h1 Zb` adds `h`, the one dimension of the graded
blocks from `exists_blockDim_of_read`, with the reading read off the type of the super points `hP`. -/
local elab "note_blockDim " h:ident " := " xs:(ppSpace colGt ident)* : tactic => withMainContext do
  let vs ← xs.mapM fun x => return mkFVar (← getFVarId x)
  let hPty := (← inferType vs[0]!).consumeMData
  let u := hPty.getAppArgs
  let b := u.size
  unless b ≥ 13 && vs.size == 15 do throwError "unexpected SuperPoints spine"
  unless hPty.getAppFn.isConstOf ``SymPlGH.Evaluation.Symmetric.SuperPoints do throwError "expected SuperPoints"
  let μ := u[b - 4]!.consumeMData
  unless μ.getAppFn.isConstOf ``SymPlGH.Evaluation.Ordinary.Palette.mulReadA do throwError "expected mulReadA"
  -- `mulReadA` and `SuperPoints` omit the two unused monoidal instances; they are synthesized
  let pre0 := μ.getAppArgs
  unless pre0.size == 16 do throwError "unexpected mulReadA spine {pre0.size}"
  let Q := pre0[9]!
  let mpTy ← mkAppOptM ``CategoryTheory.MonoidalPreadditive #[some Q, some pre0[10]!, some pre0[11]!, some pre0[13]!]
  let mp ← synthInstance mpTy
  let mlTy ← mkAppOptM ``CategoryTheory.MonoidalLinear
    #[some (mkConst ``Complex), none, some Q, some pre0[10]!, some pre0[11]!, some pre0[12]!, some pre0[13]!, some mp]
  let ml ← synthInstance mlTy
  let pre := pre0.extract 0 14 ++ #[mp, ml] ++ pre0.extract 14 16
  let hsTy := (← inferType vs[2]!).consumeMData
  unless hsTy.isAppOfArity ``Ne 3 do throwError "expected nonzero scale"
  let s := hsTy.getAppArgs[1]!
  let args := pre ++
    #[u[b-10]!, u[b-13]!, u[b-12]!, u[b-6]!, u[b-5]!,
      u[b-8]!, u[b-2]!, u[b-1]!, u[b-7]!, vs[0]!,
      vs[13]!, vs[1]!, s] ++
    vs.extract 2 7 ++ #[vs[14]!] ++ vs.extract 7 13
  let c := ``SymPlGH.Evaluation.Ordinary.Palette.SuperPoints.exists_blockDim_of_read
  let ci ← getConstInfo c
  unless pre.size == 18 && args.size == ci.type.getForallBinderNames.length do
    throwError "unexpected block dimension arity {pre.size} {args.size} {ci.type.getForallBinderNames.length} {b}"
  let lvls := ci.levelParams.map fun _ => Level.zero
  let pf := mkAppN (mkConst c lvls) args
  let ty := (ci.instantiateTypeLevelParams lvls).getForallBody.instantiateRev args
  let g ← getMainGoal
  let g' ← g.assert h.getId ty pf
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

open Lean Meta Elab Tactic in
/-- `finish_uniform he xs… hk` closes the goal by `he` applied to the locals `xs` through the graded blocks, the
dimension read off the right side of the type of `hk`, and `hk`. -/
local elab "finish_uniform " he:ident xs:(ppSpace colGt ident)* : tactic => withMainContext do
  let heE := mkFVar (← getFVarId he)
  let vs ← xs.mapM fun x => return mkFVar (← getFVarId x)
  let hk := vs.back!
  let hkTy ← instantiateMVars (← inferType hk)
  let dim ← (do
    let .forallE _ _ body _ := hkTy.consumeMData | throwError "finish_uniform: unexpected type of hk"
    let some (_, _, r) := body.consumeMData.eq? | throwError "finish_uniform: unexpected type of hk"
    if r.hasLooseBVars then throwError "finish_uniform: dimension depends on the index"
    pure r : TacticM Expr)
  let heApp := mkAppN heE (vs.pop ++ #[dim, hk])
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgt := tgt.consumeMData
  unless tgt.isAppOfArity ``_root_.Exists 2 do throwError "finish_uniform: goal is not an existential"
  let .const _ lvls := tgt.getAppFn | throwError "finish_uniform: unexpected head"
  let α := tgt.getAppArgs[0]!
  let p := tgt.getAppArgs[1]!
  let body := (p.beta #[dim]).consumeMData
  unless body.isAppOfArity ``_root_.And 2 do throwError "finish_uniform: expected a conjunction"
  let pf := mkApp4 (mkConst ``_root_.Exists.intro lvls) α p dim
    (mkApp4 (mkConst ``_root_.And.intro) body.getAppArgs[0]! body.getAppArgs[1]! hk heApp)
  g.assign pf
  replaceMainGoal []

without_info_trees
/-- **Lemma 17.20 at every fermionic cut, at all graded blocks.** At every presentation with a nonzero moment at an
odd degree, at every opening datum, every braided cut fermion over a neutral fermion label, every set of super points
of the neutral sector at the cut and all graded blocks of their coordinate superalgebra (the quantifiers of
`CutFermionSharedGU`), the graded blocks have one dimension `Dk` (Lemma 17.20, from the pins of the cut,
`exists_blockDim_of_read`), and at it the shared data of the records exist with the maps `φ`, `φ'` of
`EdgeSummandsShared` (`edge_summands_at`). -/
theorem edge_summands_uniform_at :
    CutFermionSharedGU (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@EdgeSummandsShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have he := edge_summands_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  have hs : ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  refine hp.2.2.2.elim fun c₀ hq => ?_
  have h₁f := hp.1
  have hε := hp.2.1
  have h1 := hp.2.2.1
  have hvpin := hq.1
  have hc₀ := hq.2.1
  have hX := hq.2.2.1
  have hscale := hq.2.2.2
  note_blockDim hbd := hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale h1 Zb n c₀
  have hk := (Classical.choose_spec (Classical.choose_spec hbd)).2.2.1
  finish_uniform he Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
    fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
    m m' U V M e hP hpU hpV n eqv laws hn Zb hk

end TopU

end SymPlGH.Paper.EdgeCut
