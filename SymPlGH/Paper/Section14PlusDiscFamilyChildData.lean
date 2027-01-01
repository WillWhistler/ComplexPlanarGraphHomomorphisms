module

public import SymPlGH.Paper.Section14PlusDiscFamilyChildRun
public import SymPlGH.Paper.Section14PlusC1ArrSem

/-! Geometry of the whole body and of each individual hole, independently
of whether the chosen station has a row in the pruned fold. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

variable (S : Section14Concrete X Cp)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks




local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐀" => Section14Composite.Piece 𝐏
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐅" r:max b:max => (decodeArr 𝐄 (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b) [[]]).2.2
local notation "𝐋" x => plusRunList X H.concrete x
local notation "𝐑𝐅" x => plusRunStepLift X H.concrete x
local notation "𝐑𝐎" x => pathOffset (𝐑𝐅 x)

open SymPlGH.Paper.MovingNames

section BodyData

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

/-- The legs of a valid body with denoting parts are listed and its discs carry the words of the body
(`Body.LegsListed`, `BodyDiscWords`): the two hypotheses of `plus_arrOf_eq`. -/
theorem childBodyWords (hh : PieceHyps Cat ws dimE) :
    ∀ b : Body Letter (Section14Composite.Piece P), b.Valid (plusKinds Cat ws) →
      PartsDen Cat ws (b.term (plusKinds Cat ws)) → Body.LegsListed Cat b ∧ BodyDiscWords Cat ws b
  | .nil, _, _ => ⟨trivial, trivial⟩
  | .disc d r, hv, h => by
    obtain ⟨hd,hr⟩ := partsDen_tensor_iff.mp h
    obtain ⟨hl,hw⟩ := childBodyWords hh r hv.2 hr
    refine ⟨hl, fun u v e ps he => ?_, hw⟩
    obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc hh hd hv.1
    have hx := Option.some.inj (he.symm.trans h₀)
    exact ⟨congrArg (fun x => x.1.1) hx, congrArg (fun x => x.1.2.1) hx⟩
  | .leg w r, hv, h => by
    obtain ⟨hd,hr⟩ := partsDen_tensor_iff.mp h
    obtain ⟨hl,hw⟩ := childBodyWords hh r hv hr
    exact ⟨⟨partsDen_ident_iff.mp hd,hl⟩,hw⟩

end BodyData

set_option maxHeartbeats 2000000 in
theorem childRunBodyWords {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 pair lam b) :
    Body.LegsListed 𝐂 b ∧ BodyDiscWords 𝐂 r.program b := by
  obtain ⟨hcl, -, -, -, hinv, hplus, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  let leg := Record.discLeg 𝐂 𝐊 r
  have hleg : LegsRead 𝐂 r.program leg := legsRead_stdLegS _ _
  have hH := Record.discHyps_run H (SymPlGH.Paper.Section14Record.detachedReads X) H.concrete.pieces.scalars
    (fun x' => Record.detachedShapes_run H x') x r hmem leg hleg
  have hΔ := plusRunDisc_at X H h
  have hv := childRunRootValid X H h
  obtain ⟨hd,-⟩ := (nodes_val hH.value hH.noColour (Section14RecordKit.route_rotLaws X Cp.tagPeriod)
    root hroot').1 _ hΔ
  have hm := mem_family_of_mem_discPruned (plusRunLeaf X) (plusRunDisc X H.concrete x) _
    (childRunParent X H x i hi).1
  obtain ⟨hsub,hv'⟩ := Disc.family_sub _ _ hv _ hm
  have hchild := partsDen_at_sub hd hsub
  apply childBodyWords hH.value.pieces b (ChildBody.valid _ hb hv')
  change PartsDen 𝐂 r.program ((𝐋 x)[i].1.term (plusKinds 𝐂 r.program)) at hchild
  cases pair with
  | false =>
    obtain ⟨p, hp⟩ := hb
    rw [hp] at hchild
    cases lam with
    | none => exact hchild
    | some _ => exact (partsDen_comp_iff.mp hchild).2
  | true =>
    obtain ⟨p,L,Y,R,a,hp⟩ := hb
    rw [hp] at hchild
    have hlocal := (partsDen_comp_iff.mp hchild).1
    cases lam with
    | none => exact hlocal
    | some _ => exact (partsDen_comp_iff.mp hlocal).2

set_option maxHeartbeats 2400000 in
/-- Under the usual root expansion equality, the data at every child
exist for every block, even when it is absent from the pruned row table.
This supplies the input hexj of plusC1_inner_hyps at a local tensor. -/
theorem childRunValid {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 pair lam b) (t : PlusClosedText X Cp r)
    (hid : PlusTextTuple X r t → ℕ → Fin (textLabelCount (plusTDatum X 𝐑 𝐞𝐱)))
    (hR : CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (runWs X Cp r)
      (flatten 𝐂 r.program ((plusRunDisc X H.concrete x).term (plusKinds 𝐂 r.program))) =
      some (⟨[], [], t.E⟩, t.ps))
    (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos pair lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ∃ d : PlusDiscAtData X r t, d.Valid hid (e.1, pp, ρ, c) := by
  intro e pp ρ
  have hm := mem_family_of_mem_discPruned (plusRunLeaf X) (plusRunDisc X H.concrete x) _
    (childRunGeometry X H h hi hb j).2.1
  have hsub := (Disc.family_sub _ _ (childRunRootValid X H h) _ hm).1
  exact plusDiscAtData_exists X r t (e.1, pp, ρ, c) hid _ hR hsub


end SymPlGH.Paper.Section14Record
