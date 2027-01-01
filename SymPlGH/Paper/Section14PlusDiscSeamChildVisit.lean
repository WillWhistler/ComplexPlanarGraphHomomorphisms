module

public import SymPlGH.Paper.Section14PlusDiscRunRoots
public import SymPlGH.Paper.Section14PlusDiscFamilyChildVisit
public import SymPlGH.Paper.Section14PlusSeamRotSafe
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts

/-!
# The children of an entry of Rule 1 at the root with seams (Lemma 14.36, Lemma 14.50)

At the list of the disc segment of the fold at the root with seams (`plusRunList'`), every listed disc has a front of old
letters, the index of a child of a local disc is earlier than its parent exactly when the child is reached at its lift,
a nonzero value of Rule 1 reads only earlier rows (`childRunVisit'`), and the guarded candidate rows give the code of
the child at a reached block (`c1CandRowsP_code'`).
-/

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

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

section Generic

variable (S : Section14Concrete X Cp) (dsc : Input D → 𝐃𝐱)

/-- At any root, a child at a nonempty path is earlier than its parent exactly at its offset and when reached. -/
theorem safeC1Child_iffG {x : Input D} {i : ℕ} (hi : i < (plusRunListG X S dsc x).length)
    {d : 𝐃𝐱} {q : List Step} (hq : q ≠ [])
    (hd : (d, (plusRunListG X S dsc x)[i].2.1 ++ q) ∈ discPrunedFamily (plusRunLeaf X) (dsc x))
    (ω : 𝐎) :
    let p := (plusRunListG X S dsc x)[i].2.1 ++ q
    plusRunIndexG X S dsc x p ω < i ↔
      ω.1 = pathOffset (plusRunStepLiftG X S dsc x) p ∧ (𝐓𝐋𝐔).Reached (𝐌) ω.1 ω.2 := by
  intro p
  rw [← mem_reachedAt]
  refine ⟨fun h => ?_, fun h => plusRunIndexG_child_lt X S dsc hi hq (mem_plusDiscList.mpr ⟨hd, h⟩)⟩
  have hlt : ((plusRunListG X S dsc x).map Prod.snd).idxOf (p, ω) <
      ((plusRunListG X S dsc x).map Prod.snd).length := by
    rw [List.length_map]
    exact h.trans hi
  obtain ⟨⟨δ, pos⟩, hm, e⟩ := List.mem_map.mp (List.idxOf_lt_length_iff.mp hlt)
  change pos = (p, ω) at e
  subst pos
  exact (mem_plusDiscList.mp hm).2

end Generic

local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐀" => Section14Composite.Piece 𝐏
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐅" r:max b:max => (decodeArr 𝐄 (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b) [[]]).2.2
local notation "𝐋" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐑𝐎" x => pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)

local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐌𝐋" => plusMLs X 𝐑 𝐞𝐱
local notation "𝐆" => (plusTDatum X 𝐑 𝐞𝐱).Perms

set_option maxHeartbeats 1800000 in
/-- **Every listed disc at the root with seams has a front of old letters**, at every outcome. -/
theorem childRunFrontOld' {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) :
    ∀ a ∈ (𝐋 x)[i].1.front (plusKinds 𝐂 r.program), a.1 ∈ (𝐂).oldNames := by
  obtain ⟨-, -, -, -, hinv, -, -, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  obtain ⟨Δ', hΔ', -⟩ := discAt'_root_closed H h
  obtain ⟨hH, -, -, -⟩ := p2_run_facts H h (plusRunDisc_at X H h)
  have hS := plusSeamWiresExist X r.program
  have hv := discAt'_valid hH.value hH.noColour hS hroot' hΔ'
  have hf0 := discAt'_front_nil hH.value hH.noColour (route_rotLaws X Cp.tagPeriod) hS hroot' ht' hΔ'
  have hm : (𝐋 x)[i] ∈ plusDiscList (plusRunDisc' X H.concrete (plusSeamCands X) x) (plusRunLeaf X)
      (plusRunStations' X H.concrete (plusSeamCands X) x) := List.getElem_mem hi
  rw [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hΔ'] at hm
  refine (partsAt'_plusDiscList_old 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X)
    (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X)) hinv.typed hroot' hΔ' hv ?_ hm).1
  intro a ha
  rw [hf0] at ha
  exact absurd ha List.not_mem_nil

set_option maxHeartbeats 1000000 in
theorem childRunFrontLines' {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) :
    ∀ a ∈ ((𝐋 x)[i].1.front (plusKinds 𝐂 r.program)).map 𝐥𝐨,
      ∀ g, (𝐌).isLine ((𝐓𝐋𝐔).lo g a) := by
  intro a ha g
  exact SymPlGH.Paper.MovingNames.plusLifted_isLine_old X 𝐑 𝐞𝐱 g a
    (plus_front_numbered X 𝐑 𝐞𝐱 𝐂 (fun _ h => h) (childRunFrontOld' X H h hi) a ha)

set_option maxHeartbeats 1000000 in
theorem childRunLocalLines' {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)} (hb : ChildBody (𝐋 x)[i].1 false lam b) :
    ∀ a ∈ (decodeArr 𝐄 (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]]).2.1, ∀ g, (𝐌).isLine ((𝐓𝐋𝐔).lo g a) := by
  obtain ⟨p, he⟩ := hb
  have hf := childRunFrontLines' X H h hi
  rw [he] at hf
  erw [childArr_front 𝐂 r.program 𝐥𝐨 𝐄 b]
  exact hf

set_option maxHeartbeats 1500000 in
/-- At the root with seams the only test on a child of a listed disc is reach at its lift in the arrangement. -/
theorem childRunIndex_iff' {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 pair lam b) (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let q := childArmPos pair lam.isSome e.2
    let pp := (𝐋 x)[i].2.1 ++ q
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    plusRunIndex' X H.concrete (plusSeamCands X) x pp (ρ, c) < i ↔ (𝐓𝐋𝐔).Reached (𝐌) ρ c := by
  intro e q pp ρ
  obtain ⟨hn, hm, hoff⟩ := childRunGeometryG X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) h
    (plusRunDisc'_valid X H h) hi hb j
  exact (safeC1Child_iffG X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) hi hn hm (ρ, c)).trans
    ⟨fun h' => h'.2, fun hr => ⟨hoff, hr⟩⟩

set_option maxHeartbeats 2500000 in
/-- **A nonzero value of Rule 1 at the root with seams reads only earlier rows**: for a local disc of the list at the
root with seams, a nonzero value of Rule 1 puts the row of every child, at the station of its hole, before the entry. -/
theorem childRunVisit' {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 false lam b)
    {u : List (Fin (𝐔).letters)}
    (Λ' : Expr 𝐄 u (decodeArr 𝐄 (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]]).1)
    (μΛ : Expr.Labels (𝐆) (𝐫𝐝) Λ') (kk : 𝐆) (lab : (𝐅 r b).Local (𝐫𝐝) (𝐆))
    (v : Fin (𝐅 r b).holes → (𝐌).PRow)
    (hne : rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱)
      (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 Λ' μΛ kk (𝐅 r b) lab v ≠ 0)
    (j : Fin (𝐅 r b).holes) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    let c := c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]] lab j
    plusRunIndex' X H.concrete (plusSeamCands X) x pp (ρ, c) < i := by
  intro e pp ρ c
  apply (childRunIndex_iff' X H h hi hb j c).mpr
  exact safeC1Visit (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱)
    _ _ (childRunParentG X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) x i hi).2.2
    (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]]
    (childRunLocalLines' X H h hi hb) Λ' μΛ kk lab v hne j

open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)

local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)
local notation "𝐚" r:max b:max => arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b

section Cand

variable {N Dn : ℕ} {eA : BitEncoding (ArrBItems (𝐔).letters N Dn)}
    (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (aP : Program 𝐈𝐧 (ArrBItems (𝐔).letters N Dn) 𝐈𝐧𝐁 eA)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (he : ep.run x = (𝐋 x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚 r b))
    (hb : ArrCode.Bnd Dn N (𝐚 r b, [[]]))

set_option maxHeartbeats 1800000
include h he hδ ha hb

/-- The exact candidate row lookup of an entry of Rule 1 at the root with seams, including the unsuccessful index at an
absent station. -/
theorem c1CandRowP_slot' (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ((c1CandRowP ep aP).run (𝐲 x i hi))[j.val * (𝐌).blocks + c.val]? =
      some (plusRunIndex' X H.concrete (plusSeamCands X) x pp (ρ, c)) :=
  c1CandRowP_slotG X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X))
    (plusRunWrapKeys' X H.concrete (plusSeamCands X)) ep aP h (plusRunDisc'_valid X H h) he hi hδ ha hb j c

/-- **The code at a block of a child in the guarded rows at the root with seams** is the code of the row of the child,
when that row is earlier than the entry. -/
theorem c1CandRowsP_code_lt' (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
    (hlt : plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
      ((bodyDiscPaths b).getD j.val (.bend [], [])).2) (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j, c) < i)
    {r' : ℕ} (v : Fin r') {α : Type} (code : ℕ → α) (dflt : α) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ((((safeC1RowsP c1CandParentP (c1CandRowsP ep aP r')).run (𝐲 x i hi)).getD v.val []).map
      code).getD (j.val * (𝐌).blocks + c.val) dflt =
        code (plusRunIndex' X H.concrete (plusSeamCands X) x pp (ρ,c)) := by
  intro e pp ρ
  rw [c1CandRowsP_safe]
  exact safeC1Row_code (c1CandRowP_slot' X H ep aP h he hi hδ ha hb j c) hlt code dflt

/-- **Reading the code at a reached block in the guarded rows at the root with seams returns the child's code.** -/
theorem c1CandRowsP_code' (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
    (hr : (𝐓𝐋𝐔).Reached (𝐌) (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j) c)
    {r' : ℕ} (v : Fin r') {α : Type} (code : ℕ → α) (dflt : α) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ((((safeC1RowsP c1CandParentP (c1CandRowsP ep aP r')).run (𝐲 x i hi)).getD v.val []).map
      code).getD (j.val * (𝐌).blocks + c.val) dflt =
        code (plusRunIndex' X H.concrete (plusSeamCands X) x pp (ρ,c)) := by
  have hbody : ChildBody (𝐋 x)[i].1 false lam b := ⟨p,hδ⟩
  exact c1CandRowsP_code_lt' X H ep aP h he hi hδ ha hb j c ((childRunIndex_iff' X H h hi hbody j c).mpr hr) v code dflt

/-- The raw direction index of an entry of Rule 1 at the root with seams, including unreached blocks. -/
theorem c1CandDirP_run' (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
    {r' : ℕ} (κ : Fin r') (baseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    (rawC1DirP (𝐌).blocks r' baseP (c1CandRowP ep aP) c1CandParentP).run
      ((j.val, c.val, κ.val), 𝐲 x i hi) =
        plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndex' X H.concrete (plusSeamCands X) x pp (ρ,c)) κ := by
  intro e pp ρ
  exact rawC1DirP_run _ _ _ _ _ _ _ _ _ (c1CandRowP_slot' X H ep aP h he hi hδ ha hb j c)

end Cand

end SymPlGH.Paper.Section14Record
