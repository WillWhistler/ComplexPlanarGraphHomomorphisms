module

public import SymPlGH.Paper.Section14PlusDiscFamilyCandEntry
public import SymPlGH.Paper.Section14PlusDiscFamilyChildRun

/-! The candidate at slot j·blocks+b for a local disc on an actual run (Lemma 14.36). -/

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


open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)

local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntry X H.concrete x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)
local notation "𝐚" r:max b:max => arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b

variable {N Dn : ℕ} {eA : BitEncoding (ArrBItems (𝐔).letters N Dn)}
    (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (aP : Program 𝐈𝐧 (ArrBItems (𝐔).letters N Dn) 𝐈𝐧𝐁 eA)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (he : ep.run x = (𝐋 x).map (plusRunEntry X H.concrete x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚 r b))
    (hb : ArrCode.Bnd Dn N (𝐚 r b, [[]]))

set_option maxHeartbeats 1800000
include h he hδ ha hb

/-- The exact row lookup, including the unsuccessful index at an absent station.
Neither the program nor this equality requires the child to be reached. -/
theorem c1CandRowP_slot (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ((c1CandRowP ep aP).run (𝐲 x i hi))[j.val * (𝐌).blocks + c.val]? =
      some (plusRunIndex X H.concrete x pp (ρ, c)) := by
  intro e pp ρ
  let y := 𝐲 x i hi
  have hentry : (c1CandEntryP (eI := InputBits D) (P := 𝐏) (Ω := 𝐎)).run y =
      discEntryOf (plusRunWrapKeys X H.concrete x) (.local p lam b, (𝐋 x)[i].2.1) := by
    change discEntryOf (plusRunWrapKeys X H.concrete x) ((𝐋 x)[i].1, (𝐋 x)[i].2.1) = _
    rw [hδ]
  have hpath : ((rawC1PathsP c1CandEntryP aP).run y)[j.val]? = some pp :=
    rawC1PathsP_slot _ aP y _ p lam b _ hentry 𝐂 r.program 𝐥𝐨 𝐄 ha hb.1.2 hb.1.1 j
  have hbody : ChildBody (𝐋 x)[i].1 false lam b := ⟨p,hδ⟩
  have hoff := (childRunGeometry X H h hi hbody j).2.2
  exact rawC1RowP_plus_slot X H.concrete (inProgram ep) (rawC1PathsP c1CandEntryP aP)
    y x he hpath (ρ,c) hoff

/-- Reading the code at a reached block in the guarded rows returns the child's code. -/
theorem c1CandRowsP_code (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
    (hr : (𝐓𝐋𝐔).Reached (𝐌) (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j) c)
    {r' : ℕ} (v : Fin r') {α : Type} (code : ℕ → α) (dflt : α) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ((((safeC1RowsP c1CandParentP (c1CandRowsP ep aP r')).run (𝐲 x i hi)).getD v.val []).map
      code).getD (j.val * (𝐌).blocks + c.val) dflt = code (plusRunIndex X H.concrete x pp (ρ,c)) := by
  intro e pp ρ
  rw [c1CandRowsP_safe]
  have hbody : ChildBody (𝐋 x)[i].1 false lam b := ⟨p,hδ⟩
  exact safeC1Row_code (c1CandRowP_slot X H ep aP h he hi hδ ha hb j c)
    ((childRunIndex_iff X H h hi hbody j c).mpr hr) code dflt

/-- For the symbolic piece table retain the raw direction index, including
unreached blocks, so that the cutoff rejects the entire piece. -/
theorem c1CandDirP_run (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
    {r' : ℕ} (κ : Fin r') (baseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    (rawC1DirP (𝐌).blocks r' baseP (c1CandRowP ep aP) c1CandParentP).run
      ((j.val, c.val, κ.val), 𝐲 x i hi) =
        plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndex X H.concrete x pp (ρ,c)) κ := by
  intro e pp ρ
  exact rawC1DirP_run _ _ _ _ _ _ _ _ _ (c1CandRowP_slot X H ep aP h he hi hδ ha hb j c)


omit h he in
theorem c1CandRowP_length :
    ((c1CandRowP ep aP).run (𝐲 x i hi)).length = (𝐅 r b).holes * (𝐌).blocks := by
  let y := 𝐲 x i hi
  have hentry : (c1CandEntryP (eI := InputBits D) (P := 𝐏) (Ω := 𝐎)).run y =
      discEntryOf (plusRunWrapKeys X H.concrete x) (.local p lam b, (𝐋 x)[i].2.1) := by
    change discEntryOf (plusRunWrapKeys X H.concrete x) ((𝐋 x)[i].1, (𝐋 x)[i].2.1) = _
    rw [hδ]
  unfold c1CandRowP
  rw [rawC1RowP_run, rawC1Row_length,
    rawC1PathsP_local _ aP y _ p lam b _ hentry _ ha hb.1.2 hb.1.1,
    List.length_map]
  exact congrArg (fun m => m * (𝐌).blocks) (childArmPaths_length 𝐄 (𝐚 r b) [[]])



end SymPlGH.Paper.Section14Record
