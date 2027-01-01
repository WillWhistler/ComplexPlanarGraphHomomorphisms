module

public import SymPlGH.Paper.Section14PlusDiscFamilyChildFront

/-! The actual nonzero C1 chain reads only earlier rows. -/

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

local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐌𝐋" => plusMLs X 𝐑 𝐞𝐱
local notation "𝐆" => (plusTDatum X 𝐑 𝐞𝐱).Perms

set_option maxHeartbeats 2500000 in
/-- For a local C1 row the visit premise of SafeC1Facts can use the direct
row-index test. Neither an occurrence nor a lift hypothesis is needed. -/
theorem childRunVisit {x : Input D} {r : Record} {root : ℕ}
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
    plusRunIndex X H.concrete x pp (ρ, c) < i := by
  intro e pp ρ c
  apply (childRunIndex_iff X H h hi hb j c).mpr
  exact safeC1Visit (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱)
    _ _ (childRunParent X H x i hi).2.2 (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]]
    (childRunLocalLines X H h hi hb) Λ' μΛ kk lab v hne j


end SymPlGH.Paper.Section14Record
