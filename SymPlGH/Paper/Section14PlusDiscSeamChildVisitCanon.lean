module

public import SymPlGH.Paper.Section14PlusDiscSeamChildVisit
public import SymPlGH.Paper.Section14PlusC1EntryRunCanon

/-!
# The code of a child in the guarded rows at the root with seams, at the shortened arrangement code (Lemma 14.50, in the proof of Lemma 14.36)

At the root with seams, with the arrangement code of the body of an entry of Rule 1 printed with its fronts shortened
(`arrCanon`), the guarded candidate rows give the code of the row of a child when that row is earlier than the entry
(`c1CandRowsP_code_ltC'`).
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

open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐀" => Section14Composite.Piece 𝐏
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐅" r:max b:max => (decodeArr 𝐄 (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b) [[]]).2.2
local notation "𝐋" x => plusRunList' X H.concrete (plusSeamCands X) x

local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)
local notation "𝐚𝐜" r:max b:max => arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b, [[]])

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
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚𝐜 r b).1)
    (hb : ArrCode.Bnd Dn N (𝐚𝐜 r b))

set_option maxHeartbeats 1800000
include h he hδ ha hb

/-- **The code at a block of a child in the guarded rows at the root with seams**, with the arrangement code printed
with its fronts shortened, is the code of the row of the child, when that row is earlier than the entry. -/
theorem c1CandRowsP_code_ltC' (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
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
  exact safeC1Row_code (c1CandRowP_slotGC X ep H.concrete (plusRunDisc' X H.concrete (plusSeamCands X))
    (plusRunWrapKeys' X H.concrete (plusSeamCands X)) aP h (plusRunDisc'_valid X H h) he hi hδ ha hb j c) hlt code dflt

end Cand

end SymPlGH.Paper.Section14Record
