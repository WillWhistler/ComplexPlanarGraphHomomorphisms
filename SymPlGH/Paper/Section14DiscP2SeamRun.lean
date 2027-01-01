module

public import SymPlGH.Paper.Section14DiscP2Live
public import SymPlGH.Paper.Section14DiscP2Seam
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRotFacts
public import SymPlGH.Paper.Section14PlusSeamWiresExist

/-!
# Every turn off the colour wires is linked to a variable, along the disc with the seams (Section 14.10, Lemma 14.55)

At the closed record `r` of the outcome of the run of Lemma 14.23 at the matrix of the datum, read with the legs of
the discs (`Record.discLeg`), let `Δ'` be the disc of the root with the seams of the maps of the rotated forms
(`Record.discAt'`, the wires of the seams among `plusSeamCands`). Its expansion is built from blocks with their starts
and its parts have their shapes, as those of the disc `Δ` of the root (`discAt'_starts_shapes`), so every turn letter of
the expansion along `Δ'` off the colour wires is linked to a variable (`p2_run'`), and at every such turn the turn of
`plusDiscTurns` is the live turn (`plusDiscTurns_live_run'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐞𝐱)
/-- The program of the expansion of the record. -/
local notation "𝐰𝐬" => 𝐂.plusProgram r.program
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X 𝐑 𝐞𝐱) (le_refl _) E
  (CExpr.selectOf (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE) j) → Fin (plusTDatum X 𝐑 𝐞𝐱).slotWidth

/-- The expansion along the disc with the seams of the root. -/
local notation "𝐜𝐜'" => (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ') :)
local notation "𝐰𝐜'" => wordCoords 𝐰𝐬 (plusX X 𝐑 𝐞𝐱) (plusWp X 𝐑 𝐞𝐱 𝐰𝐬) 𝐜𝐜'

/-- **Every turn letter of the expansion along the disc with the seams of the root off the colour wires is linked to a
variable** (Lemma 14.55) at the closed record of an outcome of the run, read with the legs of its discs, where the
expansion along the disc with the seams is closed (`hE`). -/
theorem p2_run' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ'}
    (hΔ' : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r root = some Δ')
    {E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 𝐜𝐜' = some (⟨[], [], E⟩, ps))
    (letterCup : ∀ a : Letter, OExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature []
      [(plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a,
        (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter a)]) :
    ∀ x₁ k, (x₁, k) ∈ turnLetters (plusDataKit X (routeBlocks X) (routeBanks X)).X 𝐰𝐬 letterCup plusTabTurns
        𝐜𝐜' 0 0 →
      ¬ ColourTurnC 𝐂 r.program 𝐜𝐜' x₁ → VarLinked 𝐰𝐬 𝐜𝐜' x₁ := by
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hd, lift⟩ := discAt'_starts_shapes 𝐂 𝐊 r (plusSeamCands X) hS hΔ'
  obtain ⟨hD, hA⟩ := lift (p2_run_shapes H h hd)
  obtain ⟨hH, hroot, hlt, -, hW⟩ := p2_run_facts H h hd
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hx := startBlocks_colTablesAt 𝐂 r.program hD
  have hs : SlotsOK 𝐂 r.program (leavesFrom 𝐜𝐜' 0) 𝐜𝐜' 0 [] [] :=
    blocks_slotsOK hinj hl (leavesFrom_nodup _ 0)
      (fun c o U V hB hsub ht => wrapOcc_slotsOK hinj hl (leavesFrom_nodup _ 0) c o U V hB hsub ht)
      (startBlocks_blocksOf 𝐂 r.program hD) 0 (fun e he => he) (hx 0) ⟨E, ps, hE⟩
  have hcol := colour_runJoins hs
  exact p2_of_record' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r hH.value hH.noColour (route_rotLaws X Cp.tagPeriod)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hH.covered hW hinj hl hS hroot hlt hΔ' hE
    hD hA (fun a o x₀ ha hsa hg => localPiece_clear hinj x₀ hcol ha hsa hg)
    (fun a o ha hsa => localPiece_turnColour hinj (hx 0) ha hsa) letterCup

/-- **The turns of the root named by the chains are the live turns at every turn off the colour wires, along the disc
with the seams** (Lemma 14.55 (b)), at the closed record of an outcome of the run, read with the legs of its discs: at
every turn coordinate carried by a turn letter of the expansion along the disc with the seams of the root off the
colour wires, on `Inv`, every turn tuple of one turn per turn coordinate that is strand-compatible at the root lift with
the codes of the tuple reads the turn of `plusDiscTurns`. -/
theorem plusDiscTurns_live_run' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ'}
    (hΔ' : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r root = some Δ')
    {E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 𝐜𝐜' = some (⟨[], [], E⟩, ps))
    (carries : Fin (plusRD X 𝐑 𝐞𝐱).signature.coupons → Bool)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE words z)
    (t : List (Fin 𝐝)) (ht : t.length = (𝐰𝐜').length)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐞𝐱) (inPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬)
      (outPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐞𝐱) carries
      (plusTabC X 𝐑 𝐞𝐱 𝐰𝐬) (plusTabF X 𝐑 𝐞𝐱 𝐰𝐬) 1 𝐜𝐜' (List.ofFn (plusCodes 𝐰𝐬 hE z)) t [])
    {x₁ : ℕ × ℕ} {m : ℕ} (hx : (x₁, m) ∈ turnLetters (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (𝐜𝐮) plusTabTurns 𝐜𝐜' 0 0)
    (hnc : ¬ ColourTurnC 𝐂 r.program 𝐜𝐜' x₁) :
    t[m]? = (plusDiscTurns 𝐰𝐬 hE z)[m]? :=
  plusDiscTurns_live_of_linked carries hz t ht hc hx (p2_run' H h hΔ' hE (𝐜𝐮) x₁ m hx hnc)

end Run

end SymPlGH.Paper.Section14Record
