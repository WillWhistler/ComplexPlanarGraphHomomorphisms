module

public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnC1
public import SymPlGH.Paper.Section14PlusDiscFamilyStartOn
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRotFacts
public import SymPlGH.Paper.Section14PlusNarrowRun
public import SymPlGH.Paper.Section14DiscP2Run

/-! Extra cup carriers at an actual C1 row of the disc with seams. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 4800000

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐒" => (plusRD X 𝐑 𝐞𝐱).signature
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐖" => runWs X Cp r
local notation "𝐊" => plusKinds 𝐂 r.program
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐜" => 𝐟𝐥 (Disc.term 𝐊 tD.Δ)
local notation "𝐖𝐜" => wordCoords 𝐖 𝐗 (plusWp X 𝐑 𝐞𝐱 𝐖) 𝐜
local notation "𝐂𝐪" => plusColourCoords X 𝐑 𝐞𝐱 𝐂 r.program 𝐖 𝐜
local notation "𝐓" => turnLetters 𝐗 𝐖 𝐜𝐮 plusTabTurns 𝐜 0 0
local notation "𝐛" => compressedBase 𝐜 (p ++ [.compL]) 0

/-- The seam root inherits validity and its written-out term has the starts and shapes of its parts. -/
theorem c1HidTurns_root_facts {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) :
    tD.Δ.Valid 𝐊 ∧ StartBlocks 𝐂 r.program 𝐜 ∧
      Section14Composite.AtomShapes 𝐂 r.program (Disc.term 𝐊 tD.Δ) := by
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hd, hf⟩ := discAt'_starts_shapes 𝐂 (recordKit X Cp.tagPeriod) r (plusSeamCands X) hS hΔ
  refine ⟨?_, hf (p2_run_shapes H h hd)⟩
  obtain ⟨Δ₀, hd₀, hs⟩ := discAt'_exists hS hΔ
  exact SeamRel.valid hs (p2_run_facts H h hd₀).2.2.2.1.valid

/-- At an actual local entry only separately juxtaposed cups have hidden coordinates.
The corresponding leaf is known, and its port zero is the unique carrier. -/
theorem c1HidTurns_on_cup {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {t : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some t) b, p) ∈ tD.Δ.family)
    {m : ℕ} (hm : m ∈ c1HidTurns 𝐖𝐜 𝐂𝐪 (offAt tD.E p) (arityC 𝐖 𝐗 (𝐟𝐥 t))) :
    ∃ X' j a o', ((𝐊).cup X', o') ∈ atomsAt 𝐂 r.program t 𝐛 ∧ X'[j]? = some a ∧
      a ∈ 𝐂.letters ∧ 𝐂.isColour a = false ∧
      (o' + 2*j, CExpr.cup (𝐂.leafAddr r.program a, false)) ∈ leavesFrom 𝐜 0 ∧
      ((o' + 2*j, 0), m) ∈ 𝐓 ∧ (∀ y, (y, m) ∈ 𝐓 → y = (o' + 2*j, 0)) ∧
      ∃ hml : m < (𝐖𝐜).length, (𝐖𝐜).idxOf (𝐖𝐜)[m] = m := by
  obtain ⟨hdv, hs, ha⟩ := c1HidTurns_root_facts X H h tD hΔ
  have he := tD.hE
  have hX := startBlocks_colTablesAt 𝐂 r.program hs 0
  obtain ⟨hsub, hv⟩ := Disc.family_sub _ _ hdv _ hfam
  have ht : InPort 𝐊 t := hv.2.1
  have hshape : Section14Composite.AtomShapes 𝐂 r.program t := by
    rw [atomShapes_iff] at ha ⊢
    exact ⟨fun a hm => ha.1 a (Term.sub_parts _ _ _ hsub a (by simp [Disc.term, Term.parts, hm])),
      fun w hw => ha.2 w (Term.sub_idents _ _ _ hsub w (by simp [Disc.term, Term.idents, hw]))⟩
  have hp : compressedSub 𝐜 p = some (.comp (𝐟𝐥 t) (𝐟𝐥 (Body.term 𝐊 b))) := compressedSub_flatten hsub
  obtain ⟨X', j, a, o', hA, hj, hal, hc, hl, hr⟩ := c1HidTurns_inPort X 𝐑 𝐞𝐱
    (r := r) (Cat := 𝐂) (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) hX ht hshape hp he hm
  have hml : m < (𝐖𝐜).length := List.mem_range.mp (List.mem_filter.mp hm).1
  have hn : (𝐖𝐜).Nodup := nodup_wordCoords 𝐗 𝐖 (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup 𝐗 _ 𝐖 g) 𝐜 he
  refine ⟨X', j, a, o', hA, hj, hal, hc, hl, hr, ?_, hml, hn.idxOf_getElem m hml⟩
  intro y hy
  change ((o' + 2*j, 0), m) ∈ 𝐓 at hr
  rw [(turnLetters_carriers 𝐜 0 0 he).1] at hr hy
  exact cupPos_carrier_unique hr hy


end SymPlGH.Paper.Section14Record
