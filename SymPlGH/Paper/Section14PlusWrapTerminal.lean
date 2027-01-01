module

public import SymPlGH.Paper.Section14PlusWrapFamilyOffset
public import SymPlGH.Paper.Section14PlusWrapFamilyInner
public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkTransLine

/-!
# Lookup of the wrapped disc at the terminal station

Each right letter of a wrap by old letters is a line, so its matching takes a reached
block to a reached block. The lift of the resulting station is the offset at the wrapped
disc. The exact pair is therefore a row, for both bands and crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞" => concExtra X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞)

local notation "𝐌" => plusML X 𝐑 𝐞
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (𝐌).blocks
local notation "𝐨𝐟" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X 𝐑 𝐞
local notation "𝐟𝐛" => fun y => 𝐥𝐨 (dualLetter y)
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐥𝐢" => bandInLift 𝐓𝐋𝐔 𝐫𝐝
local notation "𝐬𝐭" => bandInStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (M := 𝐌)

set_option maxHeartbeats 2000000 in
theorem plusWrap_band_terminal :
    ∀ (Y : Word) (tR : TSel (𝐫𝐝)) (ρ : 𝐨𝐟) (c : Fin (𝐌).blocks),
      (∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) →
      tR.letters = Y.map 𝐟𝐛 → (𝐓𝐋𝐔).Reached 𝐌 ρ c →
      𝐥𝐢 tR ρ = wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐨) * ρ ∧
        (𝐓𝐋𝐔).Reached 𝐌 (𝐥𝐢 tR ρ) (𝐬𝐭 tR ρ c)
  | [], [], ρ, c, _, _, hr => ⟨by simp only [List.map_nil, wordPerm_nil, one_mul, bandInLift], hr⟩
  | [], _ :: _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h
  | y :: ys, ⟨b,j⟩ :: ts, ρ, c, hold, he, hr => by
    simp only [TSel.letters, List.map_cons, List.cons.injEq] at he
    obtain ⟨hb,ht⟩ := he
    subst b
    let a := 𝐥𝐨 (dualLetter y)
    let l := leftLift (𝐓𝐋𝐔).σ [a] ρ
    have hl : (𝐌).isLine ((𝐓𝐋𝐔).lo l a) :=
      plusML_isLine_old X 𝐑 𝐞 (dualLetter y) (hold y List.mem_cons_self) l
    obtain ⟨d,hd⟩ := leftOf_lines_total (plusML_row X 𝐑 𝐞) [wrapSlot 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 l a j]
      (fun z hz => by rw [List.mem_singleton] at hz; subst z; exact hl) c
    have hnext : (𝐓𝐋𝐔).Reached 𝐌 l d := by
      refine LiftedLetters.Reached.step (T := 𝐓𝐋𝐔) (c := c) a (finCongr ((𝐡𝐫) l a).symm j) hl ?_ hd
      simpa only [l, leftLift, wordPerm, one_mul, mul_inv_cancel_left] using hr
    obtain ⟨h1,h2⟩ := plusWrap_band_terminal ys ts l d (fun z hz => hold z (List.mem_cons_of_mem _ hz)) ht hnext
    rw [bandInLift, bandInStation]
    have hh : bandNextStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (M := 𝐌) ρ ⟨a,j⟩ c = d := by
      change ((𝐌).leftOf [wrapSlot 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 l a j] c).getD c = d
      rw [hd]; rfl
    rw [hh]
    refine ⟨?_,h2⟩
    change 𝐥𝐢 ts l = _
    rw [h1]
    simp only [l, a, List.map_cons, wordPerm_cons, leftLift, wordPerm_nil, one_mul,
      plusWord_hmate X 𝐑 𝐞, inv_inv, mul_assoc]

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  [Nonempty (Fin (𝐌).blocks)] {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐋" x:max => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐭" => Term Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞))

set_option maxHeartbeats 4000000 in
theorem plusWrap_terminal_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r,root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {p Y : Word} {chi : 𝐭} {d : 𝐃} (hk : ((𝐋 x)[t]).1 = .wrap p Y chi d)
    (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) {tR : TSel (𝐫𝐝)}
    (hR : tR.letters = Y.map 𝐟𝐛) {ω : 𝐎}
    (hω : ω = (𝐥𝐢 tR ((𝐋 x)[t]).2.2.1, 𝐬𝐭 tR ((𝐋 x)[t]).2.2.1 ((𝐋 x)[t]).2.2.2)) :
    ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d (((𝐋 x)[t]).2.1 ++ wrapSteps) := by
  obtain ⟨hl,hr⟩ := plusWrap_band_terminal X Y tR _ _ hold hR (plusRunList'_reached X H.concrete ht)
  subst ω
  show _ ∈ reachedAt _ _ (pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)
    (((𝐋 x)[t]).2.1 ++ wrapSteps))
  rw [plusWrap_innerOffset X H.concrete h ht hk]
  exact (mem_reachedAt _ _).mpr ⟨hl, hr⟩

set_option maxHeartbeats 4000000 in
theorem plusWrap_terminal_getD {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r,root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {p Y : Word} {chi : 𝐭} {d : 𝐃} (hk : ((𝐋 x)[t]).1 = .wrap p Y chi d)
    (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) {tR : TSel (𝐫𝐝)}
    (hR : tR.letters = Y.map 𝐟𝐛) {ω : 𝐎}
    (hω : ω = (𝐥𝐢 tR ((𝐋 x)[t]).2.2.1, 𝐬𝐭 tR ((𝐋 x)[t]).2.2.1 ((𝐋 x)[t]).2.2.2)) :
    let pp := ((𝐋 x)[t]).2.1 ++ wrapSteps
    let i := plusRunIndex' X H.concrete (plusSeamCands X) x pp ω
    i < t ∧ ∀ dk, (𝐋 x).getD i dk = (d, pp, ω) := by
  have hm := plusWrap_terminal_mem X H h ht hk hold hR hω
  obtain ⟨hi, hi'⟩ := plusWrap_inner_get' X H x ht hk hm
  refine ⟨plusWrap_inner_lt' X H x ht hk hm, fun dk => ?_⟩
  rw [List.getD_eq_getElem _ _ hi, hi']


end SymPlGH.Paper.Section14Record
