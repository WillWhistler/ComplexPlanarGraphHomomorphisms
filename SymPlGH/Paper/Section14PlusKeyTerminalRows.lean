module

public import SymPlGH.Paper.Section14PlusWrapTerminal
public import SymPlGH.Paper.Section14PlusKeyGateRaw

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


local notation "𝐛𝐬" Y:arg tR:arg κ:arg =>
  WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Y tR) κ

set_option maxHeartbeats 2400000 in
/-- The station depends only on the selected right letters. The value supplied
for the inner word affects the maps but does not affect the station. -/
theorem plusWrap_labels_next (κ : 𝐨𝐟) :
    ∀ (Y : Word) (tR : TSel (𝐫𝐝)) (s : 𝐎),
      (∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) → tR.letters = Y.map 𝐟𝐛 →
        threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) s =
          (𝐥𝐢 tR s.1, 𝐬𝐭 tR s.1 s.2)
  | [], [], s, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | y :: ys, ⟨b,j⟩ :: ts, s, hold, he => by
    simp only [TSel.letters, List.map_cons, List.cons.injEq] at he
    obtain ⟨hb,ht⟩ := he
    subst b
    change threadNext (plusWrapLetterNextR X) (𝐛𝐬 ys ts κ)
      (plusWrapLetterNextR X (plusWrapReadB X (𝐥𝐨 y,j.val)
        (WrapEffect.liftB (plusWrapOuter X) (plusWrapSel X ys ts) κ)) s) = _
    rw [plusCrossNext_readB X y (hold y List.mem_cons_self) j]
    exact plusWrap_labels_next κ ys ts _ (fun z hz => hold z (List.mem_cons_of_mem _ hz)) ht

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  [Nonempty (Fin (𝐌).blocks)] {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐋" x:max => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐭" => Term Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞))


set_option maxHeartbeats 2400000 in
theorem plusWrap_labels_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r,root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {p Y : Word} {chi : 𝐭} {d : 𝐃} (hk : ((𝐋 x)[t]).1 = .wrap p Y chi d)
    (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) {tR : TSel (𝐫𝐝)}
    (hR : tR.letters = Y.map 𝐟𝐛) (κ : 𝐨𝐟) :
    threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋 x)[t]).2.2 ∈
      plusRunStations' X H.concrete (plusSeamCands X) x d (((𝐋 x)[t]).2.1 ++ wrapSteps) :=
  plusWrap_terminal_mem X H h ht hk hold hR (plusWrap_labels_next X κ Y tR _ hold hR)

set_option maxHeartbeats 2400000 in
theorem plusWrap_labels_getD {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r,root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {p Y : Word} {chi : 𝐭} {d : 𝐃} (hk : ((𝐋 x)[t]).1 = .wrap p Y chi d)
    (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) {tR : TSel (𝐫𝐝)}
    (hR : tR.letters = Y.map 𝐟𝐛) (κ : 𝐨𝐟) :
    let pp := ((𝐋 x)[t]).2.1 ++ wrapSteps
    let ω := threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋 x)[t]).2.2
    let i := plusRunIndex' X H.concrete (plusSeamCands X) x pp ω
    i < t ∧ ∀ dk, (𝐋 x).getD i dk = (d, pp, ω) :=
  plusWrap_terminal_getD X H h ht hk hold hR (plusWrap_labels_next X κ Y tR _ hold hR)

end SymPlGH.Paper.Section14Record
