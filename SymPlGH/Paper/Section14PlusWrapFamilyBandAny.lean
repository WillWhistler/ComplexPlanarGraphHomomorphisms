module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandOwn
public import SymPlGH.Paper.Section14PlusWrapFamilyBandCross

/-!
# Lemma 14.36: the numbers of the key of a wrap by a band at any cup of the compressed text

The occurrence `o` of the node `Y_n` of the key of a wrap by a band stands in the port of a cup `(Q, b)` of the
compressed text at the position `p'`, at its offset: the letters of `Y_n` on the side of the occurrence are those of
the port word of the cup from the offset on (`plusBandAny_block`, from `occAt_of_mem_path` and `occAt_cup_getElem?`).
So the readers of the duals of the letters of the band in the read cup are turns carried by the letters of the
occurrence (`plusBandAny_hcar_false`, `plusBandAny_hcar_true`), reading the duals at the lifts past the duals of the
letters up to each from the lift `𝐫𝐨` past the duals of the letters of the port before the occurrence
(`plusBandAny_kind`, `plusBandAny_kind_true`), and the numbers of the selected word of `Y_n` with the names of `o` are
the numbers prescribed at those readers (`plusBandAny_pos_false`, `plusBandAny_pos_true`). This covers every source
of the keys: the own cups (the whole port, offset `0`) and the blocks of the cut strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false


/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The slot width of the expansion. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slot of a fixed slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The operation of the datum. -/
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The Mal'tsev property of the operation. -/
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The operation preserves the family. -/
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The bijections of the strings. -/
local notation "𝐆" => plusG X 𝐡𝐦 𝐡𝐟
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
/-- The list of a bijection of the strings. -/
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
/-- The summands: pairs of a lift and a block. -/
local notation "𝛀" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The visible classes, and none. -/
local notation "𝐊𝐜" => Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes)
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The letters of the names. -/
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
/-- The chosen block. -/
local notation "𝐜₀" => Classical.arbitrary (Fin (plusML X (routeTyping X) (concExtra X)).blocks)
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The letters of the nodes are line letters. -/
local notation "𝐡𝐱" => plusLineLetterOf_isLine X S (plusOldLetter X) (plusOldLetter_isLine X)

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul

local notation "𝐅𝐭" => plusFAt X S Cp₀ finite hcoupon words input (some ⟨r, t⟩)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐊𝐩" => plusKinds (concreteCat X) (Record.program r)
local notation "𝐰𝐫" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The lists of the leaves read in the bijections of the strings. -/
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)
/-- The names of the leaves. -/
local notation "𝐧𝐮" => plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))
/-- The right front of a wrap by the band `Xs` read off the front numbers. -/
local notation "𝐭𝐅" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusFrontVarNums X r t (plusRouteHid X r t) fv z (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - m)))

/-- The right front of a wrap by the band `Xs` read off the numbers prescribed at the coordinates `Cf`. -/
local notation "𝐭𝐂" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))

local notation "𝐇𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)

/-- The port word of the cup. -/
local notation "𝐰𝐪" => portWordAt (𝐰) q
/-- The occurrence of `D⁺` of the key. -/
local notation "𝐁" => Record.occOf 𝐂 𝐊 r o
/-- The string of the key: the port word of its node on the side of its occurrence. -/
local notation "𝐗𝐨" => portWordAt (𝐰𝐫) (Yn, (Record.occOf 𝐂 𝐊 r o).rev)
/-- The offset of the occurrence in the port of the cup. -/
local notation "𝐟𝐨" => (Record.occOf 𝐂 𝐊 r o).off
/-- The coordinates of the readers of the duals of the letters of the band in the read cup. -/
local notation "𝐂𝐨" => fun m => offAt t.E p' + (3 * (2 * (portWordAt (𝐰) q).length - 1 -
  ((Record.occOf 𝐂 𝐊 r o).off + m)) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) q))))
/-- The lift past the duals of the letters of the port of the cup before the occurrence. -/
local notation "𝐫𝐨" => leftLift (𝐓𝐋𝐔).σ ((((portWordAt (𝐰) q) ++ WordNode.dualWord (portWordAt (𝐰) q)).map (𝐥)).drop
  (2 * (portWordAt (𝐰) q).length - (Record.occOf 𝐂 𝐊 r o).off)) ρc
/-- The right front of the wrap read off the numbers prescribed at those readers. -/
local notation "𝐭𝐎" => frontOfNums ((𝐗𝐨).map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z ((𝐂𝐨) m))

set_option maxHeartbeats 6000000

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- **The occurrence of the key of a block of a cut string at a cup of the compressed text**, in a closed record of
the run (`wrapBlock_occ`). -/
theorem plusBandAny_block {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {p' : List Step}
    {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (ho : o ∈ (𝐃𝐠).path Yn) (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0) :
    (Record.occOf 𝐂 𝐊 r o).port = 0 ∧ 𝐟𝐨 + (𝐗𝐨).length ≤ (𝐰𝐪).length ∧
      ∀ m < (𝐗𝐨).length, (𝐰𝐪)[𝐟𝐨 + m]? = (𝐗𝐨)[m]? := by
  obtain ⟨hc, -, -, -, hri, hpl, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hs : SitsAt (𝐂) r.program (𝐜𝐭) (𝐜𝐭) 0 := subAt_self _
  have he : ((Record.occOf 𝐂 𝐊 r o).leaf, CExpr.cup q) ∈ leavesFrom (𝐜𝐭) 0 := by
    rw [hleaf]
    exact (hs.of_compressedSub hp').2.1 _ (List.mem_singleton_self _)
  have hB := occAt_of_mem_path htr hpl.covered hc hpl.runs hflat ho
  have hcupT := Record.bend_tagged htr hpl.covered (Or.inl rfl) he
  obtain ⟨hport, hbd, hlet⟩ := occAt_cup_getElem? hB hcupT
  have hlen := portWordAt_length_word (𝐰𝐫) (Yn, (Record.occOf 𝐂 𝐊 r o).rev)
  exact ⟨hport, by rw [hlen]; exact hbd, fun m hm => hlet m (by rw [hlen] at hm; exact hm)⟩

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The turns of the readers of the duals of the letters of a block**: at the cup `(Y_i, b)` at the position `p'`
of the compressed text, standing at the leaf `o`, the reader of the dual of the letter `m` of the block `k` of a cut,
at the offset `𝐟𝐨` of the port of the cup, is a turn carried by the letter `𝐟𝐨 + m` of the leaf of the cup. -/
theorem plusBandAny_car {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step}
    {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (ho : o ∈ (𝐃𝐠).path Yn) (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0) :
    ∀ m < (𝐗𝐨).length, ∃ n, ∃ hn : n < (𝐰𝐜).length, (𝐂𝐨) m = (𝐰𝐜)[n] ∧ ((compressedBase (𝐜𝐭) p' 0, 𝐟𝐨 + m), n) ∈ (𝐓𝐬) := by
  intro m hm
  by_cases hne : 𝐗𝐨 = []
  · exact absurd hm (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨-, hbound, -⟩ := plusBandAny_block X S h hp' ho hleaf
  have hN : 𝐟𝐨 + m < (𝐰𝐪).length := by omega
  obtain ⟨h1, h2⟩ := compressedSub_cup_at (X := 𝐗) (ws := 𝐰) (𝐇𝐝) plusTabTurns hp' t.hE
    (2 * (𝐰𝐪).length - 1 - (𝐟𝐨 + m)) (by omega)
  obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp h1
  refine ⟨_, hn, he.symm, ?_⟩
  have hif : (if 2 * (𝐰𝐪).length - 1 - (𝐟𝐨 + m) < (𝐰𝐪).length then 2 * (𝐰𝐪).length - 1 - (𝐟𝐨 + m)
      else 2 * (𝐰𝐪).length - 1 - (2 * (𝐰𝐪).length - 1 - (𝐟𝐨 + m))) = 𝐟𝐨 + m := by
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; omega
  rw [hif] at h2
  exact h2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The turns of the readers of the duals of the letters of a block read as it stands** (the premise `hcar` of
`plusWrapBand_pos_false_at`): the reader of the dual of the letter `j` of the block carries a turn by the letter `j`
of the occurrence of its key. -/
theorem plusBandAny_hcar_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step}
    {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (ho : o ∈ (𝐃𝐠).path Yn) (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0)
    (hbit : (Record.occOf 𝐂 𝐊 r o).rev = false) :
    ∀ j < (𝐗𝐨).length, ∃ n, ∃ hn : n < (𝐰𝐜).length,
      (𝐂𝐨) j = (𝐰𝐜)[n] ∧ (blockLetter (𝐰𝐫) (Yn) (Record.occOf 𝐂 𝐊 r o) j, n) ∈ (𝐓𝐬) := by
  intro j hj
  by_cases hne : 𝐗𝐨 = []
  · exact absurd hj (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨hport, -, -⟩ := plusBandAny_block X S h hp' ho hleaf
  obtain ⟨n, hn, e1, e2⟩ := plusBandAny_car X S h t hp' ho hleaf j hj
  refine ⟨n, hn, e1, ?_⟩
  have hbl : blockLetter (𝐰𝐫) (Yn) (Record.occOf 𝐂 𝐊 r o) j = (compressedBase (𝐜𝐭) p' 0, 𝐟𝐨 + j) := by
    simp only [blockLetter, hleaf, hport, hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  rw [hbl]
  exact e2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The turns of the readers of the duals of the letters of a block read reversed** (the premise `hcar` of
`plusWrapBand_pos_true_at`): the reader of the dual of the letter `|Xs| - 1 - j` of the block carries a turn by the
letter `j` of the occurrence of its key. -/
theorem plusBandAny_hcar_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step}
    {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (ho : o ∈ (𝐃𝐠).path Yn) (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0)
    (hbit : (Record.occOf 𝐂 𝐊 r o).rev = true) :
    ∀ j < (𝐗𝐨).length, ∃ n, ∃ hn : n < (𝐰𝐜).length,
      (𝐂𝐨) ((𝐗𝐨).length - 1 - j) = (𝐰𝐜)[n] ∧ (blockLetter (𝐰𝐫) (Yn) (Record.occOf 𝐂 𝐊 r o) j, n) ∈ (𝐓𝐬) := by
  intro j hj
  by_cases hne : 𝐗𝐨 = []
  · exact absurd hj (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨hport, -, -⟩ := plusBandAny_block X S h hp' ho hleaf
  obtain ⟨n, hn, e1, e2⟩ := plusBandAny_car X S h t hp' ho hleaf ((𝐗𝐨).length - 1 - j) (by omega)
  refine ⟨n, hn, e1, ?_⟩
  have hlen : ((𝐰𝐫).word (Yn)).length = (𝐗𝐨).length :=
    (portWordAt_length_word (𝐰𝐫) (Yn, (Record.occOf 𝐂 𝐊 r o).rev)).symm
  have hbl : blockLetter (𝐰𝐫) (Yn) (Record.occOf 𝐂 𝐊 r o) j = (compressedBase (𝐜𝐭) p' 0, 𝐟𝐨 + ((𝐗𝐨).length - 1 - j)) := by
    unfold blockLetter
    rw [hleaf, hport, hlen, ite_eq_left_of_eq_true _ _ (eq_true hbit)]
    exact Prod.ext rfl (by simp only; omega)
  rw [hbl]
  exact e2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The readers of the duals of the letters of a block** (the premise `hkind` of `plusWrapBand_pos_false_at`): in
the read cup of the port word of the cup at `p'`, read at the lift `ρc`, the reader of the dual of the letter `j` of
the block reads it at the lift past the duals of the letters of the block up to `j`, from the lift `𝐫𝐨` past the
duals of the letters of the port before the block. -/
theorem plusBandAny_kind {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step}
    {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (ho : o ∈ (𝐃𝐠).path Yn) (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0)
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐪))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐪)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j (hj : j < (𝐗𝐨).length), (𝐓𝐋𝐔).kindAt 1 t.E ((𝐂𝐨) j) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
      (((𝐗𝐨).map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse (𝐫𝐨)) ((𝐥) (dualLetter (𝐗𝐨)[j]))) := by
  intro j hj
  by_cases hne : 𝐗𝐨 = []
  · exact absurd hj (by rw [hne]; exact Nat.not_lt_zero _)
  obtain ⟨-, hbound, hlet⟩ := plusBandAny_block X S h hp' ho hleaf
  have hls : ((𝐰𝐪) ++ WordNode.dualWord (𝐰𝐪)).map (𝐥) =
      (𝐰𝐪).map (𝐥) ++ ((𝐰𝐪).map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [List.map_append, WordNode.dualWord, List.map_map, List.map_reverse]
    rfl
  obtain ⟨hb1, hd1⟩ := cupBlock_reads (𝐥) dualLetter (𝐰𝐪) (𝐗𝐨) (𝐟𝐨) hbound hlet j hj
  rw [← hls] at hb1 hd1
  obtain ⟨hlt, hkd⟩ := readCup_read_kind (𝐓𝐋𝐔) ρc (wordCup (𝐥) (𝐜𝐮) (𝐰𝐪)) _ _ hb1
  have hK := (DiscAt.kindAt (𝐓𝐋𝐔) hD _ hlt).trans hkd
  have hO : offAt t.E p' = O := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  rw [hd1, leftLift_append] at hK
  show (𝐓𝐋𝐔).kindAt 1 t.E (offAt t.E p' + _) = _
  rw [hO, Nat.add_comm]
  exact hK

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The readers of the duals of the letters of a block, from the inside** (the premise `hkind` of
`plusWrapBand_pos_true_at`). -/
theorem plusBandAny_kind_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r) {p' : List Step}
    {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (ho : o ∈ (𝐃𝐠).path Yn) (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0)
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐪))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐪)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j (hj : j < (𝐗𝐨).length), (𝐓𝐋𝐔).kindAt 1 t.E ((𝐂𝐨) ((𝐗𝐨).length - 1 - j)) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ (((𝐗𝐨).map fun x => (𝐥) (dualLetter x)).reverse.drop j) (𝐫𝐨))
        ((𝐥) (dualLetter (𝐗𝐨)[(𝐗𝐨).length - 1 - j]))) := by
  intro j hj
  have e := plusBandAny_kind X S h t hp' ho hleaf ρc hD ((𝐗𝐨).length - 1 - j) (by omega)
  rw [List.drop_reverse, List.length_map, show (𝐗𝐨).length - j = (𝐗𝐨).length - 1 - j + 1 by omega]
  exact e

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a block read as it stands** (the premise `hp` of
`visMatch_symm_band_of_pos` at the blocks of the cut strings, Rule 2 of the proof of Lemma 14.36): at a closed
record of the run, a point `z` of `Inv`, the cup `(Y_i, b)` at the position `p'` of the compressed text standing at
the leaf `o`, its read cup standing in the closed expression at the lift `ρc`, and the block `k` of a cut of its
string read as it stands, of node `Y` of old letters, with the names `a_o` of the occurrence `o` of its key, the
number at the position `j` of the selected word of `Y` standing at `π_Y 𝐫𝐨` is the number prescribed at the reader
of the dual of the letter `j` of the block. -/
theorem plusBandAny_pos_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p' : List Step} {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (hYn : Yn < (𝐂).n0 r.program) (ho : o ∈ (𝐃𝐠).path Yn)
    (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0) (hbit : (Record.occOf 𝐂 𝐊 r o).rev = false)
    (hold : ∀ l ∈ (𝐰𝐫).word (Yn), l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r (Yn) o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐪))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐪)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j < (𝐭𝐎).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) (Yn) g z
        (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) (Yn) * (𝐫𝐨))) j = (𝐭𝐎).pos j := by
  by_cases hne : 𝐗𝐨 = []
  · intro j hj
    have htl : (𝐭𝐎).letters = (𝐗𝐨).map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
    have htlen : (𝐭𝐎).length = (𝐗𝐨).length := by
      have e := congrArg List.length htl
      simpa [TSel.letters] using e
    rw [htlen, hne] at hj
    exact absurd hj (Nat.not_lt_zero _)
  exact plusWrapBand_pos_false_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho (by rw [hbit]) hold g hg
    (𝐫𝐨) (𝐂𝐨) (plusBandAny_kind X S h t hp' ho hleaf ρc hD)
    (plusBandAny_hcar_false X S h t hp' ho hleaf hbit)

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a block read reversed** (the premise `hp` of
`visMatch_fwd_band_of_pos` at the blocks of the cut strings, Rule 2 of the proof of Lemma 14.36): as
`plusBandAny_pos_false`, for a block read reversed; the number at the position `j` of the selected word of `Y`
standing at `𝐫𝐨` is the number prescribed at the reader of the dual of the letter `|Xs| - 1 - j` of the block. -/
theorem plusBandAny_pos_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p' : List Step} {q : ℕ × Bool} (hp' : compressedSub (𝐜𝐭) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (hYn : Yn < (𝐂).n0 r.program) (ho : o ∈ (𝐃𝐠).path Yn)
    (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (𝐜𝐭) p' 0) (hbit : (Record.occOf 𝐂 𝐊 r o).rev = true)
    (hold : ∀ l ∈ (𝐰𝐫).word (Yn), l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r (Yn) o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρc : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (𝐰𝐪))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (𝐰𝐪)) lab 1 t.E lab0 p' W O ρc) :
    ∀ j < (𝐭𝐎).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) (Yn) g z (𝐫𝐨)) j =
        (𝐭𝐎).pos ((𝐭𝐎).length - 1 - j) := by
  by_cases hne : 𝐗𝐨 = []
  · intro j hj
    have htl : (𝐭𝐎).letters = (𝐗𝐨).map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
    have htlen : (𝐭𝐎).length = (𝐗𝐨).length := by
      have e := congrArg List.length htl
      simpa [TSel.letters] using e
    rw [htlen, hne] at hj
    exact absurd hj (Nat.not_lt_zero _)
  exact plusWrapBand_pos_true_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho (by rw [hbit]) hold g hg
    (𝐫𝐨) (𝐂𝐨) (plusBandAny_kind_true X S h t hp' ho hleaf ρc hD)
    (plusBandAny_hcar_true X S h t hp' ho hleaf hbit)

end SymPlGH.Paper.Section14Record
