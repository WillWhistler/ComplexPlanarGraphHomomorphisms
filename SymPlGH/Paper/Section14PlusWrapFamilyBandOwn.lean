module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandPos
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos
public import SymPlGH.Paper.Section14PlusWrapOwn
public import SymPlGH.Paper.Section14PlusDiscFrontVarsCaps
public import SymPlGH.Paper.Section14PlusExpReaders

/-!
# Lemma 14.36: the right letters of a wrap by a band at the own cup of its key

At the own cup of a node `Y_n` in the compressed text of the expansion, `(Y_n, false)` standing after an identity in
a composite, the read cup of the word `Xs` of `Y_n` has a reader at every letter of `Xs ++ Xsᵛ`: the reader of the dual
of the letter `j` of the band, at the place `2|Xs| - 1 - j`, is a turn carried by the letter `j` of the own
occurrence of `Y_n` (`compressedSub_cup_word`), and it reads the dual of that letter at the lift past the duals of the
letters up to `j` (`bandCup_read_kind`). So the numbers of the selected word of `Y_n` with the names of its own
occurrence, standing at `π_{Y_n} ρ`, are the numbers prescribed at those readers (`plusWrapBand_own_false`, the
premise `hp` of `visMatch_symm_band_of_pos` at the own cups).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite

section Generic

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n}

/-- **The reader at a coordinate of a list is the letter of the word at its lift.** -/
theorem frontKinds_at {u v : List (Fin n)} (E : Expr S u v) (r₀ ρ : H) :
    ∀ (ls : List (Fin n)) (fv : List ℕ) (k : ℕ) (a : Fin n), ls[k]? = some a → FrontKinds TL E r₀ ρ ls fv →
      TL.kindAt r₀ E (fv.getD k 0) = .reader (TL.lo (leftLift TL.σ (ls.drop k) ρ) a)
  | [], _, _, _, hk, _ => by simp at hk
  | b :: w, fv, 0, a, hk, h => by
      simp only [FrontKinds] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [List.drop_zero, show b :: w = [b] ++ w from rfl, leftLift_append]
      exact h.2.1
  | b :: w, fv, k + 1, a, hk, h => by
      simp only [FrontKinds] at h
      have ih := frontKinds_at E r₀ ρ w fv.tail k a (by simpa using hk) h.2.2
      have e : fv.tail.getD k 0 = fv.getD (k + 1) 0 := by cases fv <;> simp
      rw [e] at ih
      simpa using ih

/-- **The readers of the read cup after an arm**: in `(a ⊗ (f ; reads ls)) ; g` read at `ρ`, the reader at the place
`k` of the layer of readers is the letter `k` of `ls` at the lift past the letters from the `k`-th on. -/
theorem bandCup_read_kind (ρ : H) {ua va ls w0 : List (Fin n)} (a : Expr S ua va) (f : Expr S [] ls)
    (g : Expr S (va ++ ls) w0) (k : ℕ) (b : Fin n) (hb : ls[k]? = some b) :
    3 * k + 2 + 1 + (1 + Expr.arity a) + (1 + Expr.arity f) <
        Expr.arity (Expr.comp (Expr.tensor a (Expr.comp f (readsOn (S := S) ls))) g) ∧
      TL.kindAt ρ (Expr.comp (Expr.tensor a (Expr.comp f (readsOn (S := S) ls))) g)
        (3 * k + 2 + 1 + (1 + Expr.arity a) + (1 + Expr.arity f)) =
        .reader (TL.lo (leftLift TL.σ (ls.drop k) ρ) b) := by
  have h1 := kindShift_comp_left (TL := TL) ρ (Expr.tensor a (Expr.comp f (readsOn (S := S) ls))) g
  have h2 := kindShift_tensor_right (TL := TL) ρ a (Expr.comp f (readsOn (S := S) ls))
  have h3 := kindShift_comp_right (TL := TL) ρ f (readsOn (S := S) ls)
  have h := (h1.trans h2).trans h3
  have hkl : k < ls.length := by
    rcases Nat.lt_or_ge k ls.length with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none hk] at hb; cases hb
  have hr := readsSlots_kinds (TL := TL) (S := S) ls ρ
  have hk := frontKinds_at TL (readsOn (S := S) ls) ρ ρ ls (readsSlots ls) k b hb hr
  have hslot : (readsSlots ls).getD k 0 = 3 * k + 2 := by
    rw [readsSlots_range]; simp [hkl]
  rw [hslot] at hk
  have hlt : 3 * k + 2 < Expr.arity (readsOn (S := S) ls) := by rw [arity_readsOn]; omega
  refine ⟨by have := h.1; omega, ?_⟩
  rw [show 3 * k + 2 + 1 + (1 + Expr.arity a) + (1 + Expr.arity f) =
    3 * k + 2 + ((1 + Expr.arity f) + ((1 + Expr.arity a) + 1)) by omega, h.2 _ hlt]
  exact hk

/-- **The readers of a read cup**: in `f ; reads ls` read at `ρ`, the reader at the place `k` of the layer of readers
is the letter `k` of `ls` at the lift past the letters from the `k`-th on. -/
theorem readCup_read_kind (ρ : H) {ls : List (Fin n)} (f : Expr S [] ls) (k : ℕ) (b : Fin n) (hb : ls[k]? = some b) :
    3 * k + 2 + (1 + Expr.arity f) < Expr.arity (Expr.comp f (readsOn (S := S) ls)) ∧
      TL.kindAt ρ (Expr.comp f (readsOn (S := S) ls)) (3 * k + 2 + (1 + Expr.arity f)) =
        .reader (TL.lo (leftLift TL.σ (ls.drop k) ρ) b) := by
  have h := kindShift_comp_right (TL := TL) ρ f (readsOn (S := S) ls)
  have hkl : k < ls.length := by
    rcases Nat.lt_or_ge k ls.length with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none hk] at hb; cases hb
  have hr := readsSlots_kinds (TL := TL) (S := S) ls ρ
  have hk := frontKinds_at TL (readsOn (S := S) ls) ρ ρ ls (readsSlots ls) k b hb hr
  have hslot : (readsSlots ls).getD k 0 = 3 * k + 2 := by
    rw [readsSlots_range]; simp [hkl]
  rw [hslot] at hk
  have hlt : 3 * k + 2 < Expr.arity (readsOn (S := S) ls) := by rw [arity_readsOn]; omega
  refine ⟨by have := h.1; omega, ?_⟩
  rw [h.2 _ hlt]
  exact hk

end Generic

section Carrier

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {X : CompressedExpansion R.signature} {ws : WordProgram}

/-- The letters of the target of a cup: the letters of its word, then those of the dual word, each the letter of the
word at the same distance from the middle. -/
theorem runTgt_cup_getD {q : ℕ × Bool} {w : Word} (hx : portWordAt ws q = w) (o k : ℕ) (hk : k < 2 * w.length) :
    ((runTgt ws (.cup (S := R.signature) q) o).getD k letDflt).1 =
      (o, if k < w.length then k else 2 * w.length - 1 - k) := by
  subst hx
  simp only [runTgt, lettersAt]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_reverse, List.getElem_map, List.getElem_range]
    show (o, _) = (o, _)
    congr 1
    omega

set_option maxHeartbeats 4000000 in
/-- **The readers of the read cup of a word in a compressed composite after an identity** (the band form of
`compressedSub_cup_pair`): at a position `p` of the compressed expression holding `(1_u ⊗ cup q) ; g` with `q` of word
`w`, the reader at the place `k` of `w ++ wᵛ` is the turn `k` past the turns before `p`, at the coordinate
`3k + 2` of the layer of readers past the offset of `p`, the identity and the genuine cup, carried by the letter
`k` of the leaf of the cup, or `2|w| - 1 - k` in the dual half. -/
theorem compressedSub_cup_word
    (hd : ∀ a, X.letterOf (dualLetter a) = R.dual (X.letterOf a))
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {c g : CExpr R.signature} {u q : ℕ × Bool} {w : Word} {p : List Step}
    {E : Σ a b, OExpr R.signature a b} {ps : List ℕ}
    (hx : portWordAt ws q = w)
    (hp : compressedSub c p = some (.comp (.tensor (.identity u) (.cup q)) g))
    (he : CExpr.expandVars X ws c = some (E, ps)) (k : ℕ) (hk : k < 2 * w.length) :
    (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws) c)[compressedTurnBase
        (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p + k]? =
      some (offAt E.2.2 p + (3 * k + 2 + (1 + Expr.arity (wordCup X.letterOf (letterCupOf (R := R) X.letterOf hd) w)) +
        (1 + arityC ws X (.identity u)) + 1)) ∧
    ((compressedBase c p 0 + 1, if k < w.length then k else 2 * w.length - 1 - k),
        compressedTurnBase (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p + k) ∈
      turnLetters X ws (letterCupOf (R := R) X.letterOf hd) tab c 0 0 := by
  subst hx
  have hl : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
      2 * (portWordAt ws q).length := by
    simp [WordNode.dualWord]; omega
  have hcoords : (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws)
      (.comp (.tensor (.identity u) (.cup q)) g))[k]? =
      some (3 * k + 2 + (1 + Expr.arity (wordCup X.letterOf (letterCupOf (R := R) X.letterOf hd) (portWordAt ws q))) +
        (1 + arityC ws X (.identity u)) + 1) := by
    have hlen : k < (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws)
        (.tensor (.identity u) (.cup q))).length := by
      simp only [wordCoords, turnCoords, List.length_append, List.length_map, List.length_nil,
        length_readsSlots, hl]
      omega
    rw [wordCoords, List.getElem?_append_left (by rw [List.length_map]; exact hlen), List.getElem?_map]
    simp only [wordCoords, turnCoords, List.map_nil, List.nil_append, List.getElem?_map, readsSlots_range,
      List.length_map, List.length_append, List.getElem?_range (show k < (portWordAt ws q).length +
        (WordNode.dualWord (portWordAt ws q)).length by simp [WordNode.dualWord]; omega), Option.map_some]
  have hturn : ∀ tb o, ((o + 1, if k < (portWordAt ws q).length then k else 2 * (portWordAt ws q).length - 1 - k),
      tb + k) ∈
      turnLetters X ws (letterCupOf (R := R) X.letterOf hd) tab (.comp (.tensor (.identity u) (.cup q)) g) tb o := by
    intro tb o
    simp only [turnLetters]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    have hn0 : nTurns X ws (letterCupOf (R := R) X.letterOf hd) (.identity u) = 0 := by
      simp [nTurns, wordCoords, turnCoords]
    rw [hn0, Nat.add_zero]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr ?_, ?_⟩
    · simp only [runTgt, lettersAt, List.length_append, List.length_reverse, List.length_map,
        List.length_range]
      omega
    · rw [runTgt_cup_getD rfl _ k hk]
      simp [leafCount]
  refine ⟨compressedSub_wordCoord hp he hcoords, ?_⟩
  simpa only [Nat.zero_add] using compressedSub_turnLetter hp (fun tb o => hturn tb o) 0 0

set_option maxHeartbeats 4000000 in
/-- **The readers of the read cup of a word at a cup of a compressed expression**: at a position `p` holding the cup
`q` of word `w`, the reader at the place `k` of `w ++ wᵛ` is the turn `k` past the turns before `p`, at the coordinate
`3k + 2` of the layer of readers past the offset of `p` and the genuine cup, carried by the letter `k` of the leaf of
the cup, or `2|w| - 1 - k` in the dual half. -/
theorem compressedSub_cup_at
    (hd : ∀ a, X.letterOf (dualLetter a) = R.dual (X.letterOf a))
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {c : CExpr R.signature} {q : ℕ × Bool} {p : List Step}
    {E : Σ a b, OExpr R.signature a b} {ps : List ℕ}
    (hp : compressedSub c p = some (.cup q))
    (he : CExpr.expandVars X ws c = some (E, ps)) (k : ℕ) (hk : k < 2 * (portWordAt ws q).length) :
    (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws) c)[compressedTurnBase
        (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p + k]? =
      some (offAt E.2.2 p + (3 * k + 2 +
        (1 + Expr.arity (wordCup X.letterOf (letterCupOf (R := R) X.letterOf hd) (portWordAt ws q))))) ∧
    ((compressedBase c p 0, if k < (portWordAt ws q).length then k else 2 * (portWordAt ws q).length - 1 - k),
        compressedTurnBase (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p + k) ∈
      turnLetters X ws (letterCupOf (R := R) X.letterOf hd) tab c 0 0 := by
  have hcoords : (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws) (.cup q))[k]? =
      some (3 * k + 2 + (1 + Expr.arity (wordCup X.letterOf (letterCupOf (R := R) X.letterOf hd)
        (portWordAt ws q)))) := by
    simp only [wordCoords, turnCoords, List.getElem?_map, readsSlots_range, List.length_map, List.length_append,
      List.getElem?_range (show k < (portWordAt ws q).length + (WordNode.dualWord (portWordAt ws q)).length by
        simp [WordNode.dualWord]; omega), Option.map_some]
  have hturn : ∀ tb o, ((o + 0, if k < (portWordAt ws q).length then k else 2 * (portWordAt ws q).length - 1 - k),
      tb + k) ∈ turnLetters X ws (letterCupOf (R := R) X.letterOf hd) tab (.cup q) tb o := by
    intro tb o
    simp only [turnLetters]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr ?_, ?_⟩
    · simp only [runTgt, lettersAt, List.length_append, List.length_reverse, List.length_map,
        List.length_range]
      omega
    · rw [runTgt_cup_getD rfl _ k hk, Nat.add_zero]
  refine ⟨compressedSub_wordCoord hp he hcoords, ?_⟩
  simpa only [Nat.zero_add, Nat.add_zero] using compressedSub_turnLetter hp (fun tb o => hturn tb o) 0 0

end Carrier

end SymPlGH.Paper.Section14Record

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
/-- The own occurrence of the cup at a position `p`. -/
local notation "𝐛" => (⟨compressedBase (𝐜𝐭) p 0 + 1, 0, 0, false⟩ : OccBlock)
/-- The coordinates of the readers of the duals of the letters of the band at the own cup. -/
local notation "𝐂𝐨" => fun m => offAt t.E p + (3 * (2 * Xs.length - 1 - m) + 2 +
  (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs)) + (1 + arityC (𝐰) (𝐗) (.identity u)) + 1)
local notation "𝐭𝐎" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z ((𝐂𝐨) m))

set_option maxHeartbeats 6000000

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- **The own occurrence of the cup of a node** at a position of the compressed text where the cup stands after an
identity in a composite is on the path of the node. -/
theorem plusWrapBand_own_path {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {p : List Step} {Y : ℕ} (hY : Y < (𝐂).n0 r.program)
    (hL : 0 < Record.flen 𝐂 𝐊 r Y) {u : ℕ × Bool} {v : CExpr (𝐔).signature}
    (hp : compressedSub (𝐜𝐭) p = some (.comp (.tensor (.identity u) (.cup (Y, false))) v)) :
    (([], encB (𝐛)) : Occ) ∈ (𝐃𝐠).path Y ∧ Record.occOf 𝐂 𝐊 r ([], encB (𝐛)) = (𝐛) := by
  obtain ⟨hcl, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hcov := hplus.covered
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hs : SitsAt (𝐂) r.program (𝐜𝐭) (𝐜𝐭) 0 := subAt_self _
  have he : (compressedBase (𝐜𝐭) p 0 + 1, CExpr.cup (Y, false)) ∈ leavesFrom (𝐜𝐭) 0 :=
    (hs.of_compressedSub hp).comp_left.tensor_right.2.1 _ (List.mem_singleton_self _)
  have hocc : OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 Y (𝐛) := by
    have ht := Record.bend_tagged htr hcov (Or.inl rfl) he
    refine ⟨(_, .cup (Y, false)), ht, rfl, (0, (Y, false)), ?_, rfl, ?_⟩
    · simp [leafPorts]
    · unfold portOccs
      exact List.mem_map.mpr ⟨(0, false), by simp [subOcc], by simp⟩
  obtain ⟨Ch, hCh⟩ := Option.isSome_iff_exists.mp
    ((Record.chainOfF_spec htr hcov hcl hplus.runs hflat hY hL).2.mp ⟨_, hocc⟩)
  obtain ⟨-, hm, hv⟩ := bend_own_mem_path htr hcov (q := (Y, false)) (Or.inl rfl) he hY hL hCh
  exact ⟨hm, hv⟩

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band at its own cup are the numbers prescribed at
the readers of the duals of its letters** (the premise `hp` of `visMatch_symm_band_of_pos` at the own cups): at a
closed record of the run, a point `z` of `Inv`, a node `Y_n` whose word is the band `Xs` of old letters with its cup
standing at the position `p` of the compressed text after an identity in a composite, the expansion there standing in
the closed expression at the right lift `ρ`, and the names `a_o` of the own occurrence `o` of the cup, the number at
the position `j` of the selected word of `Y_n` standing at `π_{Y_n} ρ` is the number prescribed at the reader of the
dual of the letter `j` of the band in the read cup. -/
theorem plusWrapBand_own_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p : List Step} {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {u : ℕ × Bool} {v : CExpr (𝐔).signature}
    (hp : compressedSub (𝐜𝐭) p = some (.comp (.tensor (.identity u) (.cup (Yn, false))) v))
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, false)) (hne : Xs ≠ [])
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r Yn ([], encB (𝐛)) (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) {ua va w0 : List (Fin (𝐔).letters)} (a : Expr (𝐔).signature ua va)
    (g' : Expr (𝐔).signature (va ++ (Xs ++ WordNode.dualWord Xs).map (𝐥)) w0)
    {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (Expr.comp (Expr.tensor a (readCup (𝐥) (𝐜𝐮) Xs)) g')}
    {lab0 : Z → Expr.Labels G' rds t.E} {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp (Expr.tensor a (readCup (𝐥) (𝐜𝐮) Xs)) g') lab 1 t.E lab0 p W O ρ)
    (ha : arityC (𝐰) (𝐗) (.identity u) = Expr.arity a) :
    ∀ j < (𝐭𝐎).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z
        (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)) j = (𝐭𝐎).pos j := by
  have hfl : Record.flen 𝐂 𝐊 r Yn = Xs.length := by
    rw [hword]; simp [portWordAt]
  have hL : 0 < Record.flen 𝐂 𝐊 r Yn := by
    rw [hfl]; exact List.length_pos_iff.mpr hne
  obtain ⟨ho, hocc⟩ := plusWrapBand_own_path X S h hYn hL hp
  have hO : offAt t.E p = O := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hdw : (WordNode.dualWord Xs).map (𝐥) = (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [WordNode.dualWord, List.map_map, List.map_reverse]
    rfl
  refine plusWrapBand_pos_false_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ (𝐂𝐨)
    (fun j hj => ?_) (fun j hj => ?_)
  · -- the reader of the dual of the letter `j`
    have hls : (Xs ++ WordNode.dualWord Xs).map (𝐥) =
        Xs.map (𝐥) ++ (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
      rw [List.map_append, hdw]
    have hb : ((Xs ++ WordNode.dualWord Xs).map (𝐥))[2 * Xs.length - 1 - j]? = some ((𝐥) (dualLetter Xs[j])) := by
      rw [hls, List.getElem?_append_right (by simp; omega), List.length_map,
        List.getElem?_reverse (by rw [hUl]; omega), hUl,
        show Xs.length - 1 - (2 * Xs.length - 1 - j - Xs.length) = j by omega]
      simp [List.getElem?_eq_getElem hj]
    have hdrop : ((Xs ++ WordNode.dualWord Xs).map (𝐥)).drop (2 * Xs.length - 1 - j) =
        ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse := by
      have e := drop_append_length (Xs.map (𝐥)) (Xs.map fun x => (𝐥) (dualLetter x)).reverse (Xs.length - 1 - j)
      rw [List.length_map] at e
      rw [hls, show 2 * Xs.length - 1 - j = Xs.length + (Xs.length - 1 - j) by omega, e, ← hUl,
        drop_reverse_take _ j (by rw [hUl]; exact hj)]
    obtain ⟨hlt, hk⟩ := bandCup_read_kind (𝐓𝐋𝐔) ρ a (wordCup (𝐥) (𝐜𝐮) Xs) g' (2 * Xs.length - 1 - j) _ hb
    have hK : (𝐓𝐋𝐔).kindAt 1 t.E ((3 * (2 * Xs.length - 1 - j) + 2 + 1 + (1 + Expr.arity a) +
        (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) + O) =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ (((Xs ++ WordNode.dualWord Xs).map (𝐥)).drop
          (2 * Xs.length - 1 - j)) ρ) ((𝐥) (dualLetter Xs[j]))) :=
      (DiscAt.kindAt (𝐓𝐋𝐔) hD _ hlt).trans hk
    rw [hdrop] at hK
    have hidx : 3 * (2 * Xs.length - 1 - j) + 2 + 1 + (1 + Expr.arity a) +
        (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs)) + O = offAt t.E p + (3 * (2 * Xs.length - 1 - j) + 2 +
          (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs)) + (1 + arityC (𝐰) (𝐗) (.identity u)) + 1) := by
      rw [hO, ha]; omega
    rw [hidx] at hK
    exact hK
  · -- the turn of the reader, carried by the letter `j` of the own occurrence
    obtain ⟨h1, h2⟩ := compressedSub_cup_word (X := 𝐗) (ws := 𝐰) (𝐇𝐝) plusTabTurns (w := Xs) hword.symm hp t.hE
      (2 * Xs.length - 1 - j) (by omega)
    obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp h1
    refine ⟨_, hm, he.symm, ?_⟩
    have hif : (if 2 * Xs.length - 1 - j < Xs.length then 2 * Xs.length - 1 - j
        else 2 * Xs.length - 1 - (2 * Xs.length - 1 - j)) = j := by
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; omega
    rw [hif] at h2
    have hbl : blockLetter (𝐰𝐫) Yn (𝐛) j = (compressedBase (𝐜𝐭) p 0 + 1, j) := by simp [blockLetter]
    rw [hocc, hbl]
    exact h2


/-- The own occurrence of the cup at a position `p` of the compressed text holding the cup itself. -/
local notation "𝐛₀" => (⟨compressedBase (𝐜𝐭) p 0, 0, 0, bq⟩ : OccBlock)
/-- The coordinates of the readers of the duals of the letters of the band at a cup standing at `p`. -/
local notation "𝐂𝐩" => fun m => offAt t.E p + (3 * (2 * Xs.length - 1 - m) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs)))
/-- The right front of the band read off the numbers prescribed at those readers. -/
local notation "𝐭𝐏" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z ((𝐂𝐩) m))

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- **The own occurrence of a cup of a node read along either side** at a position of the compressed text holding the
cup is on the path of the node. -/
theorem plusWrapBand_own_path_at {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {p : List Step} {Y : ℕ} {bq : Bool}
    (hY : Y < (𝐂).n0 r.program) (hL : 0 < Record.flen 𝐂 𝐊 r Y)
    (hp : compressedSub (𝐜𝐭) p = some (.cup (Y, bq))) :
    (([], encB (𝐛₀)) : Occ) ∈ (𝐃𝐠).path Y ∧ Record.occOf 𝐂 𝐊 r ([], encB (𝐛₀)) = (𝐛₀) := by
  obtain ⟨hcl, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hcov := hplus.covered
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hs : SitsAt (𝐂) r.program (𝐜𝐭) (𝐜𝐭) 0 := subAt_self _
  have he : (compressedBase (𝐜𝐭) p 0, CExpr.cup (Y, bq)) ∈ leavesFrom (𝐜𝐭) 0 :=
    (hs.of_compressedSub hp).2.1 _ (List.mem_singleton_self _)
  have hocc : OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 Y (𝐛₀) := by
    have ht := Record.bend_tagged htr hcov (Or.inl rfl) he
    refine ⟨(_, .cup (Y, bq)), ht, rfl, (0, (Y, bq)), ?_, rfl, ?_⟩
    · simp [leafPorts]
    · unfold portOccs
      cases bq <;> exact List.mem_map.mpr ⟨(0, false), by simp [subOcc], by simp⟩
  obtain ⟨Ch, hCh⟩ := Option.isSome_iff_exists.mp
    ((Record.chainOfF_spec htr hcov hcl hplus.runs hflat hY hL).2.mp ⟨_, hocc⟩)
  obtain ⟨-, hm, hv⟩ := bend_own_mem_path htr hcov (q := (Y, bq)) (Or.inl rfl) he hY hL hCh
  exact ⟨hm, hv⟩

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band at an own cup standing at a position** (the
premise `hp` of `visMatch_symm_band_of_pos`, the cups of the rotations and of the maps of rotated forms): at a cup
`(Y_n, false)` standing at the position `p` of the compressed text, its read cup standing in the closed expression at
the right lift `ρ`, with the names `a_o` of its own occurrence, the number at the position `j` of the selected word of
`Y_n` standing at `π_{Y_n} ρ` is the number prescribed at the reader of the dual of the letter `j` of the band. -/
theorem plusWrapBand_ownAt_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p : List Step} {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {bq : Bool} (hbq : bq = false)
    (hp : compressedSub (𝐜𝐭) p = some (.cup (Yn, bq)))
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, bq)) (hne : Xs ≠ [])
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r Yn ([], encB (𝐛₀)) (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) Xs)}
    {lab0 : Z → Expr.Labels G' rds t.E} {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) Xs) lab 1 t.E lab0 p W O ρ) :
    ∀ j < (𝐭𝐏).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z
        (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)) j = (𝐭𝐏).pos j := by
  subst hbq
  have hfl : Record.flen 𝐂 𝐊 r Yn = Xs.length := by
    rw [hword]; simp [portWordAt]
  have hL : 0 < Record.flen 𝐂 𝐊 r Yn := by
    rw [hfl]; exact List.length_pos_iff.mpr hne
  obtain ⟨ho, hocc⟩ := plusWrapBand_own_path_at X S h hYn hL hp
  have hO : offAt t.E p = O := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hdw : (WordNode.dualWord Xs).map (𝐥) = (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [WordNode.dualWord, List.map_map, List.map_reverse]
    rfl
  refine plusWrapBand_pos_false_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ (𝐂𝐩)
    (fun j hj => ?_) (fun j hj => ?_)
  · have hls : (Xs ++ WordNode.dualWord Xs).map (𝐥) =
        Xs.map (𝐥) ++ (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
      rw [List.map_append, hdw]
    have hb : ((Xs ++ WordNode.dualWord Xs).map (𝐥))[2 * Xs.length - 1 - j]? = some ((𝐥) (dualLetter Xs[j])) := by
      rw [hls, List.getElem?_append_right (by simp; omega), List.length_map,
        List.getElem?_reverse (by rw [hUl]; omega), hUl,
        show Xs.length - 1 - (2 * Xs.length - 1 - j - Xs.length) = j by omega]
      simp [List.getElem?_eq_getElem hj]
    have hdrop : ((Xs ++ WordNode.dualWord Xs).map (𝐥)).drop (2 * Xs.length - 1 - j) =
        ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse := by
      have e := drop_append_length (Xs.map (𝐥)) (Xs.map fun x => (𝐥) (dualLetter x)).reverse (Xs.length - 1 - j)
      rw [List.length_map] at e
      rw [hls, show 2 * Xs.length - 1 - j = Xs.length + (Xs.length - 1 - j) by omega, e, ← hUl,
        drop_reverse_take _ j (by rw [hUl]; exact hj)]
    obtain ⟨hlt, hk⟩ := readCup_read_kind (𝐓𝐋𝐔) ρ (wordCup (𝐥) (𝐜𝐮) Xs) (2 * Xs.length - 1 - j) _ hb
    have hK : (𝐓𝐋𝐔).kindAt 1 t.E ((3 * (2 * Xs.length - 1 - j) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) + O) =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ (((Xs ++ WordNode.dualWord Xs).map (𝐥)).drop
          (2 * Xs.length - 1 - j)) ρ) ((𝐥) (dualLetter Xs[j]))) :=
      (DiscAt.kindAt (𝐓𝐋𝐔) hD _ hlt).trans hk
    rw [hdrop] at hK
    have hidx : (3 * (2 * Xs.length - 1 - j) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) + O =
        offAt t.E p + (3 * (2 * Xs.length - 1 - j) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) := by
      rw [hO]; omega
    rw [hidx] at hK
    exact hK
  · have hword' : portWordAt (𝐰) (Yn, false) = Xs := hword.symm
    obtain ⟨h1, h2⟩ := compressedSub_cup_at (X := 𝐗) (ws := 𝐰) (𝐇𝐝) plusTabTurns hp t.hE
      (2 * Xs.length - 1 - j) (by rw [hword']; omega)
    rw [hword'] at h1 h2
    obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp h1
    refine ⟨_, hm, he.symm, ?_⟩
    have hif : (if 2 * Xs.length - 1 - j < Xs.length then 2 * Xs.length - 1 - j
        else 2 * Xs.length - 1 - (2 * Xs.length - 1 - j)) = j := by
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; omega
    rw [hif] at h2
    have hbl : blockLetter (𝐰𝐫) Yn (⟨compressedBase (𝐜𝐭) p 0, 0, 0, false⟩ : OccBlock) j =
        (compressedBase (𝐜𝐭) p 0, j) := by simp [blockLetter]
    rw [hocc, hbl]
    exact h2

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band at an own cup read along the dual side** (the
premise `hp` of `visMatch_fwd_band_of_pos`, the cups of the dual ports of the rotations): at a cup `(Y_n, true)`
standing at the position `p` of the compressed text, its read cup standing in the closed expression at the right lift
`ρ`, with the names `a_o` of its own occurrence, the number at the position `j` of the selected word of `Y_n` standing
at `ρ` is the number prescribed at the reader of the dual of the letter `|Xs| - 1 - j` of the band. -/
theorem plusWrapBand_ownAt_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p : List Step} {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {bq : Bool} (hbq : bq = true)
    (hp : compressedSub (𝐜𝐭) p = some (.cup (Yn, bq)))
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, bq)) (hne : Xs ≠ [])
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) (plusOccValue X Cp r Yn ([], encB (𝐛₀)) (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) Xs)}
    {lab0 : Z → Expr.Labels G' rds t.E} {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) Xs) lab 1 t.E lab0 p W O ρ) :
    ∀ j < (𝐭𝐏).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z ρ) j = (𝐭𝐏).pos ((𝐭𝐏).length - 1 - j) := by
  subst hbq
  have hfl : Record.flen 𝐂 𝐊 r Yn = Xs.length := by
    rw [hword]; simp [portWordAt, WordNode.dualWord]
  have hL : 0 < Record.flen 𝐂 𝐊 r Yn := by
    rw [hfl]; exact List.length_pos_iff.mpr hne
  obtain ⟨ho, hocc⟩ := plusWrapBand_own_path_at X S h hYn hL hp
  have hO : offAt t.E p = O := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hdw : (WordNode.dualWord Xs).map (𝐥) = (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [WordNode.dualWord, List.map_map, List.map_reverse]
    rfl
  refine plusWrapBand_pos_true_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ (𝐂𝐩)
    (fun j hj => ?_) (fun j hj => ?_)
  · have hls : (Xs ++ WordNode.dualWord Xs).map (𝐥) =
        Xs.map (𝐥) ++ (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
      rw [List.map_append, hdw]
    have hb : ((Xs ++ WordNode.dualWord Xs).map (𝐥))[Xs.length + j]? =
        some ((𝐥) (dualLetter Xs[Xs.length - 1 - j])) := by
      rw [hls, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
        List.getElem?_reverse (by rw [hUl]; omega), hUl]
      simp [List.getElem?_eq_getElem (show Xs.length - 1 - j < Xs.length by omega)]
    have hdrop : ((Xs ++ WordNode.dualWord Xs).map (𝐥)).drop (Xs.length + j) =
        (Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j := by
      have e := drop_append_length (Xs.map (𝐥)) (Xs.map fun x => (𝐥) (dualLetter x)).reverse j
      rw [List.length_map] at e
      rw [hls, e]
    obtain ⟨hlt, hk⟩ := readCup_read_kind (𝐓𝐋𝐔) ρ (wordCup (𝐥) (𝐜𝐮) Xs) (Xs.length + j) _ hb
    have hK : (𝐓𝐋𝐔).kindAt 1 t.E ((3 * (Xs.length + j) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) + O) =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ (((Xs ++ WordNode.dualWord Xs).map (𝐥)).drop
          (Xs.length + j)) ρ) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))) :=
      (DiscAt.kindAt (𝐓𝐋𝐔) hD _ hlt).trans hk
    rw [hdrop] at hK
    have hidx : (3 * (Xs.length + j) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) + O =
        offAt t.E p + (3 * (2 * Xs.length - 1 - (Xs.length - 1 - j)) + 2 +
          (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs))) := by
      rw [hO, show 2 * Xs.length - 1 - (Xs.length - 1 - j) = Xs.length + j by omega]; omega
    rw [hidx] at hK
    exact hK
  · have hword' : portWordAt (𝐰) (Yn, true) = Xs := hword.symm
    obtain ⟨h1, h2⟩ := compressedSub_cup_at (X := 𝐗) (ws := 𝐰) (𝐇𝐝) plusTabTurns hp t.hE
      (Xs.length + j) (by rw [hword']; omega)
    rw [hword'] at h1 h2
    obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp h1
    refine ⟨_, hm, ?_, ?_⟩
    · rw [show 2 * Xs.length - 1 - (Xs.length - 1 - j) = Xs.length + j by omega]
      exact he.symm
    · have hif : (if Xs.length + j < Xs.length then Xs.length + j
          else 2 * Xs.length - 1 - (Xs.length + j)) = Xs.length - 1 - j := by
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        omega
      rw [hif] at h2
      have hbl : blockLetter (𝐰𝐫) Yn (⟨compressedBase (𝐜𝐭) p 0, 0, 0, true⟩ : OccBlock) j =
          (compressedBase (𝐜𝐭) p 0, Xs.length - 1 - j) := by
        have e : ((𝐰𝐫).word Yn).length = Xs.length := hfl
        simp only [blockLetter, ↓reduceIte, e]
        congr 1
        omega
      rw [hocc, hbl]
      exact h2

end SymPlGH.Paper.Section14Record
