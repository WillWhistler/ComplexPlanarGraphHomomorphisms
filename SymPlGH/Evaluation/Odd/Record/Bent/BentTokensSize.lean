module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTokensProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesSize

/-!
# The size of the stack of the bent printer

The encoded size of a stack of the bent printer (`BentFold.bstep`) is at most a constant times the
number of its entries, tokens, gaps, letters and descriptor entries (`BentFold.cSt`) times the bit
bound of its naturals (`BentFold.stackSize_le`). A token step adds to that number at most a constant
times the gap mass of the stack (the letters of its gapped words, `gSt`) plus a constant, and to the
gap mass at most a constant (`bstep_count`); its naturals are letters, coupon codes and lengths from
the input and the tables, or token counts (`bstep_ok`). So every intermediate stack is polynomial in
the input (`bstep_prefixBound`), which gives the fold program `bentFoldProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace BentFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open TreeFold (list_size nat_size_le natList_size_le sum_le_sum_map desc_size_le OkD cD getD_lt okD_mono'
  mem_size_le lt_pow_size len_le_size sum_ones OkI okI_mono okI_size)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "GP" => prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding
local notation "GE" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
local notation "DE" => prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "EB" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding)
local notation "SB" => listBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding
  natBitEncoding (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding))

/-! ## Counts -/

/-- The count of a token. -/
def cTok (t : ExprToken) : ℕ := 2 + t.2.length

/-- The count of a token word. -/
def cToks (ts : List ExprToken) : ℕ := (ts.map fun t => cTok t + 1).sum

/-- The count of a gapped word without its final gap. -/
def cGaps (G : Gaps) : ℕ := (G.map fun e => e.1.length + 3).sum

/-- The gap mass of bent data. -/
def gData (D : BData) : ℕ := cGaps D.2.1 + D.2.2.length

/-- The count of bent data. -/
def cData (D : BData) : ℕ := 4 + cToks D.1 + gData D

/-- The count of an entry. -/
def cEnt (e : BEntry) : ℕ := 3 + cData e.1 + cD e.2.1

/-- **The count of a stack.** -/
def cSt (st : List BEntry) : ℕ := 1 + (st.map fun e => cEnt e + 1).sum

/-- The gap mass of a stack. -/
def gSt (st : List BEntry) : ℕ := (st.map fun e => gData e.1).sum

/-- The token count is additive under concatenation. -/
theorem cToks_append (a b : List ExprToken) : cToks (a ++ b) = cToks a + cToks b := by
  simp [cToks]

/-- The gap count is additive under concatenation. -/
theorem cGaps_append (a b : Gaps) : cGaps (a ++ b) = cGaps a + cGaps b := by
  simp [cGaps]

/-- A gap step has `13 + |l| + |r|` tokens plus the count of the middle token. -/
theorem cToks_gapStep (l : List ℕ) (mid : ExprToken) (r : List ℕ) :
    cToks (gapStepN l mid r) = 13 + l.length + r.length + cTok mid := by
  simp [cToks, gapStepN, cTok]; omega

/-- The numeric pair word has twice the length of its input. -/
theorem length_pairsWordN (X : BTables) (ps : List ℕ) : (pairsWordN X ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pairsWordN] at ih ⊢; omega

/-- The flattened gap words have length at most twice the gap count. -/
theorem length_flatMap_gaps (X : BTables) (G : Gaps) :
    (G.flatMap fun e => pairsWordN X e.1 ++ [e.2]).length ≤ 2 * cGaps G := by
  induction G with
  | nil => simp [cGaps]
  | cons e G ih =>
    simp only [List.flatMap_cons, List.length_append, length_pairsWordN, List.length_singleton, cGaps,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The numeric gap word has length at most twice the gap count plus the final length. -/
theorem length_gapWordN (X : BTables) (G : Gaps) (fin : List ℕ) :
    (gapWordN X G fin).length ≤ 2 * (cGaps G + fin.length) := by
  have := length_flatMap_gaps X G
  simp only [gapWordN, List.length_append, length_pairsWordN]
  omega

/-- Taking gaps does not increase the gap count. -/
theorem cGaps_take_le (G : Gaps) (l : ℕ) : cGaps (G.take l) ≤ cGaps G := by
  have := cGaps_append (G.take l) (G.drop l)
  rw [List.take_append_drop] at this
  omega

/-- Dropping gaps does not increase the gap count. -/
theorem cGaps_drop_le (G : Gaps) (l : ℕ) : cGaps (G.drop l) ≤ cGaps G := by
  have := cGaps_append (G.take l) (G.drop l)
  rw [List.take_append_drop] at this
  omega

/-- Removing the gap at `l` frees its count. -/
theorem cGaps_split : ∀ (G : Gaps) (l : ℕ),
    cGaps (G.take l) + cGaps (G.drop (l + 1)) + (G[l]?.getD ([], 0)).1.length + 3 ≤ cGaps G + 3
  | [], l => by simp [cGaps]
  | e :: G, 0 => by simp [cGaps]; omega
  | e :: G, l + 1 => by
    have := cGaps_split G l
    simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem?_cons_succ, cGaps, List.map_cons,
      List.sum_cons] at this ⊢
    omega

/-- After prefixing `ps` to the first gap, the gap count plus the final length grows by `|ps|`. -/
theorem gap_prefixGapN (ps : List ℕ) (G : Gaps) (fin : List ℕ) :
    cGaps (prefixGapN ps G fin).1 + (prefixGapN ps G fin).2.length = ps.length + cGaps G + fin.length := by
  cases G with
  | nil => simp [prefixGapN, cGaps]
  | cons e G => obtain ⟨q, x⟩ := e; simp [prefixGapN, cGaps]; omega

/-- After attaching `V`, the gap count plus the final length grows by at most `|ps| + 3 |V| + 3`. -/
theorem gap_attachN (ps V : List ℕ) (G : Gaps) (fin : List ℕ) :
    cGaps (attachN ps V G fin).1 + (attachN ps V G fin).2.length ≤
      ps.length + 3 * V.length + cGaps G + fin.length + 3 := by
  cases V with
  | nil => have := gap_prefixGapN ps G fin; simp only [attachN]; omega
  | cons v V =>
    simp only [attachN, cGaps, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
      List.length_cons]
    have : (List.map ((fun e : List ℕ × ℕ => e.1.length + 3) ∘ fun x => (([] : List ℕ), x)) V).sum = 3 * V.length := by
      simp [Function.comp_def]; ring
    omega

/-! ## The steps on counts -/

variable (X : BTables)

/-- **Bounds of the tables**: at most `M` output letters per coupon. -/
def OutBound (M : ℕ) : Prop := ∀ k, (X.outN k).length ≤ M

/-- The count of a token with one argument is `3`. -/
theorem cTok_small (t : ℕ) (x : ℕ) : cTok (t, [x]) = 3 := rfl

/-- Bounds on the token count and the gap count after one growth. -/
theorem growD_count {M : ℕ} (hM : OutBound X M) (D : BData) (l k : ℕ) :
    cToks (growD X D l k).1 ≤ cToks D.1 + 18 * gData D + 2 * M + 66 ∧
      gData (growD X D l k) ≤ gData D + 3 * M + 4 := by
  have hs := cGaps_split D.2.1 l
  have ht := cGaps_take_le D.2.1 l
  have hd := cGaps_drop_le D.2.1 (l + 1)
  have hw1 := length_gapWordN X (D.2.1.take l) []
  have hw2 := length_gapWordN X (D.2.1.drop (l + 1)) D.2.2
  have hm := hM k
  have hps : ((D.2.1.drop l).headD ([], X.inA k)).1 = (D.2.1[l]?.getD ([], 0)).1 := headD_fst _ _ _
  have ha := gap_attachN ((D.2.1[l]?.getD ([], 0)).1 ++ [X.inA k]) (X.outN k) (D.2.1.drop (l + 1)) D.2.2
  simp only [List.length_nil, add_zero] at hw1
  constructor
  · simp only [growD, hps, cToks_append, cToks_gapStep, cTok_small, List.length_append, length_pairsWordN,
      List.length_cons]
    simp only [cToks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cTok, List.length_nil]
    unfold gData at *
    omega
  · simp only [growD, hps, gData, cGaps_append]
    simp only [List.length_append, List.length_singleton] at ha
    omega

/-- Bounds on the counts after one reading. -/
theorem readD_count (D : BData) (l a : ℕ) :
    cToks (readD X D l a).1 ≤ cToks D.1 + 6 * gData D + 21 ∧ gData (readD X D l a) = gData D := by
  have hs := cGaps_split D.2.1 l
  have hw1 := length_gapWordN X (D.2.1.take l) []
  have hw2 := length_gapWordN X (D.2.1.drop (l + 1)) D.2.2
  have hps : ((D.2.1.drop l).headD ([], a)).1 = (D.2.1[l]?.getD ([], 0)).1 := headD_fst _ _ _
  have ht := cGaps_take_le D.2.1 l
  have hd := cGaps_drop_le D.2.1 (l + 1)
  simp only [List.length_nil, add_zero] at hw1
  refine ⟨?_, rfl⟩
  simp only [readD, hps, cToks_append, cToks_gapStep, cTok_small, List.length_append, length_pairsWordN]
  simp only [cToks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cTok, List.length_nil]
  unfold gData at *
  omega

/-- A juxtaposition has the sum of the token counts plus three, and the sum of the gap counts. -/
theorem juxD_count (D D' : BData) :
    cToks (juxD D D').1 = cToks D.1 + cToks D'.1 + 3 ∧ gData (juxD D D') = gData D + gData D' := by
  have := gap_prefixGapN D.2.2 D'.2.1 D'.2.2
  refine ⟨?_, ?_⟩
  · simp [juxD, cToks, cTok]; omega
  · simp only [juxD, gData, cGaps_append]
    omega

/-- After a composition the token count grows by at most `18 g + 2M + 66` and the gap count by at
    most `3M + 4`. -/
theorem compD_count {M : ℕ} (hM : OutBound X M) (D : BData) (d : BDesc) :
    cToks (compD X D d).1 ≤ cToks D.1 + 18 * gData D + 2 * M + 66 ∧
      gData (compD X D d) ≤ gData D + 3 * M + 4 := by
  unfold compD
  split_ifs
  · exact growD_count X hM D _ _
  · have := readD_count X D (d.2.getD 0 0) (d.2.getD 1 0); omega
  · omega

/-- The stack data of a state coupon have token count `4` and gap count at most `3M`. -/
theorem stateD_count {M : ℕ} (hM : OutBound X M) (k : ℕ) :
    cToks (stateD X k).1 = 4 ∧ gData (stateD X k) ≤ 3 * M := by
  have := hM k
  refine ⟨rfl, ?_⟩
  simp only [stateD, gData, cGaps, List.map_map, List.length_nil, add_zero]
  have : (List.map ((fun e : List ℕ × ℕ => e.1.length + 3) ∘ fun x => (([] : List ℕ), x)) (X.outN k)).sum =
      3 * (X.outN k).length := by
    simp [Function.comp_def]; ring
  omega

/-- The count of the description of a token is at most `3`. -/
theorem cD_leafB (tok : ExprToken) : cD (leafB tok) ≤ 3 := by
  unfold leafB cD; split_ifs <;> simp

/-- The count of the tensor of descriptions is at most `4`. -/
theorem cD_tensB (df dg : BDesc) : cD (tensB df dg) ≤ 4 := by
  unfold tensB cD; split_ifs <;> simp

local notation "xdflt" => emptyE

/-- Bounds on the counts of the first two entries and the rest of a stack. -/
theorem stack_parts (st : List BEntry) :
    cEnt (st[0]?.getD xdflt) + cEnt (st[1]?.getD xdflt) + ((st.drop 2).map fun e => cEnt e + 1).sum + 3 ≤
      cSt st + 20 ∧
    gData (st[0]?.getD xdflt).1 + gData (st[1]?.getD xdflt).1 + gSt (st.drop 2) = gSt st := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [cSt, cEnt, cData, gData, gSt, emptyE, cToks, cGaps, cD]
  · simp [cSt, cEnt, cData, gData, gSt, emptyE, cToks, cGaps, cD]; omega
  · simp [cSt, gSt]; omega

/-- Pushing an entry adds its count plus one to the stack count. -/
theorem cSt_cons (e : BEntry) (st : List BEntry) : cSt (e :: st) = cSt st + cEnt e + 1 := by
  simp [cSt]; ring

/-- Pushing an entry adds its gap count to the stack gap count. -/
theorem gSt_cons (e : BEntry) (st : List BEntry) : gSt (e :: st) = gSt st + gData e.1 := by
  simp [gSt]; ring

/-- **The token step adds a bounded multiple of the gap mass to the count, and a constant to the gap
mass.** -/
theorem bstep_count {M : ℕ} (hM : OutBound X M) (st : List BEntry) (tok : ExprToken) :
    cSt (bstep X st tok) ≤ cSt st + 18 * gSt st + 5 * M + 100 + tok.2.length ∧
      gSt (bstep X st tok) ≤ gSt st + 3 * M + 4 := by
  obtain ⟨hp1, hp2⟩ := stack_parts st
  unfold bstep
  split_ifs with h3 h4 h0
  · obtain ⟨c1, c2⟩ := compD_count X hM (st[1]?.getD emptyE).1 (st[0]?.getD emptyE).2.1
    simp only [cSt, gSt, List.map_cons, List.sum_cons] at hp1 hp2 ⊢
    simp only [cEnt, cData, cD, List.length_cons, List.length_nil] at hp1 ⊢
    constructor <;> omega
  · obtain ⟨c1, c2⟩ := juxD_count (st[1]?.getD emptyE).1 (st[0]?.getD emptyE).1
    have := cD_tensB (st[1]?.getD emptyE).2.1 (st[0]?.getD emptyE).2.1
    simp only [cSt, gSt, List.map_cons, List.sum_cons] at hp1 hp2 ⊢
    simp only [cEnt, cData] at hp1 ⊢
    constructor <;> omega
  · rw [cSt_cons, gSt_cons]
    obtain ⟨c1, c2⟩ := stateD_count X hM (tok.2.getD 0 0)
    have := cD_leafB tok
    simp only [cEnt, cData]
    constructor <;> omega
  · rw [cSt_cons, gSt_cons]
    have := cD_leafB tok
    simp only [cEnt, cData, gData, cToks, cGaps, List.map_nil, List.sum_nil, List.length_nil]
    constructor <;> omega

/-! ## Bit bounds -/

/-- The naturals of a token lie below `2 ^ β`. -/
def OkTok (β : ℕ) (t : ExprToken) : Prop := t.1 < 2 ^ β ∧ ∀ x ∈ t.2, x < 2 ^ β

/-- The naturals of bent data lie below `2 ^ β`. -/
def OkData (β : ℕ) (D : BData) : Prop :=
  (∀ t ∈ D.1, OkTok β t) ∧ (∀ e ∈ D.2.1, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) ∧ ∀ x ∈ D.2.2, x < 2 ^ β

/-- The naturals of an entry lie below `2 ^ β`. -/
def OkEnt (β : ℕ) (e : BEntry) : Prop := OkData β e.1 ∧ OkD β e.2.1 ∧ e.2.2 < 2 ^ β

/-- **The naturals of a stack lie below `2 ^ β`.** -/
def OkSt (β : ℕ) (st : List BEntry) : Prop := ∀ e ∈ st, OkEnt β e

/-- The naturals of an input token lie below `2 ^ β`, and so does its length. -/
def okT (β : ℕ) (t : ExprToken) : Prop := t.1 < 2 ^ β ∧ (∀ x ∈ t.2, x < 2 ^ β) ∧ t.2.length < 2 ^ β

/-- **Bounds of the tables**: their entries lie below `2 ^ β`, and `9 < 2 ^ β`. -/
structure TBound (β : ℕ) : Prop where
  dual_lt : ∀ x ∈ X.dualT, x < 2 ^ β
  emb_lt : ∀ x ∈ X.embT, x < 2 ^ β
  bent_lt : ∀ x ∈ X.bentT, x < 2 ^ β
  out_lt : ∀ l ∈ X.outT, ∀ x ∈ l, x < 2 ^ β
  in_lt : ∀ l ∈ X.inT, ∀ x ∈ l, x < 2 ^ β
  nine_lt : 9 < 2 ^ β

variable {X}

/-- A bound `x < 2 ^ β` persists for larger `β`. -/
theorem lt_mono {β β' x : ℕ} (h : β ≤ β') (hx : x < 2 ^ β) : x < 2 ^ β' :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) h)

/-- A bound on the tables persists for larger bit widths. -/
theorem TBound.mono {β β' : ℕ} (hT : TBound X β) (h : β ≤ β') : TBound X β' :=
  ⟨fun x hx => lt_mono h (hT.dual_lt x hx), fun x hx => lt_mono h (hT.emb_lt x hx),
    fun x hx => lt_mono h (hT.bent_lt x hx), fun l hl x hx => lt_mono h (hT.out_lt l hl x hx),
    fun l hl x hx => lt_mono h (hT.in_lt l hl x hx), lt_mono h hT.nine_lt⟩

/-- Entries of a list table bounded by `2 ^ β` stay bounded under `getD`. -/
theorem getD_list_lt {β : ℕ} (T : List (List ℕ)) (h : ∀ l ∈ T, ∀ x ∈ l, x < 2 ^ β) (k : ℕ) :
    ∀ x ∈ T.getD k [], x < 2 ^ β := by
  intro x hx
  rw [List.getD_eq_getElem?_getD] at hx
  cases hk : T[k]? with
  | none => simp [hk] at hx
  | some l => rw [hk] at hx; exact h l (List.mem_of_getElem? hk) x hx

/-- The dual of a bounded letter is bounded. -/
theorem dualN_lt {β : ℕ} (hT : TBound X β) (a : ℕ) (_ha : a < 2 ^ β) : X.dualN a < 2 ^ β := by
  unfold BTables.dualN
  rw [List.getD_eq_getElem?_getD]
  cases h : X.dualT[a]? with
  | none => simp
  | some x => exact hT.dual_lt x (List.mem_of_getElem? h)

/-- Entries of a table bounded by `2 ^ β` stay bounded under `getD`. -/
theorem table_lt {β : ℕ} (T : List ℕ) (hT : ∀ x ∈ T, x < 2 ^ β) (k : ℕ) : T.getD k 0 < 2 ^ β :=
  getD_lt T hT k

/-- The input letter of a coupon is bounded. -/
theorem inA_lt {β : ℕ} (hT : TBound X β) (k : ℕ) : X.inA k < 2 ^ β := by
  unfold BTables.inA
  exact getD_lt _ (getD_list_lt X.inT hT.in_lt k) 0

/-- The numeric pair word of bounded letters is bounded. -/
theorem pairsWordN_ok {β : ℕ} (hT : TBound X β) (ps : List ℕ) (h : ∀ x ∈ ps, x < 2 ^ β) :
    ∀ x ∈ pairsWordN X ps, x < 2 ^ β := by
  intro x hx
  simp only [pairsWordN, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨b, hb, hx | hx⟩ := hx
  · rw [hx]; exact h b hb
  · rw [hx]; exact dualN_lt hT b (h b hb)

/-- The numeric gap word of bounded gaps is bounded. -/
theorem gapWordN_ok {β : ℕ} (hT : TBound X β) (G : Gaps) (fin : List ℕ)
    (hG : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) (hf : ∀ x ∈ fin, x < 2 ^ β) :
    ∀ x ∈ gapWordN X G fin, x < 2 ^ β := by
  intro x hx
  simp only [gapWordN, List.mem_append, List.mem_flatMap, List.mem_singleton] at hx
  rcases hx with ⟨e, he, hx | rfl⟩ | hx
  · exact pairsWordN_ok hT _ (hG e he).1 x hx
  · exact (hG e he).2
  · exact pairsWordN_ok hT _ hf x hx

/-- The numeric prefix of bounded data is bounded. -/
theorem prefixGapN_ok {β : ℕ} (ps : List ℕ) (G : Gaps) (fin : List ℕ) (hp : ∀ x ∈ ps, x < 2 ^ β)
    (hG : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) (hf : ∀ x ∈ fin, x < 2 ^ β) :
    (∀ e ∈ (prefixGapN ps G fin).1, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) ∧
      ∀ x ∈ (prefixGapN ps G fin).2, x < 2 ^ β := by
  cases G with
  | nil =>
    refine ⟨by simp [prefixGapN], fun x hx => ?_⟩
    simp only [prefixGapN, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hp x hx
    · exact hf x hx
  | cons e G =>
    obtain ⟨q, y⟩ := e
    refine ⟨fun e' he' => ?_, hf⟩
    simp only [prefixGapN, List.mem_cons] at he'
    rcases he' with rfl | he'
    · refine ⟨fun x hx => ?_, (hG (q, y) List.mem_cons_self).2⟩
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hp x hx
      · exact (hG (q, y) List.mem_cons_self).1 x hx
    · exact hG e' (List.mem_cons_of_mem _ he')

/-- The numeric attachment of bounded data is bounded. -/
theorem attachN_ok {β : ℕ} (ps V : List ℕ) (G : Gaps) (fin : List ℕ) (hp : ∀ x ∈ ps, x < 2 ^ β)
    (hV : ∀ x ∈ V, x < 2 ^ β)
    (hG : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) (hf : ∀ x ∈ fin, x < 2 ^ β) :
    (∀ e ∈ (attachN ps V G fin).1, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) ∧
      ∀ x ∈ (attachN ps V G fin).2, x < 2 ^ β := by
  cases V with
  | nil => exact prefixGapN_ok ps G fin hp hG hf
  | cons v V =>
    refine ⟨fun e he => ?_, hf⟩
    simp only [attachN, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with (rfl | ⟨x, hx, rfl⟩) | he
    · exact ⟨hp, hV v (by simp)⟩
    · exact ⟨by simp, hV x (by simp [hx])⟩
    · exact hG e he

/-- A gap step of bounded data is bounded. -/
theorem gapStepN_ok {β : ℕ} (h9 : 9 < 2 ^ β) (l : List ℕ) (mid : ExprToken) (r : List ℕ)
    (hl : ∀ x ∈ l, x < 2 ^ β) (hm : OkTok β mid) (hr : ∀ x ∈ r, x < 2 ^ β) :
    ∀ t ∈ gapStepN l mid r, OkTok β t := by
  intro t ht
  simp only [gapStepN, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only; omega, hl⟩
  · exact hm
  · exact ⟨by dsimp only; omega, by simp⟩
  · exact ⟨by dsimp only; omega, hr⟩
  · exact ⟨by dsimp only; omega, by simp⟩

/-- Taking gaps keeps them bounded. -/
theorem gaps_take_ok {β : ℕ} {G : Gaps} (hG : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) (l : ℕ) :
    ∀ e ∈ G.take l, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β := fun e he => hG e (List.mem_of_mem_take he)

/-- Dropping gaps keeps them bounded. -/
theorem gaps_drop_ok {β : ℕ} {G : Gaps} (hG : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) (l : ℕ) :
    ∀ e ∈ G.drop l, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β := fun e he => hG e (List.mem_of_mem_drop he)

/-- The pair letters of a gap of a bounded list are bounded. -/
theorem gaps_get_ok {β : ℕ} {G : Gaps} (hG : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) (l : ℕ) :
    ∀ x ∈ (G[l]?.getD ([], 0)).1, x < 2 ^ β := by
  cases h : G[l]? with
  | none => simp
  | some e => exact (hG e (List.mem_of_getElem? h)).1

/-- A growth of bounded stack data is bounded. -/
theorem growD_ok {β : ℕ} (hT : TBound X β) (D : BData) (l k : ℕ) (hD : OkData β D) :
    OkData β (growD X D l k) := by
  obtain ⟨h1, h2, h3⟩ := hD
  have h9 := hT.nine_lt
  have ha := inA_lt hT k
  have hda := dualN_lt hT _ ha
  have hout := getD_list_lt X.outT hT.out_lt k
  have hb : X.bentN k < 2 ^ β := table_lt _ hT.bent_lt k
  have hps : ((D.2.1.drop l).headD ([], X.inA k)).1 = (D.2.1[l]?.getD ([], 0)).1 := headD_fst _ _ _
  have hp := gaps_get_ok h2 l
  have hpa : ∀ x ∈ (D.2.1[l]?.getD ([], 0)).1 ++ [X.inA k], x < 2 ^ β := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hp x hx
    · exact ha
  have hL := gapWordN_ok hT _ [] (gaps_take_ok h2 l) (by simp)
  have hR := gapWordN_ok hT _ _ (gaps_drop_ok h2 (l + 1)) h3
  have hPW := pairsWordN_ok hT _ hp
  have hA := attachN_ok _ (X.outN k) _ _ hpa hout (gaps_drop_ok h2 (l + 1)) h3
  have hw : ∀ (w : List ℕ), (∀ x ∈ w, x < 2 ^ β) → ∀ x ∈ gapWordN X (D.2.1.take l) [] ++
      pairsWordN X (D.2.1[l]?.getD ([], 0)).1 ++ w, x < 2 ^ β := by
    intro w hw x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hL x hx
    · exact hPW x hx
    · exact hw x hx
  have ok3 : OkTok β (3, []) := ⟨by omega, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [growD, hps, List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨⟨⟨⟨⟨⟨h1, ?_⟩, ok3⟩, ?_⟩, ok3⟩, ?_⟩, ok3⟩
    · exact gapStepN_ok h9 _ _ _ (hw [X.inA k] (by simpa using ha)) ⟨by omega, by simpa using hb⟩ hR
    · exact gapStepN_ok h9 _ _ _ (by simpa using hw [] (by simp)) ⟨by omega, by simpa using ha⟩
        (by
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (rfl | hx) | hx
          · exact hda
          · exact hout x hx
          · exact hR x hx)
    · exact gapStepN_ok h9 _ _ _ (hw [X.inA k] (by simpa using ha)) ⟨by omega, by simpa using hda⟩
        (by
          intro x hx
          simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hout x hx
          · exact hR x hx)
  · intro e he
    simp only [growD, hps, List.mem_append] at he
    rcases he with he | he
    · exact gaps_take_ok h2 l e he
    · exact hA.1 e he
  · have hps2 : (D.2.1[l]?.getD ([], X.inA k)).1 = (D.2.1[l]?.getD ([], 0)).1 := by
      cases D.2.1[l]? <;> rfl
    simpa [growD, hps, hps2] using hA.2

/-- A reading of bounded stack data is bounded. -/
theorem readD_ok {β : ℕ} (hT : TBound X β) (D : BData) (l a : ℕ) (ha : a < 2 ^ β) (hD : OkData β D) :
    OkData β (readD X D l a) := by
  obtain ⟨h1, h2, h3⟩ := hD
  have h9 := hT.nine_lt
  have hps : ((D.2.1.drop l).headD ([], a)).1 = (D.2.1[l]?.getD ([], 0)).1 := headD_fst _ _ _
  have hL := gapWordN_ok hT _ [] (gaps_take_ok h2 l) (by simp)
  have hR := gapWordN_ok hT _ _ (gaps_drop_ok h2 (l + 1)) h3
  have hPW := pairsWordN_ok hT _ (gaps_get_ok h2 l)
  refine ⟨?_, h2, h3⟩
  intro t ht
  simp only [readD, hps, List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · exact h1 t ht
  · refine gapStepN_ok h9 _ _ _ ?_ ⟨by omega, by simpa using ha⟩ hR t ht
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hL x hx
    · exact hPW x hx
  · simp at ht; subst ht; exact ⟨by omega, by simp⟩

/-- A juxtaposition of bounded stack data is bounded. -/
theorem juxD_ok {β : ℕ} (h9 : 9 < 2 ^ β) (D D' : BData) (hD : OkData β D) (hD' : OkData β D') :
    OkData β (juxD D D') := by
  obtain ⟨h1, h2, h3⟩ := hD
  obtain ⟨h1', h2', h3'⟩ := hD'
  have hp := prefixGapN_ok D.2.2 D'.2.1 D'.2.2 h3 h2' h3'
  refine ⟨?_, ?_, hp.2⟩
  · simp only [juxD, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨h1, h1'⟩, by dsimp only; omega, by simp⟩
  · intro e he
    simp only [juxD, List.mem_append] at he
    rcases he with he | he
    · exact h2 e he
    · exact hp.1 e he

/-- A composition of bounded stack data is bounded. -/
theorem compD_ok {β : ℕ} (hT : TBound X β) (D : BData) (d : BDesc) (hD : OkData β D) (hd : OkD β d) :
    OkData β (compD X D d) := by
  unfold compD
  split_ifs
  · exact growD_ok hT D _ _ hD
  · exact readD_ok hT D _ _ (getD_lt _ hd.2 1) hD
  · exact hD

/-- The stack data of a state coupon are bounded. -/
theorem stateD_ok {β : ℕ} (hT : TBound X β) (k : ℕ) : OkData β (stateD X k) := by
  have h9 := hT.nine_lt
  have he : X.embN k < 2 ^ β := table_lt _ hT.emb_lt k
  have hout := getD_list_lt X.outT hT.out_lt k
  refine ⟨?_, ?_, by simp [stateD]⟩
  · intro t ht
    simp only [stateD, List.mem_singleton] at ht
    subst ht
    exact ⟨by dsimp only; omega, by simpa using he⟩
  · intro e he'
    simp only [stateD, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    exact ⟨by simp, hout x hx⟩

/-- The description of a bounded token is bounded. -/
theorem okD_leafB {β : ℕ} (h9 : 9 < 2 ^ β) (tok : ExprToken) (h : okT β tok) : OkD β (leafB tok) := by
  obtain ⟨_, h2, h3⟩ := h
  have a := getD_lt tok.2 h2 0
  unfold leafB
  split_ifs
  · exact ⟨by dsimp only; omega, fun n hn => by simp only [List.mem_singleton] at hn; rw [hn]; exact a⟩
  · exact ⟨by dsimp only; omega, fun n hn => by simp only [List.mem_singleton] at hn; rw [hn]; exact h3⟩
  · exact ⟨by dsimp only; omega, fun n hn => by simp only [List.mem_singleton] at hn; rw [hn]; exact a⟩
  · exact ⟨by dsimp only; omega, by simp⟩

/-- A two-element list of bounded numbers is bounded. -/
theorem two_ok {β x y : ℕ} (hx : x < 2 ^ β) (hy : y < 2 ^ β) : ∀ n ∈ [x, y], n < 2 ^ β := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact hx
  · exact hy

/-- The tensor of bounded descriptions is bounded. -/
theorem okD_tensB {β : ℕ} (h9 : 9 < 2 ^ β) (df dg : BDesc) (hf : OkD β df) (hg : OkD β dg) :
    OkD β (tensB df dg) := by
  have f0 := getD_lt df.2 hf.2 0
  have f1 := getD_lt df.2 hf.2 1
  have g0 := getD_lt dg.2 hg.2 0
  unfold tensB
  split_ifs
  · exact ⟨by dsimp only; omega, two_ok f0 g0⟩
  · exact ⟨by dsimp only; omega, two_ok f0 g0⟩
  · exact ⟨by dsimp only; omega, two_ok f0 f1⟩
  · exact ⟨by dsimp only; omega, two_ok f0 f1⟩
  · exact ⟨by dsimp only; omega, by simp⟩

/-- Bounded stack data stay bounded for larger bit widths. -/
theorem okData_mono {β β' : ℕ} (h : β ≤ β') {D : BData} (hD : OkData β D) : OkData β' D := by
  obtain ⟨h1, h2, h3⟩ := hD
  exact ⟨fun t ht => ⟨lt_mono h (h1 t ht).1, fun x hx => lt_mono h ((h1 t ht).2 x hx)⟩,
    fun e he => ⟨fun x hx => lt_mono h ((h2 e he).1 x hx), lt_mono h (h2 e he).2⟩,
    fun x hx => lt_mono h (h3 x hx)⟩

/-- Bounded stack entries stay bounded for larger bit widths. -/
theorem okEnt_mono {β β' : ℕ} (h : β ≤ β') {e : BEntry} (he : OkEnt β e) : OkEnt β' e :=
  ⟨okData_mono h he.1, okD_mono' h he.2.1, lt_mono h he.2.2⟩

/-- Bounded stacks stay bounded for larger bit widths. -/
theorem okSt_mono {β β' : ℕ} (h : β ≤ β') {st : List BEntry} (hs : OkSt β st) : OkSt β' st :=
  fun e he => okEnt_mono h (hs e he)

/-- The empty stack entry is bounded. -/
theorem okEnt_empty (β : ℕ) : OkEnt β emptyE :=
  ⟨⟨by simp [emptyE], by simp [emptyE], by simp [emptyE]⟩, ⟨Nat.two_pow_pos β, by simp [emptyE]⟩,
    Nat.two_pow_pos β⟩

/-- The first two entries and the rest of a bounded stack are bounded. -/
theorem stack_ok {β : ℕ} {st : List BEntry} (h : OkSt β st) :
    OkEnt β (st[0]?.getD emptyE) ∧ OkEnt β (st[1]?.getD emptyE) ∧ OkSt β (st.drop 2) := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact ⟨okEnt_empty β, okEnt_empty β, by simp [OkSt]⟩
  · exact ⟨h a (by simp), okEnt_empty β, by simp [OkSt]⟩
  · exact ⟨h a (by simp), h b (by simp), fun e he => h e (by simp at he ⊢; right; right; exact he)⟩

/-- **The token step keeps the naturals below the next power.** -/
theorem bstep_ok {β : ℕ} (hT : TBound X β) (st : List BEntry) (tok : ExprToken) (hs : OkSt β st)
    (ht : okT β tok) : OkSt (β + 1) (bstep X st tok) := by
  obtain ⟨he0, he1, hrest⟩ := stack_ok hs
  have h9 := hT.nine_lt
  have hp : 2 ^ (β + 1) = 2 * 2 ^ β := by rw [pow_succ]; ring
  have hle : β ≤ β + 1 := by omega
  unfold bstep
  split_ifs with h3 h4 h0
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨okData_mono hle (compD_ok hT _ _ he1.1 he0.2.1), ⟨by dsimp only; omega, ?_⟩, ?_⟩
      · intro n hn; simp only [List.mem_singleton] at hn; subst hn; have := he1.2.2; omega
      · have := he1.2.2; have := he0.2.2; dsimp only; omega
    · exact okEnt_mono hle (hrest e he)
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨okData_mono hle (juxD_ok h9 _ _ he1.1 he0.1), okD_mono' hle (okD_tensB h9 _ _ he1.2.1 he0.2.1),
        by have := he1.2.2; have := he0.2.2; dsimp only; omega⟩
    · exact okEnt_mono hle (hrest e he)
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨okData_mono hle (stateD_ok hT _), okD_mono' hle (okD_leafB h9 tok ht), by dsimp only; omega⟩
    · exact okEnt_mono hle (hs e he)
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨⟨by simp, by simp, by simp⟩, okD_mono' hle (okD_leafB h9 tok ht), by dsimp only; omega⟩
    · exact okEnt_mono hle (hs e he)

/-! ## Sizes -/

/-- The encoding size of a bounded token is linear in its count and the bit width. -/
theorem tok_size_le {β : ℕ} (t : ExprToken) (h : OkTok β t) : BitEncoding.size TKB t ≤ 4 * cTok t * (β + 2) := by
  rw [prodBitEncoding_size]
  have := nat_size_le h.1
  have := natList_size_le t.2 h.2
  simp only [cTok]
  nlinarith

/-- The encoding size of a list of bounded tokens is linear in its count and the bit width. -/
theorem toks_size_le {β : ℕ} (ts : List ExprToken) (h : ∀ t ∈ ts, OkTok β t) :
    BitEncoding.size TL ts ≤ 8 * (cToks ts + 1) * (β + 2) := by
  rw [list_size]
  have hx : (ts.map fun t => BitEncoding.size TKB t + 1).sum ≤ (ts.map fun t => 4 * (β + 2) * (cTok t + 1)).sum :=
    sum_le_sum_map _ _ _ fun t ht => by have := tok_size_le t (h t ht); nlinarith
  rw [List.sum_map_mul_left] at hx
  simp only [cToks]
  nlinarith

/-- The encoding size of a bounded gap is linear in its length and the bit width. -/
theorem gap_size_le {β : ℕ} (e : List ℕ × ℕ) (h1 : ∀ x ∈ e.1, x < 2 ^ β) (h2 : e.2 < 2 ^ β) :
    BitEncoding.size GP e ≤ 4 * (e.1.length + 3) * (β + 2) := by
  rw [prodBitEncoding_size]
  have := natList_size_le e.1 h1
  have := nat_size_le h2
  nlinarith

/-- The encoding size of a bounded gap list is linear in its count and the bit width. -/
theorem gaps_size_le {β : ℕ} (G : Gaps) (h : ∀ e ∈ G, (∀ x ∈ e.1, x < 2 ^ β) ∧ e.2 < 2 ^ β) :
    BitEncoding.size GE G ≤ 16 * (cGaps G + 1) * (β + 2) := by
  rw [list_size]
  have hx : (G.map fun e => BitEncoding.size GP e + 1).sum ≤
      (G.map fun e => 4 * (β + 2) * (e.1.length + 3) + 1).sum :=
    sum_le_sum_map _ _ _ fun e he => by have := gap_size_le e (h e he).1 (h e he).2; nlinarith
  have hs : (G.map fun e => 4 * (β + 2) * (e.1.length + 3) + 1).sum ≤
      (G.map fun e => 4 * (β + 2) * (e.1.length + 3)).sum + (G.map fun e => e.1.length + 3).sum := by
    rw [List.sum_map_add] ; exact Nat.add_le_add_left (List.sum_le_sum fun e _ => by omega) _
  rw [List.sum_map_mul_left] at hs
  simp only [cGaps]
  generalize (G.map fun e => BitEncoding.size GP e + 1).sum = A at hx ⊢
  generalize (G.map fun e => 4 * (β + 2) * (e.1.length + 3) + 1).sum = S at hx hs
  generalize (G.map fun e => e.1.length + 3).sum = C at hs ⊢
  nlinarith

/-- The encoding size of bounded stack data is linear in its count and the bit width. -/
theorem data_size_le {β : ℕ} (D : BData) (h : OkData β D) : BitEncoding.size DE D ≤ 64 * cData D * (β + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [prodBitEncoding_size, prodBitEncoding_size]
  have := toks_size_le D.1 h1
  have := gaps_size_le D.2.1 h2
  have := natList_size_le D.2.2 h3
  simp only [cData, gData]
  nlinarith

/-- The encoding size of a bounded stack entry is linear in its count and the bit width. -/
theorem ent_size_le {β : ℕ} (e : BEntry) (h : OkEnt β e) : BitEncoding.size EB e ≤ 256 * cEnt e * (β + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : BitEncoding.size EB e = 2 * BitEncoding.size DE e.1 + 1 +
      BitEncoding.size (prodBitEncoding DB NB) e.2 := prodBitEncoding_size _ _ _
  have e2 : BitEncoding.size (prodBitEncoding DB NB) e.2 = 2 * BitEncoding.size DB e.2.1 + 1 +
      BitEncoding.size NB e.2.2 := prodBitEncoding_size _ _ _
  have := data_size_le e.1 h1
  have := desc_size_le e.2.1 h2
  have := nat_size_le h3
  simp only [cEnt]
  rw [e1, e2]
  nlinarith

/-- **The size of a stack of the bent printer** is at most a constant times its count times its
bit bound. -/
theorem stackSize_le {β : ℕ} (st : List BEntry) (h : OkSt β st) :
    BitEncoding.size SB st ≤ 512 * cSt st * (β + 2) := by
  rw [list_size]
  have hx : (st.map fun e => BitEncoding.size EB e + 1).sum ≤ (st.map fun e => 256 * (β + 2) * (cEnt e + 1)).sum :=
    sum_le_sum_map _ _ _ fun e he => by have := ent_size_le e (h e he); nlinarith
  rw [List.sum_map_mul_left] at hx
  simp only [cSt]
  nlinarith

/-- The count of a token is at most its encoding size. -/
theorem cTok_le (t : ExprToken) : cTok t ≤ BitEncoding.size TKB t := by
  rw [prodBitEncoding_size]
  have := len_le_size NB t.2
  simp only [cTok]; omega

/-- The count of a token list is at most its encoding size. -/
theorem cToks_le (ts : List ExprToken) : cToks ts ≤ BitEncoding.size TL ts := by
  rw [list_size]
  have : (ts.map fun t => cTok t + 1).sum ≤ (ts.map fun t => BitEncoding.size TKB t + 1).sum :=
    List.sum_le_sum fun t _ => by have := cTok_le t; omega
  simp only [cToks]; omega

/-- The count of a gap list is at most its encoding size. -/
theorem cGaps_le (G : Gaps) : cGaps G ≤ BitEncoding.size GE G := by
  rw [list_size]
  have : (G.map fun e => e.1.length + 3).sum ≤ (G.map fun e => BitEncoding.size GP e + 1).sum :=
    List.sum_le_sum fun e _ => by
      rw [prodBitEncoding_size]; have := len_le_size NB e.1; omega
  simp only [cGaps]; omega

/-- The count of a stack entry is at most its encoding size. -/
theorem cEnt_le (e : BEntry) : cEnt e ≤ BitEncoding.size EB e := by
  have e1 : BitEncoding.size EB e = 2 * BitEncoding.size DE e.1 + 1 +
      BitEncoding.size (prodBitEncoding DB NB) e.2 := prodBitEncoding_size _ _ _
  have e2 : BitEncoding.size (prodBitEncoding DB NB) e.2 = 2 * BitEncoding.size DB e.2.1 + 1 +
      BitEncoding.size NB e.2.2 := prodBitEncoding_size _ _ _
  have e3 : BitEncoding.size DE e.1 = 2 * BitEncoding.size TL e.1.1 + 1 +
      BitEncoding.size (prodBitEncoding GE NL) e.1.2 := prodBitEncoding_size _ _ _
  have e4 : BitEncoding.size (prodBitEncoding GE NL) e.1.2 = 2 * BitEncoding.size GE e.1.2.1 + 1 +
      BitEncoding.size NL e.1.2.2 := prodBitEncoding_size _ _ _
  have e5 : BitEncoding.size DB e.2.1 = 2 * BitEncoding.size NB e.2.1.1 + 1 +
      BitEncoding.size NL e.2.1.2 := prodBitEncoding_size _ _ _
  rw [e1, e2, e3, e4, e5]
  have := cToks_le e.1.1
  have := cGaps_le e.1.2.1
  have := len_le_size NB e.1.2.2
  have := len_le_size NB e.2.1.2
  simp only [cEnt, cData, gData, cD]
  omega

/-- The count of a stack is at most its encoding size. -/
theorem cSt_le (st : List BEntry) : cSt st ≤ BitEncoding.size SB st := by
  rw [list_size]
  have : (st.map fun e => cEnt e + 1).sum ≤ (st.map fun e => BitEncoding.size EB e + 1).sum :=
    List.sum_le_sum fun e _ => by have := cEnt_le e; omega
  simp only [cSt]; omega

/-- The gap count of a stack is at most its count. -/
theorem gSt_le_cSt (st : List BEntry) : gSt st ≤ cSt st := by
  unfold gSt cSt
  have : (st.map fun e => gData e.1).sum ≤ (st.map fun e => cEnt e + 1).sum :=
    List.sum_le_sum fun e _ => by unfold cEnt cData; omega
  omega

/-! ## Along a word of tokens -/

/-- Bounded tokens stay bounded for larger bit widths. -/
theorem okT_mono {β β' : ℕ} (h : β ≤ β') {t : ExprToken} (ht : okT β t) : okT β' t :=
  ⟨lt_mono h ht.1, fun x hx => lt_mono h (ht.2.1 x hx), lt_mono h ht.2.2⟩

/-- **The bounds along a word of tokens.** -/
theorem fold_bounds {M Λ : ℕ} (hM : OutBound X M) : ∀ (cs : List ExprToken) (st : List BEntry) (β : ℕ),
    TBound X β → OkSt β st → (∀ t ∈ cs, okT β t ∧ t.2.length ≤ Λ) →
      OkSt (β + cs.length) (cs.foldl (bstep X) st) ∧
      gSt (cs.foldl (bstep X) st) ≤ gSt st + (3 * M + 4) * cs.length ∧
      cSt (cs.foldl (bstep X) st) ≤
        cSt st + cs.length * (18 * (gSt st + (3 * M + 4) * cs.length) + 5 * M + 100 + Λ)
  | [], st, β, _, hs, _ => by simpa using hs
  | t :: cs, st, β, hT, hs, hi => by
    have hok := bstep_ok hT st t hs (hi t (by simp)).1
    obtain ⟨hc, hg⟩ := bstep_count X hM st t
    have hΛ := (hi t (by simp)).2
    obtain ⟨r1, r2, r3⟩ := fold_bounds hM cs (bstep X st t) (β + 1) (hT.mono (by omega)) hok
      (fun t' ht' => ⟨okT_mono (by omega) (hi t' (by simp [ht'])).1, (hi t' (by simp [ht'])).2⟩)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [show β + (cs.length + 1) = β + 1 + cs.length by ring]; exact r1, by nlinarith, ?_⟩
    have : cs.length * (18 * (gSt (bstep X st t) + (3 * M + 4) * cs.length) + 5 * M + 100 + Λ) ≤
        cs.length * (18 * (gSt st + (3 * M + 4) * (cs.length + 1)) + 5 * M + 100 + Λ) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- Every stack is bounded by its own encoding size. -/
theorem okSt_size (st : List BEntry) : OkSt (BitEncoding.size SB st) st := by
  intro e he
  have he' := mem_size_le EB he
  have e1 : BitEncoding.size EB e = 2 * BitEncoding.size DE e.1 + 1 +
      BitEncoding.size (prodBitEncoding DB NB) e.2 := prodBitEncoding_size _ _ _
  have e2 : BitEncoding.size (prodBitEncoding DB NB) e.2 = 2 * BitEncoding.size DB e.2.1 + 1 +
      BitEncoding.size NB e.2.2 := prodBitEncoding_size _ _ _
  have e3 : BitEncoding.size DE e.1 = 2 * BitEncoding.size TL e.1.1 + 1 +
      BitEncoding.size (prodBitEncoding GE NL) e.1.2 := prodBitEncoding_size _ _ _
  have e4 : BitEncoding.size (prodBitEncoding GE NL) e.1.2 = 2 * BitEncoding.size GE e.1.2.1 + 1 +
      BitEncoding.size NL e.1.2.2 := prodBitEncoding_size _ _ _
  have e5 : BitEncoding.size DB e.2.1 = 2 * BitEncoding.size NB e.2.1.1 + 1 +
      BitEncoding.size NL e.2.1.2 := prodBitEncoding_size _ _ _
  refine ⟨⟨fun t ht => ?_, fun g hg => ?_, fun x hx => ?_⟩, ⟨lt_pow_size (by omega), fun n hn => ?_⟩,
    lt_pow_size (by omega)⟩
  · have ht' := mem_size_le TKB ht
    have et : BitEncoding.size TKB t = 2 * BitEncoding.size NB t.1 + 1 + BitEncoding.size NL t.2 :=
      prodBitEncoding_size _ _ _
    exact ⟨lt_pow_size (by omega), fun x hx => lt_pow_size (by have := mem_size_le NB hx; omega)⟩
  · have hg' := mem_size_le GP hg
    have eg : BitEncoding.size GP g = 2 * BitEncoding.size NL g.1 + 1 + BitEncoding.size NB g.2 :=
      prodBitEncoding_size _ _ _
    exact ⟨fun x hx => lt_pow_size (by have := mem_size_le NB hx; omega), lt_pow_size (by omega)⟩
  · exact lt_pow_size (by have := mem_size_le NB hx; omega)
  · exact lt_pow_size (by have := mem_size_le NB hn; omega)

/-- A token in a list is bounded by the encoding size of the list, and so is its number of arguments. -/
theorem okT_size {entries : List ExprToken} {t : ExprToken} (h : t ∈ entries) :
    okT (BitEncoding.size TKL entries) t ∧ t.2.length ≤ BitEncoding.size TKL entries := by
  have hs := mem_size_le TKB h
  have et : BitEncoding.size TKB t = 2 * BitEncoding.size NB t.1 + 1 + BitEncoding.size NL t.2 :=
    prodBitEncoding_size _ _ _
  have hl := len_le_size NB t.2
  refine ⟨⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega), ?_⟩, by omega⟩
  calc t.2.length < 2 ^ t.2.length := Nat.lt_two_pow_self
    _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Every intermediate stack of the bent printer is polynomial in the input.** -/
theorem bstep_prefixBound {M tb : ℕ} (hM : OutBound X M) (hT : TBound X tb) :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound SB TKB
      (fun p => bstep X p.1 p.2) (monomialMajorant (512 * (200 + 60 * M) * (tb + 8)) 3) := by
  intro st entries consumed remaining hsplit
  change BitEncoding.size SB (consumed.foldl (bstep X) st) ≤ _
  subst hsplit
  set Y := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding SB TKB).size (st, consumed ++ remaining)
  have hY : Y = 2 * BitEncoding.size SB st + 1 + (listBitEncoding TKB).size (consumed ++ remaining) :=
    prodBitEncoding_size _ _ _
  set E := (listBitEncoding TKB).size (consumed ++ remaining)
  set B := max (BitEncoding.size SB st) (max E (max tb 4))
  have hB4 : 4 ≤ B := by omega
  obtain ⟨hok, -, hc⟩ := fold_bounds (Λ := E) hM consumed st B (hT.mono (by omega))
    (okSt_mono (by omega) (okSt_size st))
    (fun t ht => ⟨okT_mono (by omega) (okT_size (List.mem_append_left remaining ht)).1,
      (okT_size (List.mem_append_left remaining ht)).2⟩)
  have hsz := stackSize_le _ hok
  have hcS := cSt_le st
  have hgS := gSt_le_cSt st
  have ht : consumed.length ≤ E := by
    have := length_le_listBitEncodingSize TKB (consumed ++ remaining)
    rw [List.length_append] at this
    omega
  rw [monomialMajorant_eval]
  set x := Y + 1
  have hx1 : 1 ≤ x := by omega
  have hcSx : cSt st ≤ x := by omega
  have hgSx : gSt st ≤ x := by omega
  have htx : consumed.length ≤ x := by omega
  have hEx : E ≤ x := by omega
  have hBx : B + consumed.length + 2 ≤ (tb + 8) * x := by
    have : B ≤ x + tb + 4 := by omega
    have : tb ≤ tb * x := Nat.le_mul_of_pos_right _ hx1
    rw [Nat.add_mul]
    omega
  have hcf : cSt (consumed.foldl (bstep X) st) ≤ (200 + 60 * M) * x ^ 2 := by
    have h1 : consumed.length * (18 * (gSt st + (3 * M + 4) * consumed.length) + 5 * M + 100 + E) ≤
        x * (18 * (x + (3 * M + 4) * x) + 5 * M + 100 + x) :=
      Nat.mul_le_mul htx (by have := Nat.mul_le_mul_left (3 * M + 4) htx; nlinarith)
    have h3 : x ≤ x ^ 2 := by nlinarith
    have h4 : M * x ≤ M * x ^ 2 := Nat.mul_le_mul_left M h3
    have h2 : x * (18 * (x + (3 * M + 4) * x) + 5 * M + 100 + x) ≤ (199 + 59 * M) * x ^ 2 := by nlinarith
    nlinarith
  calc BitEncoding.size SB (consumed.foldl (bstep X) st)
      ≤ 512 * cSt (consumed.foldl (bstep X) st) * (B + consumed.length + 2) := hsz
    _ ≤ 512 * ((200 + 60 * M) * x ^ 2) * ((tb + 8) * x) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hcf) hBx
    _ = 512 * (200 + 60 * M) * (tb + 8) * x ^ 3 := by ring

/-- The bent printer's token step as a fold with its size envelope. -/
def bentFoldProgram {M tb : ℕ} (hM : OutBound X M) (hT : TBound X tb) :
    Program (List BEntry × List ExprToken) (List BEntry)
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding SB TKB) SB :=
  threadedListFold SB TKB (bstepProgram X) (512 * (200 + 60 * M) * (tb + 8)) 3 (by
    have h : (bstepProgram X).run = fun p => bstep X p.1 p.2 := funext fun p => by
      rcases p with ⟨st, tok⟩
      exact bstepProgram_run X st tok
    rw [h]
    exact bstep_prefixBound hM hT)

/-- The folding program computes the stack reading. -/
theorem bentFoldProgram_run {M tb : ℕ} (hM : OutBound X M) (hT : TBound X tb) (st : List BEntry)
    (items : List ExprToken) : (bentFoldProgram hM hT).run (st, items) = items.foldl (bstep X) st := by
  unfold bentFoldProgram
  rw [threadedListFold_run]
  induction items generalizing st with
  | nil => rfl
  | cons it items ih =>
    rw [List.foldl_cons, ← ih]
    change SymPlGH.Complexity.TM2ThreadedListFold.foldWords _ ((bstepProgram X).run (st, it), items) = _
    rw [bstepProgram_run]

end BentFold

end SymPlGH.Evaluation.Odd.Record
