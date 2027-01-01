module

public import SymPlGH.Paper.Section14PlusHidFollow
public import SymPlGH.Paper.Section14RecordPlusRunsChainExtraStarts

/-!
# The name of the run at a turn index from the search for the start of its run (Lemma 14.55 (b), Lemmas 14.23,
14.47)

The carrier of the turn coordinate of index `m` is computed from the numbers of the turn coordinates of the leaves
(`carAt`, `carAt_eq`), without listing the letters of the ports. The search for the normalised start of the run through
the carrier (`Record.srcWalk`: the search for the letter and the reader after a transport) jumps over the ribbons with
ribbon edges. When it returns a start, the turn index is read (`PlusHidTurnOK`), and the name of the run at the index is
the image of the slot of the code of the variable of the start under the list of the value of the chain from the start
(`plusHidValR`, `plusHidValR_eq`), when every run has one start.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## The carrier of a turn index from the numbers of the leaves -/

/-- The number of the turn coordinates of a leaf, from its token. -/
def leafCnt (lens : List ℕ) (q : LInfo) : ℕ :=
  if q.2.1.1 = 4 ∨ q.2.1.1 = 5 then lens.getD q.2.1.2.2.1.1 0 + lens.getD q.2.1.2.2.1.1 0
  else if q.2.1.1 = 2 then 1 else 0

/-- The carrier of the turn coordinate `k` of a leaf, from its token. -/
def leafCarAt (lens : List ℕ) (q : LInfo) (k : ℕ) : ℕ × ℕ :=
  if q.2.1.1 = 4 then
    (if k < lens.getD q.2.1.2.2.1.1 0 then (q.1, k) else (q.1, lens.getD q.2.1.2.2.1.1 0 +
      lens.getD q.2.1.2.2.1.1 0 - 1 - k))
  else if q.2.1.1 = 5 then
    (if k < lens.getD q.2.1.2.2.1.1 0 then (q.1, lens.getD q.2.1.2.2.1.1 0 - 1 - k)
      else (q.1, k - lens.getD q.2.1.2.2.1.1 0))
  else (q.1, lens.getD q.2.1.2.2.1.1 0)

/-- **The carrier of the turn index `m`** among the leaves: the leaf whose turn coordinates contain `m`. -/
def carAt (lens : List ℕ) : List LInfo → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | q :: qs, m => if m < leafCnt lens q then some (leafCarAt lens q m) else carAt lens qs (m - leafCnt lens q)

theorem length_leafCarT (lens : List ℕ) (q : LInfo) : (leafCarT lens q).length = leafCnt lens q := by
  unfold leafCarT leafCnt
  split_ifs <;> simp_all

theorem getElem?_leafCarT (lens : List ℕ) (q : LInfo) (k : ℕ) (hk : k < leafCnt lens q) :
    (leafCarT lens q)[k]? = some (leafCarAt lens q k) := by
  unfold leafCarT leafCarAt
  unfold leafCnt at hk
  generalize lens.getD q.2.1.2.2.1.1 0 = n at hk ⊢
  by_cases h4 : q.2.1.1 = 4
  · simp only [h4, ↓reduceIte, true_or] at hk ⊢
    by_cases hkn : k < n
    · rw [if_pos hkn, List.getElem?_append_left (by simpa using hkn)]
      simp [hkn]
    · rw [if_neg hkn, List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (by omega : n - 1 - (k - n) < n),
        Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  · by_cases h5 : q.2.1.1 = 5
    · simp only [h4, h5, show ((5 : ℕ) = 4) = False by decide, ↓reduceIte, or_true] at hk ⊢
      by_cases hkn : k < n
      · rw [if_pos hkn, List.getElem?_append_left (by simpa using hkn), List.getElem?_reverse (by simpa using hkn)]
        simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (by omega : n - 1 - k < n),
          Option.map_some]
      · rw [if_neg hkn, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_reverse, List.length_map, List.length_range, List.getElem?_map,
          List.getElem?_range (by omega : k - n < n), Option.map_some]
    · by_cases h2 : q.2.1.1 = 2
      · simp only [h4, h5, h2, show ((2 : ℕ) = 4) = False by decide, show ((2 : ℕ) = 5) = False by decide,
          ↓reduceIte, or_self] at hk ⊢
        obtain rfl : k = 0 := by omega
        rfl
      · simp only [h4, h5, h2, ↓reduceIte, or_self] at hk
        omega

/-- **The carrier of the turn index `m` is the entry `m` of the carriers of the leaves.** -/
theorem carAt_eq (lens : List ℕ) : ∀ (qs : List LInfo) (m : ℕ), carAt lens qs m = (qs.flatMap (leafCarT lens))[m]?
  | [], m => by simp [carAt]
  | q :: qs, m => by
      rw [carAt, List.flatMap_cons]
      split_ifs with hm
      · rw [List.getElem?_append_left (by rw [length_leafCarT]; exact hm), getElem?_leafCarT lens q _ hm]
      · rw [List.getElem?_append_right (by rw [length_leafCarT]; omega), length_leafCarT, carAt_eq lens qs]


/-! ## The name at a turn index from the search for the start of its run -/

section Route

attribute [local instance] Classical.propDecidable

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

variable (Cp) in
/-- **The carrier of the turn index `m`** of the text of a record, from the numbers of the turn coordinates of its
leaves. -/
def plusHidCarR (r : Record) (m : ℕ) : Option (ℕ × ℕ) :=
  carAt (wordLens (runWs X Cp r)) (searchLeaves (runText X Cp r).tokens) m

variable (Cp) in
/-- **The search for the normalised start of the run through a letter**: the search for the letter, then the reader
after a transport for a cut start. -/
def plusHidSW (r : Record) (x₁ : ℕ × ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  (Record.letterWalk 𝐂 𝐊 r x₁).bind (Record.normStart 𝐂 𝐊 r)

variable (Cp) in
/-- **The turn index `m` is read**: it has a carrier, and the search finds the normalised start of the run through
the carrier. -/
def PlusHidTurnOK (r : Record) (m : ℕ) : Prop :=
  ∃ x₁, plusHidCarR X Cp r m = some x₁ ∧ (plusHidSW X Cp r x₁).isSome

variable (Cp) in
/-- **The name of the run at the turn index `m`** from the search for the start of its run: the image of the slot of the
code of the variable of the start, at its kind, under the list of the value of the chain from the start; the code of
`1` without a carrier, `0` without a start. -/
def plusHidValR (r : Record) (y : List (Fin 𝐝)) (kinds : List (Fin ((𝐓𝐃).letters + 1))) (x0 : 𝐒𝐥) (m : ℕ) : Fin 𝐝 :=
  match plusHidCarR X Cp r m with
  | none => 𝐜𝐨𝐝𝐞 1
  | some x₁ =>
      match plusHidSW X Cp r x₁ with
      | none => ⟨0, Fin.pos (𝐜𝐨𝐝𝐞 1)⟩
      | some w => ⟨((listHom (concHτ X).act (concHτ X).mul (Record.startVal 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r y w.2))
          (plusReaderSlot X (kinds.getD (Record.startLabel 𝐂 𝐊 r w.1) 0,
            y.getD (Record.startLabel 𝐂 𝐊 r w.1) (𝐜𝐨𝐝𝐞 1), x0))).2.val % 𝐝, Nat.mod_lt _ (Fin.pos (𝐜𝐨𝐝𝐞 1))⟩

variable {X}

theorem plusHidCarR_eq {r : Record} {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps)) (m : ℕ) :
    plusHidCarR X Cp r m = plusHidCarrier (runWs X Cp r) (runText X Cp r) m := by
  rw [plusHidCarR, carAt_eq, hidCarriers_info, plusHidCarrier_eq hE]

set_option maxHeartbeats 8000000 in
/-- **The slot of the code of a variable at its kind follows the move along a chain from its reader** (Lemma 14.55
(b)): on `Inv`, at a letter of the reader of `v` with the typed letter `a`, when the move `φ` follows `Φ` from `a`, the
number of the image under `Φ` of the slot of the code of `v` at the kind of `v` is the move of the slot of `v`. -/
theorem plusHid_slot_follow {r : Record} {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps))
    (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf 𝐗 (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) hE words z) {x₀ : ℕ × ℕ} {v : ℕ}
    (hv : (x₀, v) ∈ varLetters (runText X Cp r) 0 0) {a a' : Fin (𝐓𝐃).letters}
    (ha : LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) (outPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) 𝐗 (runWs X Cp r) 1
      (runText X Cp r) 0 x₀ a)
    {φ : Equiv.Perm ℕ} {Φ : Equiv.Perm (Σ s, Fin ((𝐓𝐃).slots s))} (hF : Follows φ Φ a a') (x0 : 𝐒𝐥) :
    (Φ (plusReaderSlot X ((List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex).getD v 0,
        (List.ofFn (plusCodes (runWs X Cp r) hE z)).getD v (𝐜𝐨𝐝𝐞 1), x0))).2.val =
      φ (slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v) := by
  letI : (plusTDatum X (routeTyping X) (concExtra X)).PrincipalReaders := concPrincipal X
  set y := List.ofFn (plusCodes (runWs X Cp r) hE z) with hy_def
  obtain ⟨hvp, a'', hkind, hvk, hrc⟩ := plusVarKind hE hv ha
  have hrange := (plusCodes_readsRange hz).2 v a'' hvk
  have hyv : y[v]? = some (plusCodes (runWs X Cp r) hE z ⟨v, hvp⟩) := by
    rw [hy_def, List.getElem?_ofFn]; simp [hvp]
  rw [hyv] at hrange
  simp only [Option.map_some, Option.getD_some] at hrange
  set n := plusCodes (runWs X Cp r) hE z ⟨v, hvp⟩ with hn_def
  have hna : (n : ℕ) < (𝐓𝐃).readerCount a := by rw [hrc]; exact hrange
  have hns : (n : ℕ) < (𝐓𝐃).slots ((𝐓𝐃).letterSort a) := (𝐓𝐃).readerCount_eq_slots a ▸ hna
  have hsv : slotVal y v = n := by unfold slotVal; rw [hyv]; rfl
  have hyd : y.getD v (𝐜𝐨𝐝𝐞 1) = n := by rw [List.getD_eq_getElem?_getD, hyv]; rfl
  have hkd : (List.ofFn fun j : Fin ps.length =>
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex).getD v 0 = a.succ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hvp, hkind, LabShape.kindIndex]
  have hslot : plusReaderSlot X (a.succ, n, x0) = ⟨(𝐓𝐃).letterSort a, ⟨n, hns⟩⟩ := by
    unfold plusReaderSlot
    simp only [Expr.kindShape_succ, dite_eq_left_of_eq_true (eq_true hna)]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ((𝐓𝐃).readerSlot_val a _)))
  rw [hkd, hyd, hslot, hsv]
  obtain ⟨hlt, heq⟩ := hF n hns
  exact congrArg (fun p => (p.2 : ℕ)) heq

variable (S : Section14Concrete X Cp)

set_option maxHeartbeats 8000000 in
/-- **The name of the run at a read turn index is read off the search for the start of its run** (Lemma 14.55 (b),
Lemmas 14.23 and 14.47): at a closed record of the run whose text closes and whose runs have one start, on `Inv`, at a
turn index `m` that is read (`PlusHidTurnOK`), the name from the search is the turn of the chains at `m`. -/
theorem plusHidValR_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps))
    (hone : PlusOneStart X (runWs X Cp r) (runText X Cp r)) (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf 𝐗 (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) hE words z) (x0 : 𝐒𝐥) {m : ℕ} (hok : PlusHidTurnOK X Cp r m) :
    plusHidValR X Cp r (List.ofFn (plusCodes (runWs X Cp r) hE z))
        (List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex) x0 m =
      ((plusDiscTurns (runWs X Cp r) hE z)[m]?).getD (𝐜𝐨𝐝𝐞 1) := by
  letI : (plusTDatum X (routeTyping X) (concExtra X)).PrincipalReaders := concPrincipal X
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hcov := hplus.covered
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hn0 : 0 < (concreteCat X).n0 r.program := by
    rw [n0_eq_flatD hf, length_flatD]
    omega
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r) (Record.plusD 𝐂 𝐊 r) :=
    letTyped_of_expandVars _ _ _ hE
  have hσ : ∀ x', (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x')) *
      (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x') = 1 :=
    plusLifts_mate X (routeTyping X) (concExtra X)
  have hdualL : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (x' : Letter),
      (concTL X).lo ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x') * l)
        ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x')) =
      (plusTDatum X (routeTyping X) (concExtra X)).dual
        ((concTL X).lo l ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x')) :=
    fun l x' => plusLifts_dual X (routeTyping X) (concExtra X) l x'
  have hds : ∀ b, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTDatum X (routeTyping X) (concExtra X)).dual b) = (plusTDatum X (routeTyping X) (concExtra X)).letterSort b :=
    plusTDatum_sort_dual X (routeTyping X) (concExtra X)
  have hspec : ∀ X' C', X' < (concreteCat X).n0 r.program → 0 < Record.flen 𝐂 𝐊 r X' →
      Record.chainOfF 𝐂 𝐊 r X' = some C' → Record.ChainSpec 𝐂 𝐊 r X' C' :=
    fun X' C' hX hL' => (Record.chainOfF_spec htr hcov hcl hplus.runs hflat hX hL').1 C'
  have hpassR : ∀ {X' : ℕ}, X' < (concreteCat X).n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 X' B →
      OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 X' B' → ∀ {o : ℕ},
      CrossStep (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 X' o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged 𝐂 𝐊 r).2 0 ∧
        ∀ p < Record.flen 𝐂 𝐊 r X', ∃ j, j < (portWordAt (Record.tws 𝐂 𝐊 r) t).length ∧
          plusPasses (Record.tws 𝐂 𝐊 r) l s t j ∧
          blockLetter (Record.tws 𝐂 𝐊 r) X' B' p = (o, (portWordAt (Record.tws 𝐂 𝐊 r) s).length + j) ∧
          blockLetter (Record.tws 𝐂 𝐊 r) X' B p =
            (o, tableCont (Record.tws 𝐂 𝐊 r) s (portWordAt (Record.tws 𝐂 𝐊 r) s).length j) :=
    fun hX _ _ hB hB' _ h' => crossStep_passes 𝐂 𝐊 htr r hcov hX hB hB' h'
  have hpass := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, hE⟩)
  set y := List.ofFn (plusCodes (runWs X Cp r) hE z) with hy_def
  obtain ⟨x₁, hcar, hsw⟩ := hok
  obtain ⟨⟨x₀, steps⟩, hw⟩ := Option.isSome_iff_exists.mp hsw
  have hcar' : plusHidCarrier (runWs X Cp r) (runText X Cp r) m = some x₁ := by rw [← plusHidCarR_eq hE]; exact hcar
  have hx₁ := plusHidCarrier_spec hcar'
  have hm : m < nTurns 𝐗 (runWs X Cp r) (𝐜𝐮) (runText X Cp r) :=
    (plusHidCarrier_isSome_iff hE m).mp (by rw [hcar']; rfl)
  obtain ⟨w, hlw, hns⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨-, hwch⟩ := Record.letterWalk_sound hlw
  obtain ⟨hv, hch⟩ := Record.normStart_sound hwch hns
  obtain ⟨s', hs', a, a', ha', ha'', hsl, hF⟩ := @pairChainOK_startChain _ 𝐂 𝐊 r _ _ _ (concTL X) _ _ _ _ (concHτ X) _
    𝐜𝐨𝐝𝐞 (concPrincipal X) htr hcov hn0 htyp hpassR hσ hdualL hds hspec y steps x₀ x₁ hch
    (leafEntry_of_varLetters 𝐂 𝐊 r (concTL X) hv)
  have hd : 0 < 𝐝 := Fin.pos (𝐜𝐨𝐝𝐞 1)
  unfold plusHidValR
  rw [hcar]
  simp only
  rw [hw]
  simp only
  unfold plusDiscTurns
  rw [dite_eq_left_of_eq_true (eq_true hd), List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some]
  cases hp : plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) m with
  | none => exact (plusChainAt_none hp hv hs' hx₁).elim
  | some p =>
      simp only
      obtain ⟨x₀', x₁', hv', hch', ht'⟩ := plusChainAt_spec hp
      have e₁ : x₁' = x₁ := plusCarrier_unique (hE := hE) ht' hx₁
      rw [e₁] at hch'
      have e₀ : x₀ = x₀' := hone.1 x₀ x₀' x₁ x₁ _ p.1 m s' p.2 hv hv' hs' hch' hx₁ hx₁
      subst e₀
      have ev : Record.startLabel 𝐂 𝐊 r x₀ = p.1 := varLetters_unique _ 0 0 hv hv'
      obtain ⟨e, s₀, he, hend⟩ := hone.2 x₀ _ hv
      have hct := chainTransport_eq_of_end (T := 𝐓𝐋𝐔) (code := 𝐜𝐨𝐝𝐞) (act := plusAct X (routeTyping X) (concExtra X))
        (inProgram := inPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) (outP := outPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) (ρ := 1) (y := y)
        (plusTables_hcl hpass) hend he hs' hch'
      have hval := plusHid_slot_follow hE words hz hv ha' hF x0
      refine Fin.ext ?_
      simp only
      erw [hval]
      rw [← ev]
      exact congrArg (fun k => k % 𝐝) (congrArg (fun f => f (slotVal y (Record.startLabel 𝐂 𝐊 r x₀)))
        (congrArg DFunLike.coe hct))

end Route

end SymPlGH.Paper.Section14Record
