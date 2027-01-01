module

public import SymPlGH.Paper.Section14PlusC1Q1Decode
public import SymPlGH.Paper.Section14PlusC1KeyP
public import SymPlGH.Paper.Section14PlusHidCupQ1
public import SymPlGH.Paper.Section14PlusHidTurnMap
public import SymPlGH.Paper.Section14PlusDiscC1KeyLayout

/-!
# The names at the hidden turns of an entry of Rule 1 read off its label (proof of Lemma 14.36)

The key with names of an entry of Rule 1 (`c1KeyT` at the atoms `c1Q1Atoms q1` of its hidden turns) codes, for the
hidden turn at the place `k` of `q1` carried by the letter of a labelled leaf `Y` at its occurrence `xo`, the images of
all fixed slots under `a_xo` and `w_Y` and the code at the variable `startVar Y` at the start of the run of `Y`. The
name of the run at the turn is the start moved by `a_xo ∘ w_Y` (Lemma 14.47; `plusHidLeafT_rel`), so it is read off
the label (`c1Q1NameDec`, `c1Q1NameDec_plusPairLab`): at the closed text of the expansion it is the name at the pair
index `2 m` of the turn index `m` (`plusPairName`, the names `hidR` from the search), at the closed text of the disc of
the root the name of its run at the turn of the cup (`plusTurnName_cup`; `c1Q1NameDec_disc`). The codes in the name
component are the names at the pair indices of the key (`c1PairNames_getD_plusPairLab`), at an odd pair index the code
of the variable (`c1PairNames_getD_var`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

/-! ## Lists of blocks of one length -/

theorem c1_flatMap_drop_mul {α β : Type} (f : α → List β) (c : ℕ) :
    ∀ (L : List α) (k : ℕ), (∀ e ∈ L, (f e).length = c) → (L.flatMap f).drop (c * k) = (L.drop k).flatMap f
  | [], k, _ => by simp
  | e :: L, 0, _ => by simp
  | e :: L, k + 1, h => by
    have he : (f e).length = c := h e List.mem_cons_self
    have hs : c * (k + 1) = c + c * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [List.flatMap_cons, List.drop_succ_cons, hs, ← List.drop_drop, List.drop_left' he]
    exact c1_flatMap_drop_mul f c L k fun e' he' => h e' (List.mem_cons_of_mem _ he')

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
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The readers of the variables of the text. -/
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The lists of the leaves at a text tuple. -/
local notation "𝐋𝐯" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
/-- The fixed slots. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The slot width. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The number of the label codes. -/
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The global slots. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slot of a global slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The number of the fixed slots. -/
local notation "𝐧𝐒" => (discSlotsL (Sl := 𝐒𝐥)).length
/-- The permutations of the global slots. -/
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul

/-! ## The decoder -/

/-- A number as a label code: the code of `1` beyond the codes. -/
def c1NameOfNat (n : ℕ) : Fin 𝐭𝐥 := if h : n < 𝐭𝐥 then ⟨n, h⟩ else textLabelCode (𝐓𝐃) 1

theorem c1NameOfNat_val (a : Fin 𝐭𝐥) : c1NameOfNat X (a : ℕ) = a := by
  unfold c1NameOfNat
  rw [dite_eq_left_of_eq_true (eq_true a.isLt)]

/-- **The name at the hidden turn at the place `k` of an entry of Rule 1, read off a label** of its key with names of
`nA` atoms and `nN` names: the images of the fixed slots under `a_x` and `w_Y` are the atoms of the block `k` (two
blocks of the fixed slots per hidden turn, `c1Q1Atoms`), the code at the start is the name at the place `pos` of the
name component; the start is the slot of the sort `s` with that code, moved by `a_x ∘ w_Y` (`c1Q1NameOf`). -/
def c1Q1NameDec (r₁ r₂ nA nN k pos : ℕ) (s : (𝐓𝐃).sorts) {r' : ℕ} (l : Fin r') : Fin 𝐭𝐥 :=
  if hc : (((List.ofFn (c1PairNames X r₁ r₂ nN l)).getD pos (textLabelCode (𝐓𝐃) 1) : Fin 𝐭𝐥) : ℕ) <
      (𝐓𝐃).slots s then
    c1NameOfNat X (c1Q1NameOf X
      (((List.ofFn (c1AtomDigits X r₁ r₂ nA l)).drop (2 * 𝐧𝐒 * k)).take 𝐧𝐒)
      (((List.ofFn (c1AtomDigits X r₁ r₂ nA l)).drop (2 * 𝐧𝐒 * k + 𝐧𝐒)).take 𝐧𝐒)
      ⟨s, ⟨_, hc⟩⟩)
  else textLabelCode (𝐓𝐃) 1

/-! ## The atoms and the names of a label -/

theorem c1_ofFn_get_map {α β : Type} (l : List α) (g : α → β) : List.ofFn (fun i => g (l.get i)) = l.map g := by
  apply List.ext_getElem <;> simp

theorem c1Q1Atoms_blocks (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) {k : ℕ} {e : (ℕ × List (ℕ × ℕ) × ℕ) × ℕ}
    (hk : q1[k]? = some e) {β : Type} (g : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × 𝐒𝐥) → β) :
    (((c1Q1Atoms X q1).map g).drop (2 * 𝐧𝐒 * k)).take 𝐧𝐒 = (aoKey (Sl := 𝐒𝐥) e.1).map g ∧
      (((c1Q1Atoms X q1).map g).drop (2 * 𝐧𝐒 * k + 𝐧𝐒)).take 𝐧𝐒 = (c1LeafKey X e.1.1).map g := by
  have hlen : ∀ e' ∈ q1, (aoKey (Sl := 𝐒𝐥) e'.1 ++ c1LeafKey X e'.1.1).length = 2 * 𝐧𝐒 := by
    intro e' _
    simp only [List.length_append, aoKey, c1LeafKey, List.length_map]
    omega
  have hd : (c1Q1Atoms X q1).drop (2 * 𝐧𝐒 * k) =
      aoKey (Sl := 𝐒𝐥) e.1 ++ (c1LeafKey X e.1.1 ++ (q1.drop (k + 1)).flatMap
        fun e' => aoKey (Sl := 𝐒𝐥) e'.1 ++ c1LeafKey X e'.1.1) := by
    unfold c1Q1Atoms
    rw [c1_flatMap_drop_mul _ _ q1 k hlen]
    obtain ⟨hk', he⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.drop_eq_getElem_cons hk', he, List.flatMap_cons, List.append_assoc]
  have hA : (aoKey (Sl := 𝐒𝐥) e.1).length = 𝐧𝐒 := by simp [aoKey]
  have hW : (c1LeafKey X e.1.1).length = 𝐧𝐒 := by simp [c1LeafKey]
  constructor
  · rw [← List.map_drop, hd, List.map_append, List.take_append_of_le_length (by simp [hA]),
      List.take_of_length_le (by simp [hA])]
  · rw [← List.drop_drop, ← List.map_drop, hd, List.map_append, List.drop_append_of_le_length (by simp [hA]),
      List.drop_of_length_le (by simp [hA]), List.nil_append, List.map_append,
      List.take_append_of_le_length (by simp [hW]), List.take_of_length_le (by simp [hW])]

variable (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)

/-- **The names of a label of a key with names at a tuple are the names at the pair indices of the key.** -/
theorem c1PairNames_getD_plusPairLab {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (k : PlusPairKey X) (hj : k.2.length ≤ M) (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥) (z : PlusTextTuple X r t)
    {pos : ℕ} (hpos : pos < k.2.length) (d : Fin 𝐭𝐥) :
    (List.ofFn (c1PairNames X r₁ r₂ k.2.length (plusPairLab X r t.hE words hK hM h12 hidt k z))).getD pos d =
      hidt z k.2[pos] := by
  have hr : 𝐭𝐥 ^ k.2.length ≤ r₂ := le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM
  rw [c1PairNames_plusPairLab X r t words hK hM h12 k hj hr hidt z,
    List.getD_eq_getElem _ _ (by simpa using hpos), List.getElem_ofFn]
  rfl

/-- **At an odd pair index `2 j + 1` of a key with names the name of the label is the code of the variable `j`**, for
the extended names `hidR`. -/
theorem c1PairNames_getD_var {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (k : PlusPairKey X) (hj : k.2.length ≤ M)
    (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥) (z : PlusTextTuple X r t)
    {pos j : ℕ} (hpos : pos < k.2.length) (hkj : k.2[pos] = 2 * j + 1) (hjl : j < t.ps.length) (d : Fin 𝐭𝐥) :
    (List.ofFn (c1PairNames X r₁ r₂ k.2.length (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) k z))).getD
      pos d = plusCodes (runWs X Cp r) t.hE z ⟨j, hjl⟩ := by
  rw [c1PairNames_getD_plusPairLab X r t words hK hM h12 k hj _ z hpos, hkj, hidR_var, plusRootAtom_eq]

/-- The place of the variable at the start of the hidden turn at the place `k` in the name component of `c1KeyT`. -/
theorem c1KeyT_names_start (atoms : PlusLabKey X) (ti js : List ℕ) (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ))
    {k : ℕ} {e : (ℕ × List (ℕ × ℕ) × ℕ) × ℕ} (hk : q1[k]? = some e) :
    ∃ h : (ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k <
        (c1KeyT X atoms ti (js ++ q1.map Prod.snd)).2.length,
      (c1KeyT X atoms ti (js ++ q1.map Prod.snd)).2[(ti.filter fun i => i % 2 == 0).length +
        (ti.filter fun i => i % 2 == 1).length + js.length + k] = 2 * e.2 + 1 := by
  obtain ⟨hk', he⟩ := List.getElem?_eq_some_iff.mp hk
  have h? : (c1KeyT X atoms ti (js ++ q1.map Prod.snd)).2[(ti.filter fun i => i % 2 == 0).length +
      (ti.filter fun i => i % 2 == 1).length + js.length + k]? = some (2 * e.2 + 1) := by
    unfold c1KeyT
    simp only
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.map_append,
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.getElem?_map]
    rw [show (ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k -
      (ti.filter fun i => i % 2 == 0).length - (ti.filter fun i => i % 2 == 1).length - js.length = k by omega,
      hk]
    rfl
  obtain ⟨h, hg⟩ := List.getElem?_eq_some_iff.mp h?
  exact ⟨h, hg⟩

/-- **The decoder at given atoms and code**: when the code at the place `pos` of the names of the label is `cc`, a
slot of the sort `s`, and the atoms of the two blocks of the place `k` are `aD` and `wD`, the decoded name is the start
`(s, cc)` moved through `aD` and `wD` (`c1Q1NameOf`). -/
theorem c1Q1NameDec_eq {r₁ r₂ nA nN k pos : ℕ} {s : (𝐓𝐃).sorts} {r' : ℕ} (l : Fin r') {cc : Fin 𝐭𝐥}
    {aD wD : List (Fin 𝐬𝐰)}
    (hcode : (List.ofFn (c1PairNames X r₁ r₂ nN l)).getD pos (textLabelCode (𝐓𝐃) 1) = cc)
    (hA : ((List.ofFn (c1AtomDigits X r₁ r₂ nA l)).drop (2 * 𝐧𝐒 * k)).take 𝐧𝐒 = aD)
    (hW : ((List.ofFn (c1AtomDigits X r₁ r₂ nA l)).drop (2 * 𝐧𝐒 * k + 𝐧𝐒)).take 𝐧𝐒 = wD)
    (hcc : (cc : ℕ) < (𝐓𝐃).slots s) :
    c1Q1NameDec X r₁ r₂ nA nN k pos s l = c1NameOfNat X (c1Q1NameOf X aD wD ⟨s, ⟨cc, hcc⟩⟩) := by
  subst hcode hA hW
  unfold c1Q1NameDec
  rw [dite_eq_left_of_eq_true (eq_true hcc)]

variable (S : Section14Concrete X Cp)

set_option maxHeartbeats 8000000 in
/-- **The name at a hidden turn of an entry of Rule 1 is read off the label of its key with names** (Lemma 14.47, at
the closed text of the expansion of a closed record of the run): for the key `c1KeyT` at the atoms `c1Q1Atoms q1` of
the hidden turns, with the pair indices `ti` of the legs and the further variables `js` followed by the variables at
the starts, when the place `k` of `q1` is the occurrence `(Y, xo)` of a labelled leaf whose letter carries the turn
index `m` with the variable `startVar Y` at the start, the names of the label at the odd pair indices are the codes of
the variables (`hodd`) and `s` is the sort of the reader of the start (`hs`): at every tuple of `Inv`, the name decoded
from the label at the place `k` is the name at the pair index `2 m`. -/
theorem c1Q1NameDec_plusPairLab {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (dflt : 𝐃𝐟) {Y : ℕ} (hYn : Y < (𝐃𝐠).nNodes) (hY : (𝐃𝐠).progNode Y = .leaf)
    (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y) {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k v : ℕ}
    (hk : q1[k]? = some ((Y, xo), v)) (hv : Record.startVar 𝐂 𝐊 r Y = v)
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥) (hodd : hidt z (2 * v + 1) = plusRootAtom X r t z v)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b, ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b → (𝐓𝐃).letterSort b = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) z) =
      plusPairName (𝐰) t.hE z (2 * m) := by
  subst hv
  obtain ⟨x₀, aT, aT', hsv, hvl, -, haT, -, hn, h', HT⟩ :=
    plusHidLeafT_rel X S h t words dflt hY hlab hxo hm hcar hz
  -- the start is a variable of the text, read by the typed letter `aT`, of the sort `s`
  obtain ⟨hj, b, hkb⟩ := reader_of_varLetters X r t.hE hvl
  have hkg : ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD (Record.startLabel 𝐂 𝐊 r x₀) 0) .unit = .reader b := by
    have hlt : t.ps.getD (Record.startLabel 𝐂 𝐊 r x₀) 0 < ((𝐓𝐋𝐔).liftKinds 1 t.E).length := by
      rw [(𝐓𝐋𝐔).length_liftKinds 1 t.E, List.getD_eq_getElem _ _ hj]
      exact (CExpr.expandVars_spec (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) _ t.hE).2 _
        (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hlt, ← hkb]
    unfold LiftedLetters.liftKindAt
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast, List.getD_eq_getElem _ _ hj]
    have hidx : ((CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE
        ⟨Record.startLabel 𝐂 𝐊 r x₀, hj⟩ : Fin _) : ℕ) = t.ps[Record.startLabel 𝐂 𝐊 r x₀] := by
      rw [CExpr.selectOf_apply, List.get_eq_getElem]
    congr 1
  have hab : aT = b := leafEntry_eq_of_liftKind (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE _
    hvl haT hkg
  subst hab
  have hsort : (𝐓𝐃).letterSort aT = s := hs aT (by rw [hsv]; exact hkg)
  subst hsort
  have hvj : Record.startVar 𝐂 𝐊 r Y < t.ps.length := hsv ▸ hj
  -- the code at the start, from the name component
  obtain ⟨hpos, hkpos⟩ := c1KeyT_names_start X (c1Q1Atoms X q1) ti js q1 hk
  simp only at hkpos
  have hc := c1PairNames_getD_plusPairLab X r t words hK hM h12 (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd))
    hMl hidt z hpos (textLabelCode (𝐓𝐃) 1)
  rw [hkpos, hodd, plusRootAtom_eq X r t z hvj] at hc
  have hsl : slotVal (List.ofFn (plusCodes (𝐰) t.hE z)) (Record.startLabel 𝐂 𝐊 r x₀) =
      (plusCodes (𝐰) t.hE z ⟨Record.startVar 𝐂 𝐊 r Y, hvj⟩ : ℕ) := by
    rw [← hsv]
    simp [slotVal, hvj]
  have hcc : (plusCodes (𝐰) t.hE z ⟨Record.startVar 𝐂 𝐊 r Y, hvj⟩ : ℕ) < (𝐓𝐃).slots ((𝐓𝐃).letterSort aT) :=
    hsl ▸ hn
  -- the atoms of the two blocks
  have hdig : List.ofFn (c1AtomDigits X r₁ r₂ (c1Q1Atoms X q1).length
      (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) z)) =
      (c1Q1Atoms X q1).map fun b => plusAtom X r t.hE words b z := by
    have e := c1AtomDigits_plusPairLab X r t words hK hM h12 (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd))
      hKl hMl hidt z
    exact (congrArg List.ofFn e).trans (c1_ofFn_get_map (c1Q1Atoms X q1) fun b => plusAtom X r t.hE words b z)
  obtain ⟨hA, hW⟩ := c1Q1Atoms_blocks X q1 hk fun b => plusAtom X r t.hE words b z
  have hA' : (aoKey (Sl := 𝐒𝐥) (Y, xo)).map (fun b => plusAtom X r t.hE words b z) =
      (discSlotsL (Sl := 𝐒𝐥)).map fun x => (𝐓𝐃).globalSlot
        ((𝐋𝐇 ((𝐃𝐠).aOcc (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y xo.1 xo.2)) (𝐬𝐟 x)) := by
    unfold aoKey
    rw [List.map_map]
    exact List.map_congr_left fun x _ => plusAtom_fixed_word X r t.hE words (plusWordF_occ X Cp r hYn hxo) x hz
  have hW' : (c1LeafKey X Y).map (fun b => plusAtom X r t.hE words b z) =
      (discSlotsL (Sl := 𝐒𝐥)).map fun x => (𝐓𝐃).globalSlot
        ((𝐋𝐇 ((𝐃𝐠).wLeaf (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y)) (𝐬𝐟 x)) := by
    unfold c1LeafKey
    rw [List.map_map]
    exact List.map_congr_left fun x _ => plusAtom_fixed_word X r t.hE words (plusWordF_leaf X Cp r hYn hY hlab) x hz
  rw [c1Q1NameDec_eq X _ hc (hdig ▸ hA.trans hA') (hdig ▸ hW.trans hW') hcc, c1Q1NameOf_eq]
  have e : (⟨(𝐓𝐃).letterSort aT, ⟨_, hcc⟩⟩ : 𝐆𝐒) = ⟨(𝐓𝐃).letterSort aT, ⟨_, hn⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Fin.ext hsl.symm))
  rw [e]
  have hm2 := map_mul (𝐋𝐇) ((𝐃𝐠).aOcc (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y xo.1 xo.2)
    ((𝐃𝐠).wLeaf (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y)
  have hval : (((𝐋𝐇 ((𝐃𝐠).aOcc (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y xo.1 xo.2))
      ((𝐋𝐇 ((𝐃𝐠).wLeaf (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y))
        ⟨(𝐓𝐃).letterSort aT, ⟨_, hn⟩⟩)).2 : ℕ) =
      (plusHiddenName (𝐰) t.hE (plusDiscTurns (𝐰) t.hE) z (𝐰𝐜)[m] : ℕ) := by
    refine (congrArg (fun F : Equiv.Perm 𝐆𝐒 => ((F ⟨(𝐓𝐃).letterSort aT, ⟨_, hn⟩⟩).2 : ℕ)) hm2).symm.trans ?_
    exact congrArg (fun q : 𝐆𝐒 => (q.2 : ℕ)) HT
  refine (congrArg (c1NameOfNat X) hval).trans ?_
  rw [c1NameOfNat_val, plusPairName_turn, plusDiscTurns_getD_eq (hE := t.hE) z hm]

set_option maxHeartbeats 8000000 in
/-- **The name decoded at a hidden turn is the extended name from the search at the pair index `2 m`** (`hidR` at
`plusHidR`, Lemma 14.55 (b)), for the label of the key at the extended names from the search, when the turn index is
read. -/
theorem c1Q1NameDec_hidR {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (dflt : 𝐃𝐟) (y₀ : 𝐒𝐥) {Y : ℕ} (hYn : Y < (𝐃𝐠).nNodes) (hY : (𝐃𝐠).progNode Y = .leaf)
    (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y) {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬)) (hok : PlusHidTurnOK X Cp r m)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k v : ℕ}
    (hk : q1[k]? = some ((Y, xo), v)) (hv : Record.startVar 𝐂 𝐊 r Y = v)
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b, ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b → (𝐓𝐃).letterSort b = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 (hidR X (plusHidR X y₀) r t)
          (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) z) =
      hidR X (plusHidR X y₀) r t z (2 * m) := by
  rw [c1Q1NameDec_plusPairLab X r t words S h dflt hYn hY hlab hxo hm hcar hz hK hM h12 q1 ti js hk hv hKl hMl _
    (hidR_var X _ r t z v) s hs, hidR_plusHidR_eq X S y₀ h t words hz fun _ => by
      rwa [show 2 * m / 2 = m by omega]]

/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)

set_option maxHeartbeats 8000000 in
/-- **The name decoded at a hidden turn is the name of the disc of the root at the turn of its cup** (Lemma 14.47,
Lemma 14.36): under the hypotheses of `plusTurnName_cup` at the turn index `m` of the closed text `tD` of the disc with
the occurrence `(Y, xo)` whose letter carries the turn index `mT` of `T`, and those of `c1Q1NameDec_plusPairLab` at
`mT`, at every tuple `zT` of the support of the table of `T` in `Inv`, the name decoded from the label of the key at
`zT` is the name of the run of the disc at the turn coordinate of `m` at `B.tuple zT`. -/
theorem c1Q1NameDec_disc {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE) (dflt : 𝐃𝐟)
    (honeD : PlusOneStart X (𝐰) (𝐜𝐃))
    (hκ : ∀ vD vD' vT, plusKappaRel X B vD vT → plusKappaRel X B vD' vT → vD = vD')
    (hTot : Record.TotalA 𝐂 𝐊 r (concTL X) (plusAct X (routeTyping X) (concExtra X)) (textLabelCode (𝐃))
      (plusKappaRel X B) (𝐜𝐃) (plusAdm X B))
    {m : ℕ} (hm : m < (𝐰𝐜𝐃).length) {Y : ℕ} {xo : Occ}
    (hocc : Record.occOn 𝐂 𝐊 r (𝐜𝐃) (Record.lmA 𝐂 𝐊 r (concTL X) (plusAct X (routeTyping X) (concExtra X))
      (textLabelCode (𝐃)) (plusKappaRel X B) (𝐜𝐃) (plusAdm X B)) (𝐜𝐮) m = some (Y, xo))
    (hYn : Y < (𝐃𝐠).nNodes)
    {mT : ℕ} (hmT : mT < (𝐰𝐜).length) (hcarT : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, mT) ∈ (𝐓𝐬))
    (hsort : ∀ (x₀T : ℕ × ℕ) (aT : Fin (𝐃).letters) (x₀D : ℕ × ℕ) (vD : ℕ) (aD : Fin (𝐃).letters),
      (x₀T, Record.startLabel 𝐂 𝐊 r x₀T) ∈ (𝐯𝐬) → (x₀D, vD) ∈ varLetters (𝐜𝐃) 0 0 →
      plusKappaRel X B vD (Record.startLabel 𝐂 𝐊 r x₀T) →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐭) 0 x₀T aT →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 x₀D aD →
      (𝐃).letterSort aD = (𝐃).letterSort aT)
    {zT : plusTextTupleOf t.hE} (hl : plusLiftedTable (𝐰) t.hE zT ≠ 0)
    (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hcodes : ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k v : ℕ}
    (hk : q1[k]? = some ((Y, xo), v)) (hv : Record.startVar 𝐂 𝐊 r Y = v)
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥) (hodd : hidt zT (2 * v + 1) = plusRootAtom X r t zT v)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b, ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b → (𝐓𝐃).letterSort b = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) zT) =
      plusHiddenName (𝐰) tD.hE (plusDiscTurns (𝐰) tD.hE) (B.tuple zT) (𝐰𝐜𝐃)[m] := by
  obtain ⟨hleaf, hlabY, hxoY, -⟩ := occOn_spec hocc
  rw [c1Q1NameDec_plusPairLab X r t words S h dflt hYn hleaf hlabY hxoY hmT hcarT hz hK hM h12 q1 ti js hk hv hKl
    hMl hidt hodd s hs]
  exact (plusTurnName_cup X S h t tD B words dflt honeD hκ hTot hm hocc hmT hcarT hsort hl hz hcodes).symm

end SymPlGH.Paper.Section14Record
