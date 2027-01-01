module

public import SymPlGH.Decision.Even.Exist.EntranceInput
public import SymPlGH.Decision.Even.Exist.BankVacua
public import SymPlGH.Even.Direct.Seed.SeedNormalStates
public import SymPlGH.Even.Direct.Even.EvenTableTransport
public import SymPlGH.Even.Direct.CompletedCoupons
public import SymPlGH.Even.Direct.CompletedOwner
public import SymPlGH.Even.Direct.Seed.SeedWords
public import SymPlGH.Even.Direct.RetireProbes
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The entrance coupons from the states of the seed

Lemma 14.20 (the completed coupons of the entrance are the completions
`J_T(ω_B ⊗ ω_A)` of fixed actual states), Section 14, Lemma 14.23 (the
owner normal form), with Lemma 14.13 (Section 14). The entrance of the replay table is fixed by the strings
with their class vectors, the field decoders of the normalized vertex states, and three families of actual states on
word packets: the junction of every grade, the vertex state of every normalized state, and the edge coupon, each with
its identity up to a nonzero constant of the table field. Completing the states (`exists_completedCoupons`) and
dividing every completed coupon by its completion scale and its constant gives completed coupons whose owners
`J_T(ω_B ⊗ ω_A)` satisfy the identities of the entrance exactly; with the field decoders they are the inputs of the
replay table, and the strings, the owners and the decoders are entrance coupons of that table, typed on the words of
their ports, whose vertex states are the normalized vertex states of the datum.

* `rescaleCoupons`: a completed coupon times a nonzero constant.
* `SeedCat`, `framedBlock`, `EntranceSeedData`: the data of the entrance.
* `exists_entranceInput`: the inputs of the replay table and its entrance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **A completed coupon times a nonzero constant** (Theorem 14.1 and Lemma 14.20): a nonzero
multiple of an actual state natural
for both strands is actual and natural. -/
def rescaleCoupons {E : EvenTableLetters D DL DR C} {Cat : Type} (Cpl : E.CompletedCoupons Cat) (τ : Cat → E.K.K)
    (hτ : ∀ c, τ c ≠ 0) : E.CompletedCoupons Cat where
  word := Cpl.word
  entry c o := τ c * Cpl.entry c o
  letters := Cpl.letters
  actual c := by
    obtain ⟨G, σ, hσ, h⟩ := Cpl.actual c
    exact ⟨G, τ c * σ, mul_ne_zero (hτ c) hσ, fun o v => by
      change τ c * Cpl.entry c o = _
      rw [h o v, mul_assoc]⟩
  natural c s := IsNaturalState.smul (τ c) (Cpl.natural c s)

/-- **The completed coupons of the seed** (for Lemma 14.13): the junction of every grade of each shore, the vertex
state of every normalized vertex state, and the edge coupon. -/
abbrev SeedCat (D : FramedProductData P₀ R₀) (N : ℕ) : Type :=
  (Bool × Fin N) ⊕ ((Σ s, NormalState D N s) ⊕ Unit)

/-- The block of the datum at colour numbers, zero off the colours. -/
def framedBlock (D : FramedProductData P₀ R₀) (x y : ℕ) : D.presentation.field.K :=
  if h : x < q ∧ y < q then D.presentation.block ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

variable (E : EvenTableLetters D DL DR C)

/-- **The data of the entrance** (Lemmas 14.20 and 14.13): the strings with their class vectors and their matched
identity, the gauge, the field decoders of the normalized vertex states with their three packet identities and their
placements, and the actual states of the seed (the junctions, the vertex states, the edge coupon) on word packets of
the words of their ports, each with its identity up to a nonzero constant of the table field. -/
structure EntranceSeedData (N : ℕ) where
  N_pos : 0 < N
  str : Bool → ℕ → Word
  strOld : ∀ s j, ∀ a ∈ str s j, a.1 ∈ E.oldLetters
  strBased : ∀ s j, 1 ≤ j → j ≤ N → PathChain E.letterPath 1 (str s j)
  vec : Bool → ℕ → ℕ → List ℕ → E.K.K
  matched : ∀ s j, 1 ≤ j → j ≤ N → ∀ i k, i < q → k < q → ∀ y', Valid E.dim (str s j) y' →
    sumOver E.dim (str s j) (fun y => vec s j i y * wordBlock q (E.pass s) (str s j) k i y y') =
      if k = i then vec s j i y' else 0
  gauge : Bool → ℕ → E.K.K
  gauge_pow : ∀ s x, x < q → gauge s x ^ N = 1
  dd : ∀ s, NormalState D N s → E.FieldDecoderDatum
  zBased : ∀ s m, PathChain E.letterPath 1 (WordNode.dualWord (dd s m).word)
  /-- The input word of the decoder of every normalized state is not empty (Section 14: it holds the letter `Y_f`). -/
  ddWord : ∀ s m, (dd s m).word ≠ []
  own : ∀ s m, ∀ j i : Fin q, (dd s m).decoder j ᵥ* passageBlock (packetPassage (dd s m).packet.packet s).operator j i =
    if i = j then (dd s m).decoder i else 0
  oppR : ∀ m : NormalState D N true, ∀ x f c : Fin q, ∑ y : Fin q,
    E.K.complexEmbedding (star (crossingEntry E.H x.val y.val c.val f.val)) • (dd true m).decoder y =
    (dd true m).decoder c ᵥ* passageBlock (packetPassage (dd true m).packet.packet false).operator f x
  oppL : ∀ m : NormalState D N false, ∀ y f c : Fin q, ∑ x : Fin q,
    E.K.complexEmbedding (crossingEntry E.H f.val c.val y.val x.val) • (dd false m).decoder x =
    (dd false m).decoder f ᵥ* passageBlock (packetPassage (dd false m).packet.packet true).operator c y
  placed : ∀ (Cpl : E.CompletedCoupons (SeedCat D N))
    (FD : (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecoderSquares) (typing : RouteTyping) s m,
    RangeMap D.residuePalette E.ι
      (tableRailFine ((EvenTableInputs.ofData E Cpl dd E.tableTransport).replayTable FD typing).L E.fine)
      (tableRailEmbed ((EvenTableInputs.ofData E Cpl dd E.tableTransport).replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette
        ((EvenTableInputs.ofData E Cpl dd E.tableTransport).replayTable FD typing).L E.current)
      ((EvenTableInputs.ofData E Cpl dd E.tableTransport).replayTable FD typing).alphabet.dim
      (dd s m).word [(((EvenTableInputs.ofData E Cpl dd E.tableTransport).replayTable FD typing).L.strand s, false)]
      (fun o i => (dd s m).entry (i.reverse ++ o))
  word : SeedCat D N → Word
  old : ∀ c, ∀ x ∈ word c, x.1 ∈ E.oldLetters
  packet : ∀ c, E.WordPacket (word c)
  vector : ∀ c, (packet c).Index → ℂ
  state : ∀ c, (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
    (packet c).packet.cut (Matrix.of fun x (_ : Unit) => vector c x)
  jnWord : ∀ s (j : Fin N), word (.inl (s, j)) =
    str s (j.val + 1) ++ (WordNode.dualWord (str s 1) ++ WordNode.dualWord (str s (predGrade N (j.val + 1))))
  vxWord : ∀ s m, word (.inr (.inl ⟨s, m⟩)) = WordNode.dualWord (str s (m.1.2.val + 1)) ++ (dd s m).word
  edgeWord : word (.inr (.inr ())) = str true 1 ++ str false 1
  jnValue : ∀ s (j : Fin N), ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (str s 1) w →
    Valid E.dim (str s (predGrade N (j.val + 1))) y'' →
    sumOver E.dim (str s (j.val + 1)) (fun y => (packet (.inl (s, j))).stateEntry (state (.inl (s, j)))
      (y ++ (w.reverse ++ y''.reverse)) * vec s (j.val + 1) x y) =
      κ * (vec s 1 x w * vec s (predGrade N (j.val + 1)) x y'')
  vxValue : ∀ s m, ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ a, a < q → ∀ t, Valid E.dim (str s (m.1.2.val + 1)) t →
    sumOver E.dim (WordNode.dualWord (dd s m).word) (fun z =>
      (packet (.inr (.inl ⟨s, m⟩))).stateEntry (state (.inr (.inl ⟨s, m⟩))) (t.reverse ++ z.reverse) *
        (dd s m).entry (z ++ [a])) =
      κ * (E.ι (((framedFieldsOf D s).getD m.1.1.val fun _ => 0) a) * gauge s a ^ (m.1.2.val + 1) *
        vec s (m.1.2.val + 1) a t)
  edgeValue : ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x y, x < q → y < q →
    gauge false x * gauge true y * sumOver E.dim (str true 1) (fun w => sumOver E.dim (str false 1) (fun w' =>
      vec true 1 y w * (packet (.inr (.inr ()))).stateEntry (state (.inr (.inr ()))) (w ++ w') * vec false 1 x w')) =
      κ * E.ι (framedBlock D x y ^ 2)

/-! ### The word program of the entrance -/

/-- The letter nodes of a spelled word are its letters. -/
theorem spell_letters : ∀ (p : ℕ) (w : Word), ∀ n ∈ spell p w, ∀ l o, n = WordNode.letter l o → (l, o) ∈ w
  | _, [], n, hn, l, o, e => by
      simp only [spell, List.mem_singleton] at hn
      subst hn
      cases e
  | p, a :: w, n, hn, l, o, e => by
      simp only [spell, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hn
      rcases hn with hn | hn | hn
      · subst hn
        injection e with e1 e2
        rw [← e1, ← e2]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (spell_letters (p + 1) w n hn l o e)
      · subst hn
        cases e

/-- The letter nodes of a spelled list of words are letters of its words. -/
theorem spellAll_letters : ∀ (p : ℕ) (ws : List Word), ∀ n ∈ spellAll p ws, ∀ l o, n = WordNode.letter l o →
    ∃ w ∈ ws, (l, o) ∈ w
  | _, [], n, hn, _, _, _ => by simp [spellAll] at hn
  | p, w :: ws, n, hn, l, o, e => by
      simp only [spellAll, List.mem_append] at hn
      rcases hn with hn | hn
      · exact ⟨w, List.mem_cons_self, spell_letters p w n hn l o e⟩
      · obtain ⟨v, hv, hl⟩ := spellAll_letters _ ws n hn l o e
        exact ⟨v, List.mem_cons_of_mem _ hv, hl⟩

/-- **Every word of a spelled list of words has letters of the list** (Section 14). -/
theorem spellAll_word_letters (ws : List Word) (P : ℕ → Prop) (hws : ∀ w ∈ ws, ∀ a ∈ w, P a.1) (i : ℕ) :
    ∀ a ∈ (spellAll 0 ws).word i, P a.1 := by
  have ok : ∀ n ∈ spellAll 0 ws, NodeLetters [] P n := by
    intro n hn
    cases n with
    | empty => trivial
    | letter l o =>
        obtain ⟨w, hw, hl⟩ := spellAll_letters 0 ws _ hn l o rfl
        exact hws w hw (l, o) hl
    | cat x y => exact ⟨Or.inl (Nat.zero_le _), Or.inl (Nat.zero_le _)⟩
    | dual x => exact Or.inl (Nat.zero_le _)
  intro a ha
  have h := word_append_letters [] (spellAll 0 ws) P ok i (Nat.zero_le _) a
  simp only [List.nil_append] at h
  exact h ha

variable {N : ℕ}

/-- The words of the entrance program: the empty word, then five words for every completed coupon. -/
def entranceWordList (f : SeedCat D N → Fin 5 → Word) : List Word :=
  [] :: List.ofFn fun p : Fin (Fintype.card (SeedCat D N) * 5) =>
    f ((Fintype.equivFin (SeedCat D N)).symm ⟨p.val / 5, by have := p.isLt; omega⟩)
      ⟨p.val % 5, Nat.mod_lt _ (by norm_num)⟩

/-- The address of the word `k` of the completed coupon `c` in the entrance program. -/
def entranceAddr (f : SeedCat D N → Fin 5 → Word) (c : SeedCat D N) (k : Fin 5) : ℕ :=
  spellAddr 0 (entranceWordList f) (1 + (5 * (Fintype.equivFin (SeedCat D N) c).val + k.val))

/-- The entrance word list has one word plus five per seed category. -/
theorem entranceWordList_length (f : SeedCat D N → Fin 5 → Word) :
    (entranceWordList f).length = 1 + Fintype.card (SeedCat D N) * 5 := by
  simp only [entranceWordList, List.length_cons, List.length_ofFn]
  omega

/-- The index of every entrance word lies within the list. -/
theorem entranceIndex_lt (f : SeedCat D N → Fin 5 → Word) (c : SeedCat D N) (k : Fin 5) :
    1 + (5 * (Fintype.equivFin (SeedCat D N) c).val + k.val) < (entranceWordList f).length := by
  rw [entranceWordList_length]
  have h1 := (Fintype.equivFin (SeedCat D N) c).isLt
  have h2 := k.isLt
  nlinarith

/-- The word at the address of the word `k` of the coupon `c`. -/
theorem entranceAddr_word (f : SeedCat D N → Fin 5 → Word) (c : SeedCat D N) (k : Fin 5) :
    (spellAll 0 (entranceWordList f)).word (entranceAddr f c k) = f c k := by
  have h := word_spellAll [] (entranceWordList f) _ (entranceIndex_lt f c k)
  simp only [List.nil_append, List.length_nil] at h
  rw [entranceAddr, h]
  have hk := k.isLt
  have e1 : 1 + (5 * (Fintype.equivFin (SeedCat D N) c).val + k.val) =
      (5 * (Fintype.equivFin (SeedCat D N) c).val + k.val) + 1 := by omega
  simp only [entranceWordList, e1, List.getElem_cons_succ, List.getElem_ofFn]
  have e2 : (5 * (Fintype.equivFin (SeedCat D N) c).val + k.val) / 5 = (Fintype.equivFin (SeedCat D N) c).val := by
    omega
  have e3 : (5 * (Fintype.equivFin (SeedCat D N) c).val + k.val) % 5 = k.val := by omega
  simp only [e2, e3, Fin.eta, Equiv.symm_apply_apply]

/-- The empty word of the entrance program. -/
theorem entranceEmpty_word (f : SeedCat D N → Fin 5 → Word) :
    (spellAll 0 (entranceWordList f)).word (spellAddr 0 (entranceWordList f) 0) = [] := by
  have h := word_spellAll [] (entranceWordList f) 0 (by rw [entranceWordList_length]; omega)
  simp only [List.nil_append, List.length_nil] at h
  rw [h]
  simp only [entranceWordList, List.getElem_cons_zero]

/-- The address of every entrance word lies within the spelled list. -/
theorem entranceAddr_lt (f : SeedCat D N → Fin 5 → Word) (c : SeedCat D N) (k : Fin 5) :
    entranceAddr f c k < (spellAll 0 (entranceWordList f)).length := by
  have h := spellAddr_lt [] (entranceWordList f) _ (entranceIndex_lt f c k)
  simp only [List.nil_append, List.length_nil] at h
  exact h

/-- The address of the empty word lies within the spelled list. -/
theorem entranceEmpty_lt (f : SeedCat D N → Fin 5 → Word) :
    spellAddr 0 (entranceWordList f) 0 < (spellAll 0 (entranceWordList f)).length := by
  have h := spellAddr_lt [] (entranceWordList f) 0 (by rw [entranceWordList_length]; omega)
  simp only [List.nil_append, List.length_nil] at h
  exact h

/-- **The owner recipe of a completed coupon of the entrance** (Section 14): the vacua of its two bank currents,
then the coupon and the cap of the vacuum word, on the words of the entrance program. -/
def entranceOwner (f : SeedCat D N → Fin 5 → Word) (lb la lc : SeedCat D N → ℕ) (c : SeedCat D N) : Expr :=
  completedOwner (lb c) (la c) (lc c) (spellAddr 0 (entranceWordList f) 0) (entranceAddr f c 1) (entranceAddr f c 2)
    (entranceAddr f c 4) (entranceAddr f c 3) (entranceAddr f c 0) (entranceAddr f c 3)

/-- Every entrance owner lies within the spelled list. -/
theorem entranceOwner_within (f : SeedCat D N → Fin 5 → Word) (lb la lc : SeedCat D N → ℕ) (c : SeedCat D N) :
    (entranceOwner f lb la lc c).Within (spellAll 0 (entranceWordList f)).length := by
  simp only [entranceOwner, completedOwner, completedMap, Expr.Within]
  exact ⟨⟨⟨entranceEmpty_lt f, entranceAddr_lt f c 1⟩, ⟨entranceEmpty_lt f, entranceAddr_lt f c 2⟩⟩,
    ⟨⟨entranceEmpty_lt f, entranceAddr_lt f c 4⟩, entranceAddr_lt f c 3⟩,
    entranceAddr_lt f c 0, entranceAddr_lt f c 3⟩

/-- The labels of an entrance owner are its three listed labels. -/
theorem entranceOwner_labels (f : SeedCat D N → Fin 5 → Word) (lb la lc : SeedCat D N → ℕ) (c : SeedCat D N) :
    (entranceOwner f lb la lc c).labels = [lb c, la c, lc c] := by
  simp [entranceOwner, completedOwner, completedMap, Expr.labels]

/-- A word spelled after a program is spelled at or after its start. -/
theorem le_spellAddr : ∀ (p : ℕ) (ws : List Word) (k : ℕ), p ≤ spellAddr p ws k
  | _, [], _ => by simp only [spellAddr, le_refl]
  | _, _ :: _, 0 => by simp only [spellAddr, Nat.le_add_right]
  | p, w :: ws, k + 1 => by
      have := le_spellAddr (p + 2 * w.length + 1) ws k
      simp only [spellAddr]
      omega

/-- **The spelled words lie at increasing addresses**: every spelled word has at least one node. -/
theorem spellAddr_lt_spellAddr : ∀ (p : ℕ) (ws : List Word) (i j : ℕ), i < j → j < ws.length →
    spellAddr p ws i < spellAddr p ws j
  | _, [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _ :: _, _, 0, hij, _ => absurd hij (Nat.not_lt_zero _)
  | p, w :: ws, 0, j + 1, _, _ => by
      have := le_spellAddr (p + 2 * w.length + 1) ws j
      simp only [spellAddr]
      omega
  | p, w :: ws, i + 1, j + 1, hij, hj => by
      simp only [spellAddr]
      exact spellAddr_lt_spellAddr _ ws i j (by omega) (by simpa using hj)

/-- The words of a completed coupon of the entrance lie at increasing addresses. -/
theorem entranceAddr_lt_entranceAddr (f : SeedCat D N → Fin 5 → Word) (c : SeedCat D N) {k k' : Fin 5}
    (h : k.val < k'.val) : entranceAddr f c k < entranceAddr f c k' :=
  spellAddr_lt_spellAddr 0 (entranceWordList f) _ _ (by omega) (entranceIndex_lt f c k')

/-- **The owner of a completed coupon of the entrance is a completed owner on distinct words** (for Lemma 14.13): the
two vacuum words, the output word of the coupon, the vacuum word and the port word are distinct words of the entrance
program. -/
theorem entranceOwner_layout (f : SeedCat D N → Fin 5 → Word) (lb la lc : SeedCat D N → ℕ) (c : SeedCat D N) :
    ∃ lb' la' lc' e₀ xB xA xc w xV : ℕ, entranceOwner f lb la lc c = completedOwner lb' la' lc' e₀ xB xA xc w xV w ∧
      [xB, xA, xc, w, xV].Nodup := by
  refine ⟨lb c, la c, lc c, _, entranceAddr f c 1, entranceAddr f c 2, entranceAddr f c 4, entranceAddr f c 3,
    entranceAddr f c 0, rfl, ?_⟩
  have h01 := entranceAddr_lt_entranceAddr f c (k := 0) (k' := 1) (by decide)
  have h12 := entranceAddr_lt_entranceAddr f c (k := 1) (k' := 2) (by decide)
  have h23 := entranceAddr_lt_entranceAddr f c (k := 2) (k' := 3) (by decide)
  have h34 := entranceAddr_lt_entranceAddr f c (k := 3) (k' := 4) (by decide)
  refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
    List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩⟩⟩
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega

/-! ### The coupons of the replay table -/

section Table

variable {E} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- The coupon of the replay table at the number of a label is the entry of the label. -/
theorem replayTable_coupon_number (x : TableLabel (TableBank DL DR) St Cat) :
    (I.replayTable FD typing).alphabet.coupon (TableLabel.number x) = I.tableEntry x := by
  have h6 := TableLabel.six_le_number x
  have notL : TableLabel.number x ≠ (I.replayTable FD typing).strip false := by
    change TableLabel.number x ≠ tableStrip false
    simp only [tableStrip, Bool.false_eq_true, ite_false]
    omega
  have notR : TableLabel.number x ≠ (I.replayTable FD typing).strip true := by
    change TableLabel.number x ≠ tableStrip true
    simp only [tableStrip, ite_true]
    omega
  rw [ReplayTable.alphabet_coupon_physical _ notL notR]
  funext U V o i
  have c0 : TableLabel.number x ≠ (I.replayTable FD typing).L.copy := by
    change TableLabel.number x ≠ 0
    omega
  have c1 : TableLabel.number x ≠ (I.replayTable FD typing).L.cornerP := by
    change TableLabel.number x ≠ 1
    omega
  have c2 : TableLabel.number x ≠ (I.replayTable FD typing).L.cornerQ := by
    change TableLabel.number x ≠ 2
    omega
  simp only [physicalAlphabet, c0, c1, c2, ite_false]
  change I.tableCoupon (TableLabel.number x) U V o i = _
  rw [I.tableCoupon_number]

/-- The entry of a completed coupon on its word. -/
theorem tableEntry_completed (c : Cat) (o : List ℕ) :
    I.tableEntry (.completed c) [] (I.Cpl.word c) o [] = I.Cpl.entry c o := by
  change (if ([] : Word) = [] ∧ I.Cpl.word c = I.Cpl.word c ∧ ([] : List ℕ) = [] then I.Cpl.entry c o else 0) = _
  simp only [and_self, ite_true]

/-- The entry of a vacuum on the dual letter of its current. -/
theorem tableEntry_vacuum (s : Bool) (M : TableBank DL DR s) (o : List ℕ) :
    I.tableEntry (.vacuum s M) [] [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, true)] o [] =
      bankVacState E s M o := by
  cases s
  · change (if ([] : Word) = [] ∧ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false M, true)] =
        [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false M, true)] ∧ ([] : List ℕ) = []
        then E.vacStateL M o else 0) = _
    simp only [and_self, ite_true]
    rfl
  · change (if ([] : Word) = [] ∧ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true M, true)] =
        [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true M, true)] ∧ ([] : List ℕ) = []
        then E.vacStateR M o else 0) = _
    simp only [and_self, ite_true]
    rfl

/-- The entry of a field decoder on its word. -/
theorem tableEntry_fieldDecoder_word (s : Bool) (m : St s) (o : List ℕ) :
    I.tableEntry (.fieldDecoder s m) [] (I.fieldWord s m ++ [(E.strandLetter s, false)]) o [] = I.fieldEntry s m o := by
  change (if ([] : Word) = [] ∧ I.fieldWord s m ++ [(E.strandLetter s, false)] =
      I.fieldWord s m ++ [(E.strandLetter s, false)] ∧ ([] : List ℕ) = [] then I.fieldEntry s m o else 0) = _
  simp only [and_self, ite_true]

/-- The number of every old label is an old label of the replay table. -/
theorem number_mem_oldLabels (x : TableLabel (TableBank DL DR) St Cat) (hx : x.IsOld = true) :
    TableLabel.number x ∈ (I.replayTable FD typing).oldLabels :=
  (TableLabel.mem_numbersWhere _ _).mpr ⟨x, hx, rfl⟩

/-- The number of every vacuum label is a vacuum of the replay table. -/
theorem number_mem_vacua (s : Bool) (M : TableBank DL DR s) :
    TableLabel.number (TableLabel.vacuum (St := St) (Cat := Cat) s M) ∈ (I.replayTable FD typing).vacua s :=
  (TableLabel.mem_numbersWhere _ _).mpr ⟨_, by simp [TableLabel.isVacuum], rfl⟩

/-- The number of a completed label is not a vacuum. -/
theorem number_completed_not_vacua (c : Cat) (s : Bool) :
    TableLabel.number (TableLabel.completed (Bank := TableBank DL DR) (St := St) c) ∉
      (I.replayTable FD typing).vacua s := by
  intro h
  obtain ⟨x, hx, e⟩ := (TableLabel.mem_numbersWhere _ _).mp h
  rw [TableLabel.number_injective e] at hx
  simp [TableLabel.isVacuum] at hx

/-- The number of every decoder label is a decoder of the replay table. -/
theorem number_mem_decoders (s : Bool) (x : TableLabel (TableBank DL DR) St Cat) (hx : x.IsDecoder s = true) :
    TableLabel.number x ∈ (I.replayTable FD typing).decoders s :=
  (TableLabel.mem_numbersWhere _ _).mpr ⟨x, hx, rfl⟩

/-- The strand letters of the replay table are those of the entrance. -/
theorem replayTable_strand (s : Bool) : (I.replayTable FD typing).L.strand s = E.strandLetter s := by
  cases s <;> rfl

end Table

/-! ### The completed coupons of the seed on the entrance program -/

section Construction

variable {E} (data : EntranceSeedData E N) (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label)

/-- The five words of the completed coupon `c`: its open word, the dual letters of the currents `M_B` and `M_A` of its
two vacua, the vacuum word `[(M_B, true), (M_A, true)]` and the word of the coupon. -/
def seedWords (c : SeedCat D N) : Fin 5 → Word
  | 0 => data.word c
  | 1 => [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), true)]
  | 2 => [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), true)]
  | 3 => [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), true),
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), true)]
  | 4 => data.word c ++ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)]

/-- The label of the vacuum of the current `M_B` of a completed coupon. -/
def seedLabelB (c : SeedCat D N) : ℕ :=
  TableLabel.number
    (TableLabel.vacuum (Bank := TableBank DL DR) (St := NormalState D N) (Cat := SeedCat D N) true (b c))

/-- The label of the vacuum of the current `M_A` of a completed coupon. -/
def seedLabelA (c : SeedCat D N) : ℕ :=
  TableLabel.number
    (TableLabel.vacuum (Bank := TableBank DL DR) (St := NormalState D N) (Cat := SeedCat D N) false (a c))

/-- The label of a completed coupon. -/
def seedLabelC (c : SeedCat D N) : ℕ :=
  TableLabel.number (TableLabel.completed (Bank := TableBank DL DR) (St := NormalState D N) c)

/-- Every letter of a seed word is an old letter. -/
theorem seedWords_old (c : SeedCat D N) (k : Fin 5) : ∀ x ∈ seedWords data a b c k, x.1 ∈ E.oldLetters := by
  have hA : bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c) ∈ E.oldLetters :=
    (E.mem_oldLetters _).mpr ⟨_, rfl⟩
  have hB : bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c) ∈ E.oldLetters :=
    (E.mem_oldLetters _).mpr ⟨_, rfl⟩
  intro x hx
  fin_cases k
  · exact data.old c x hx
  · simp only [seedWords, List.mem_singleton] at hx
    rw [hx]
    exact hB
  · simp only [seedWords, List.mem_singleton] at hx
    rw [hx]
    exact hA
  · simp only [seedWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx <;> rw [hx]
    · exact hB
    · exact hA
  · simp only [seedWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · exact data.old c x hx
    · rw [hx]
      exact hA
    · rw [hx]
      exact hB

end Construction

/-- A list valid for the old dimensions of an old word is valid for the alphabet of the table. -/
theorem valid_alphabet_of_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {W : Word}
    (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) {l : List ℕ} (valid : Valid T.old.dim W l) : Valid T.alphabet.dim W l :=
  T.valid_alphabet_of_old old valid

section Owner

variable {E} (data : EntranceSeedData E N) (Cpl₀ : E.CompletedCoupons (SeedCat D N))
  (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label) (σ τ : SeedCat D N → E.K.K) (hτ : ∀ c, τ c ≠ 0)

set_option maxHeartbeats 1000000 in
/-- **The owner of a completed coupon of the seed evaluates to its state** (Section 14): on the open word of the
coupon, the owner of the rescaled completed coupon is the rescaling times the completion scale times the state. -/
theorem seedOwner_eval
    (hword : ∀ c, Cpl₀.word c = data.word c ++
      [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)])
    (law : ∀ c o, Valid E.dim (data.word c) o →
      ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
          Cpl₀.entry c (o ++ [x.val, y.val]) * E.vacStateL (a c) [x.val] * E.vacStateR (b c) [y.val] =
            σ c * (data.packet c).stateEntry (data.state c) o)
    (FD : (EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).FieldDecoderSquares)
    (typing : RouteTyping) (c : SeedCat D N) (o : List ℕ) (vo : Valid E.dim (data.word c) o) :
    (entranceOwner (seedWords data a b) (seedLabelB (DL := DL) b) (seedLabelA (DR := DR) a)
        (seedLabelC (DL := DL) (DR := DR)) c).eval
        ((EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).replayTable FD typing).alphabet
        (spellAll 0 (entranceWordList (seedWords data a b))) o [] =
      τ c * σ c * (data.packet c).stateEntry (data.state c) o := by
  set I := EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport with hI
  set T := I.replayTable FD typing with hT
  set f := seedWords data a b with hf
  set ws := spellAll 0 (entranceWordList f) with hws
  have hw : ∀ k, ws.word (entranceAddr f c k) = f c k := fun k => entranceAddr_word f c k
  have he : ws.word (spellAddr 0 (entranceWordList f) 0) = [] := entranceEmpty_word f
  have hc : ws.word (entranceAddr f c 4) =
      ws.word (entranceAddr f c 0) ++ WordNode.dualWord (ws.word (entranceAddr f c 3)) := by
    rw [hw, hw, hw]
    simp [f, seedWords, WordNode.dualWord]
  have hBA : ws.word (entranceAddr f c 1) ++ ws.word (entranceAddr f c 2) = ws.word (entranceAddr f c 3) := by
    rw [hw, hw, hw]
    rfl
  have oldV : ∀ x ∈ f c 0, x.1 ∈ T.oldLetters := seedWords_old data a b c 0
  have old3 : ∀ x ∈ f c 3, x.1 ∈ T.oldLetters := seedWords_old data a b c 3
  have voT : Valid T.alphabet.dim (ws.word (entranceAddr f c 0)) o := by
    rw [hw]
    exact valid_alphabet_of_old T oldV vo
  rw [entranceOwner, T.completedOwner_eval ws _ _ _ _ _ _ _ _ _ _ he hc rfl hBA o voT, hw 3, hw 4, hw 1, hw 2]
  have h4 : f c 4 = I.Cpl.word c := (hword c).symm
  have key : ∀ m, Valid T.alphabet.dim (f c 3) m →
      T.alphabet.coupon (seedLabelC (DL := DL) (DR := DR) c) [] (f c 4) (o ++ m.reverse) [] *
        (T.alphabet.coupon (seedLabelB (DL := DL) b c) [] (f c 1) (m.take (f c 1).length) [] *
          T.alphabet.coupon (seedLabelA (DR := DR) a c) [] (f c 2) (m.drop (f c 1).length) []) =
      τ c * Cpl₀.entry c (o ++ m.reverse) * (E.vacStateR (b c) (m.take 1) * E.vacStateL (a c) (m.drop 1)) := by
    intro m _
    rw [seedLabelC, seedLabelB, seedLabelA, replayTable_coupon_number, replayTable_coupon_number,
      replayTable_coupon_number, h4, tableEntry_completed]
    change τ c * Cpl₀.entry c (o ++ m.reverse) *
      (I.tableEntry (.vacuum true (b c)) []
          [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), true)] (m.take 1) [] *
        I.tableEntry (.vacuum false (a c)) []
          [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), true)] (m.drop 1) []) = _
    rw [tableEntry_vacuum, tableEntry_vacuum]
    rfl
  rw [sumOver_congr T.alphabet.dim (f c 3) key, T.sumOver_old_dim (f c 3) old3]
  change ∑ i : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
      ∑ j : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
        τ c * Cpl₀.entry c (o ++ [i.val, j.val].reverse) *
          (E.vacStateR (b c) ([i.val, j.val].take 1) * E.vacStateL (a c) ([i.val, j.val].drop 1)) = _
  rw [mul_assoc, ← law c o vo, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  ring

end Owner

/-! ### The owners of the seed on the replay table -/

section Owners

variable {E} (data : EntranceSeedData E N) (Cpl₀ : E.CompletedCoupons (SeedCat D N))
  (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label) (τ : SeedCat D N → E.K.K) (hτ : ∀ c, τ c ≠ 0)
  (FD : (EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).FieldDecoderSquares)
  (typing : RouteTyping)

/-- The replay table of the rescaled completed coupons of the seed and the field decoders. -/
abbrev seedReplayTable : ReplayTable E.K.K :=
  (EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).replayTable FD typing

/-- The word program of the entrance. -/
abbrev seedWordProgram : WordProgram := spellAll 0 (entranceWordList (seedWords data a b))

/-- The owner recipe of a completed coupon of the seed. -/
abbrev seedOwner (c : SeedCat D N) : Expr :=
  entranceOwner (seedWords data a b) (seedLabelB (DL := DL) b) (seedLabelA (DR := DR) a)
    (seedLabelC (DL := DL) (DR := DR)) c

/-- The seed word program stores the seed words at their entrance addresses. -/
theorem seedWordProgram_word (c : SeedCat D N) (k : Fin 5) :
    (seedWordProgram data a b).word (entranceAddr (seedWords data a b) c k) = seedWords data a b c k :=
  entranceAddr_word _ c k

/-- Every letter of every word of the seed word program is an old letter. -/
theorem seedWordProgram_old : ∀ w, ∀ x ∈ (seedWordProgram data a b).word w, x.1 ∈ E.oldLetters := by
  intro w
  refine spellAll_word_letters _ (fun l => l ∈ E.oldLetters) ?_ w
  intro v hv x hx
  simp only [entranceWordList, List.mem_cons, List.mem_ofFn] at hv
  rcases hv with rfl | ⟨p, rfl⟩
  · simp at hx
  · exact seedWords_old data a b _ _ x hx

/-- Every seed owner lies within the seed word program. -/
theorem seedOwner_within (c : SeedCat D N) : (seedOwner data a b c).Within (seedWordProgram data a b).length :=
  entranceOwner_within _ _ _ _ c

/-- Every label of a seed owner is an old label of the seed replay table. -/
theorem seedOwner_labels (c : SeedCat D N) :
    ∀ l ∈ (seedOwner data a b c).labels, l ∈ (seedReplayTable data Cpl₀ τ hτ FD typing).oldLabels := by
  intro l hl
  rw [seedOwner, entranceOwner_labels] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact number_mem_oldLabels _ FD typing _ rfl
  · exact number_mem_oldLabels _ FD typing _ rfl
  · exact number_mem_oldLabels _ FD typing _ rfl

/-- Every seed owner is in normal form. -/
theorem seedOwner_normal (c : SeedCat D N) :
    (seedReplayTable data Cpl₀ τ hτ FD typing).OwnerNormalForm (seedWordProgram data a b) (seedOwner data a b c) := by
  have hw := seedWordProgram_word data a b c
  have he : (seedWordProgram data a b).word (spellAddr 0 (entranceWordList (seedWords data a b)) 0) = [] :=
    entranceEmpty_word _
  have hc : (seedWordProgram data a b).word (entranceAddr (seedWords data a b) c 4) =
      (seedWordProgram data a b).word (entranceAddr (seedWords data a b) c 0) ++
        WordNode.dualWord ((seedWordProgram data a b).word (entranceAddr (seedWords data a b) c 3)) := by
    rw [hw, hw, hw]
    simp [seedWords, WordNode.dualWord]
  refine (seedReplayTable data Cpl₀ τ hτ FD typing).completedOwner_normalForm _ _ _ _ _ _ _ _ _ _ _ he hc rfl
    (number_mem_vacua _ FD typing true (b c)) (number_mem_vacua _ FD typing false (a c))
    (number_mem_oldLabels _ FD typing _ rfl) (fun h => by cases h) (number_completed_not_vacua _ FD typing c)
    ?_ ?_
  · rw [hw]
    exact seedWords_old data a b c 0
  · rw [hw]
    exact seedWords_old data a b c 3

/-- **The owner of a completed coupon of the seed is typed on its open word** (Section 14). -/
theorem seedOwner_typed (c : SeedCat D N) :
    RecipeTyped (seedWordProgram data a b) (seedOwner data a b c) (data.word c) := by
  have hw := seedWordProgram_word data a b c
  have he : (seedWordProgram data a b).word (spellAddr 0 (entranceWordList (seedWords data a b)) 0) = [] :=
    entranceEmpty_word _
  refine ⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Expr.tgt, Expr.src, hw]
    simp [seedWords, WordNode.dualWord]
  · simp only [completedMap, Expr.tgt, Expr.src, hw, he, List.nil_append]
    rfl
  · simp only [seedOwner, entranceOwner, completedOwner, Expr.src, he, List.append_nil]
  · simp only [seedOwner, entranceOwner, completedOwner, completedMap, Expr.tgt, hw, List.append_nil]
    rfl

end Owners

/-! ### The identities of the owners of the seed -/

section Values

variable {E} (data : EntranceSeedData E N) (Cpl₀ : E.CompletedCoupons (SeedCat D N))
  (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label) (σ τ κ : SeedCat D N → E.K.K) (hτ : ∀ c, τ c ≠ 0)
  (FD : (EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).FieldDecoderSquares)
  (typing : RouteTyping)

set_option maxHeartbeats 1000000 in
/-- **The junction identity of the seed** (Section 14): the owner of the rescaled junction, contracted with
the class vector of the string of its grade, is the product of the class vectors of the strings of degree one and of
the predecessor grade. -/
theorem seedOwner_jnValue
    (hword : ∀ c, Cpl₀.word c = data.word c ++
      [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)])
    (law : ∀ c o, Valid E.dim (data.word c) o →
      ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
          Cpl₀.entry c (o ++ [x.val, y.val]) * E.vacStateL (a c) [x.val] * E.vacStateR (b c) [y.val] =
            σ c * (data.packet c).stateEntry (data.state c) o)
    (hscale : ∀ c, τ c * σ c * κ c = 1)
    (jnLaw : ∀ s (j : Fin N) x, x < q → ∀ w y'', Valid E.dim (data.str s 1) w →
      Valid E.dim (data.str s (predGrade N (j.val + 1))) y'' →
      sumOver E.dim (data.str s (j.val + 1)) (fun y => (data.packet (.inl (s, j))).stateEntry
        (data.state (.inl (s, j))) (y ++ (w.reverse ++ y''.reverse)) * data.vec s (j.val + 1) x y) =
        κ (.inl (s, j)) * (data.vec s 1 x w * data.vec s (predGrade N (j.val + 1)) x y''))
    (s : Bool) (j : Fin N) (x : ℕ) (hx : x < q) (w y'' : List ℕ)
    (vw : Valid (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (data.str s 1) w)
    (vy : Valid (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (data.str s (predGrade N (j.val + 1))) y'') :
    sumOver (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (data.str s (j.val + 1)) (fun y =>
      (seedOwner data a b (.inl (s, j))).eval (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet
        (seedWordProgram data a b) (y ++ (w.reverse ++ y''.reverse)) [] * data.vec s (j.val + 1) x y) =
      data.vec s 1 x w * data.vec s (predGrade N (j.val + 1)) x y'' := by
  set T := seedReplayTable data Cpl₀ τ hτ FD typing with hT
  have vw' : Valid E.dim (data.str s 1) w := T.valid_old_dim (data.strOld s 1) vw
  have vy' : Valid E.dim (data.str s (predGrade N (j.val + 1))) y'' := T.valid_old_dim (data.strOld s _) vy
  have step : ∀ y, Valid T.old.dim (data.str s (j.val + 1)) y →
      (seedOwner data a b (.inl (s, j))).eval T.alphabet (seedWordProgram data a b)
          (y ++ (w.reverse ++ y''.reverse)) [] * data.vec s (j.val + 1) x y =
        (τ (.inl (s, j)) * σ (.inl (s, j))) * ((data.packet (.inl (s, j))).stateEntry (data.state (.inl (s, j)))
          (y ++ (w.reverse ++ y''.reverse)) * data.vec s (j.val + 1) x y) := by
    intro y vy0
    have vo : Valid E.dim (data.word (.inl (s, j))) (y ++ (w.reverse ++ y''.reverse)) := by
      rw [data.jnWord s j]
      exact List.rel_append vy0 (List.rel_append (valid_dualWord_reverse vw') (valid_dualWord_reverse vy'))
    rw [seedOwner_eval data Cpl₀ a b σ τ hτ hword law FD typing _ _ vo]
    ring
  calc _ = sumOver T.old.dim (data.str s (j.val + 1)) (fun y => (τ (.inl (s, j)) * σ (.inl (s, j))) *
        ((data.packet (.inl (s, j))).stateEntry (data.state (.inl (s, j))) (y ++ (w.reverse ++ y''.reverse)) *
          data.vec s (j.val + 1) x y)) := by
        rw [T.sumOver_old_dim _ (data.strOld s _)]
        exact sumOver_congr _ _ step
    _ = (τ (.inl (s, j)) * σ (.inl (s, j))) *
        (κ (.inl (s, j)) * (data.vec s 1 x w * data.vec s (predGrade N (j.val + 1)) x y'')) := by
        rw [sumOver_mul_left]
        congr 1
        exact jnLaw s j x hx w y'' vw' vy'
    _ = _ := by rw [← mul_assoc, hscale, one_mul]

set_option maxHeartbeats 1000000 in
/-- **The vertex identity of the seed** (Lemma 14.13, Section 14 and Lemma 14.20): the owner of the
rescaled vertex state,
contracted with the field decoder of its normalized state over the input word, is the field of the state times a power
of the gauge times the class vector of the string of its grade. -/
theorem seedOwner_vertexValue
    (hword : ∀ c, Cpl₀.word c = data.word c ++
      [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)])
    (law : ∀ c o, Valid E.dim (data.word c) o →
      ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
          Cpl₀.entry c (o ++ [x.val, y.val]) * E.vacStateL (a c) [x.val] * E.vacStateR (b c) [y.val] =
            σ c * (data.packet c).stateEntry (data.state c) o)
    (hscale : ∀ c, τ c * σ c * κ c = 1)
    (vxLaw : ∀ s (m : NormalState D N s) x, x < q → ∀ t, Valid E.dim (data.str s (m.1.2.val + 1)) t →
      sumOver E.dim (WordNode.dualWord (data.dd s m).word) (fun z =>
        (data.packet (.inr (.inl ⟨s, m⟩))).stateEntry (data.state (.inr (.inl ⟨s, m⟩))) (t.reverse ++ z.reverse) *
          (data.dd s m).entry (z ++ [x])) =
        κ (.inr (.inl ⟨s, m⟩)) * (E.ι (((framedFieldsOf D s).getD m.1.1.val fun _ => 0) x) *
          data.gauge s x ^ (m.1.2.val + 1) * data.vec s (m.1.2.val + 1) x t))
    (s : Bool) (m : NormalState D N s) (x : ℕ) (hx : x < q) (t : List ℕ)
    (vt : Valid (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (data.str s (m.1.2.val + 1)) t) :
    sumOver (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (WordNode.dualWord (data.dd s m).word) (fun z =>
      (seedOwner data a b (.inr (.inl ⟨s, m⟩))).eval (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet
          (seedWordProgram data a b) (t.reverse ++ z.reverse) [] *
        (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.coupon
          (TableLabel.number (TableLabel.fieldDecoder (Bank := TableBank DL DR) (Cat := SeedCat D N) s m)) []
          (WordNode.dualWord (data.dd s m).word ++ [((seedReplayTable data Cpl₀ τ hτ FD typing).L.strand s, false)])
          (z ++ [x]) []) =
      E.ι 1 * E.ι (((framedFieldsOf D s).getD m.1.1.val fun _ => 0) x) * data.gauge s x ^ (m.1.2.val + 1) *
        data.vec s (m.1.2.val + 1) x t := by
  set T := seedReplayTable data Cpl₀ τ hτ FD typing with hT
  set I := EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport with hI
  have oldZ : ∀ x ∈ WordNode.dualWord (data.dd s m).word, x.1 ∈ T.oldLetters := by
    intro x hx
    obtain ⟨y, hy, e⟩ := mem_dualWord_fst hx
    rw [← e]
    exact (data.dd s m).old y hy
  have vt' : Valid E.dim (data.str s (m.1.2.val + 1)) t := T.valid_old_dim (data.strOld s _) vt
  have step : ∀ z, Valid T.old.dim (WordNode.dualWord (data.dd s m).word) z →
      (seedOwner data a b (.inr (.inl ⟨s, m⟩))).eval T.alphabet (seedWordProgram data a b) (t.reverse ++ z.reverse) [] *
        T.alphabet.coupon
          (TableLabel.number (TableLabel.fieldDecoder (Bank := TableBank DL DR) (Cat := SeedCat D N) s m))
          [] (WordNode.dualWord (data.dd s m).word ++ [(T.L.strand s, false)]) (z ++ [x]) [] =
        (τ (.inr (.inl ⟨s, m⟩)) * σ (.inr (.inl ⟨s, m⟩))) *
          ((data.packet (.inr (.inl ⟨s, m⟩))).stateEntry (data.state (.inr (.inl ⟨s, m⟩))) (t.reverse ++ z.reverse) *
            (data.dd s m).entry (z ++ [x])) := by
    intro z vz
    have vo : Valid E.dim (data.word (.inr (.inl ⟨s, m⟩))) (t.reverse ++ z.reverse) := by
      rw [data.vxWord s m]
      exact List.rel_append (valid_dualWord_reverse vt') (valid_reverse_of_dualWord vz)
    rw [seedOwner_eval data Cpl₀ a b σ τ hτ hword law FD typing _ _ vo, replayTable_coupon_number,
      replayTable_strand]
    change τ _ * σ _ * _ * I.tableEntry (.fieldDecoder s m) [] (I.fieldWord s m ++ [(E.strandLetter s, false)])
      (z ++ [x]) [] = _
    rw [tableEntry_fieldDecoder_word]
    change τ _ * σ _ * _ * (data.dd s m).entry (z ++ [x]) = _
    ring
  calc _ = sumOver T.old.dim (WordNode.dualWord (data.dd s m).word) (fun z =>
        (τ (.inr (.inl ⟨s, m⟩)) * σ (.inr (.inl ⟨s, m⟩))) *
          ((data.packet (.inr (.inl ⟨s, m⟩))).stateEntry (data.state (.inr (.inl ⟨s, m⟩))) (t.reverse ++ z.reverse) *
            (data.dd s m).entry (z ++ [x]))) := by
        rw [T.sumOver_old_dim _ oldZ]
        exact sumOver_congr _ _ step
    _ = (τ (.inr (.inl ⟨s, m⟩)) * σ (.inr (.inl ⟨s, m⟩))) * (κ (.inr (.inl ⟨s, m⟩)) *
        (E.ι (((framedFieldsOf D s).getD m.1.1.val fun _ => 0) x) * data.gauge s x ^ (m.1.2.val + 1) *
          data.vec s (m.1.2.val + 1) x t)) := by
        rw [sumOver_mul_left]
        congr 1
        exact vxLaw s m x hx t vt'
    _ = _ := by rw [← mul_assoc, hscale, one_mul, map_one, one_mul]

set_option maxHeartbeats 1000000 in
/-- **The edge identity of the seed** (Lemma 14.13): the owner of the rescaled edge coupon, contracted with the class
vectors of the strings of degree one of the two shores and the gauges, is the square of the block. -/
theorem seedOwner_edgeValue
    (hword : ∀ c, Cpl₀.word c = data.word c ++
      [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)])
    (law : ∀ c o, Valid E.dim (data.word c) o →
      ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
          Cpl₀.entry c (o ++ [x.val, y.val]) * E.vacStateL (a c) [x.val] * E.vacStateR (b c) [y.val] =
            σ c * (data.packet c).stateEntry (data.state c) o)
    (hscale : ∀ c, τ c * σ c * κ c = 1)
    (edgeLaw : ∀ x y, x < q → y < q →
      data.gauge false x * data.gauge true y * sumOver E.dim (data.str true 1) (fun w =>
        sumOver E.dim (data.str false 1)
        (fun w' => data.vec true 1 y w * (data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ())))
          (w ++ w') * data.vec false 1 x w')) =
        κ (.inr (.inr ())) * E.ι (framedBlock D x y ^ 2))
    (x y : ℕ) (hx : x < q) (hy : y < q) :
    data.gauge false x * data.gauge true y *
      sumOver (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (data.str true 1) (fun w =>
        sumOver (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet.dim (data.str false 1) (fun w' =>
          data.vec true 1 y w * (seedOwner data a b (.inr (.inr ()))).eval
            (seedReplayTable data Cpl₀ τ hτ FD typing).alphabet (seedWordProgram data a b) (w ++ w') [] *
            data.vec false 1 x w')) =
      E.ι (1 * framedBlock D x y ^ 2) := by
  set T := seedReplayTable data Cpl₀ τ hτ FD typing with hT
  have step : ∀ w, Valid T.old.dim (data.str true 1) w → ∀ w', Valid T.old.dim (data.str false 1) w' →
      data.vec true 1 y w * (seedOwner data a b (.inr (.inr ()))).eval T.alphabet (seedWordProgram data a b)
          (w ++ w') [] * data.vec false 1 x w' =
        (τ (.inr (.inr ())) * σ (.inr (.inr ()))) * (data.vec true 1 y w *
          (data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ()))) (w ++ w') *
            data.vec false 1 x w') := by
    intro w vw w' vw'
    have vo : Valid E.dim (data.word (.inr (.inr ()))) (w ++ w') := by
      rw [data.edgeWord]
      exact List.rel_append vw vw'
    rw [seedOwner_eval data Cpl₀ a b σ τ hτ hword law FD typing _ _ vo]
    ring
  calc _ = data.gauge false x * data.gauge true y * sumOver E.dim (data.str true 1) (fun w =>
        (τ (.inr (.inr ())) * σ (.inr (.inr ()))) * sumOver E.dim (data.str false 1) (fun w' =>
          data.vec true 1 y w * (data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ()))) (w ++ w') *
            data.vec false 1 x w')) := by
        rw [T.sumOver_old_dim _ (data.strOld true 1)]
        congr 1
        refine sumOver_congr _ _ fun w vw => ?_
        rw [T.sumOver_old_dim _ (data.strOld false 1), ← sumOver_mul_left]
        exact sumOver_congr _ _ fun w' vw' => step w vw w' vw'
    _ = (τ (.inr (.inr ())) * σ (.inr (.inr ()))) * (κ (.inr (.inr ())) * E.ι (framedBlock D x y ^ 2)) := by
        rw [sumOver_mul_left, ← edgeLaw x y hx hy]
        ring
    _ = _ := by rw [← mul_assoc, hscale, one_mul, one_mul]

end Values

/-! ### The entrance coupons -/

/-- The junction of the grade `j`, read in `[1, N]`, as a coupon of the seed. -/
def entranceGradeIndex (hN : 0 < N) (j : ℕ) : Fin N :=
  ⟨gradeOf N j - 1, by have := gradeOf_le N j hN; have := gradeOf_pos N j; omega⟩

/-- The grade index of `j` is `j - 1`. -/
theorem entranceGradeIndex_val (hN : 0 < N) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ N) :
    (entranceGradeIndex hN j).val + 1 = j := by
  have h : (j - 1) % N = j - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [entranceGradeIndex, gradeOf, h]
  omega

section Entrance

variable {E} (data : EntranceSeedData E N) (Cpl₀ : E.CompletedCoupons (SeedCat D N))
  (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label) (σ τ κ : SeedCat D N → E.K.K) (hτ : ∀ c, τ c ≠ 0)
  (FD : (EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).FieldDecoderSquares)
  (typing : RouteTyping)

set_option maxHeartbeats 2000000 in
/-- **The entrance coupons of the seed** (Lemmas 14.20 and 14.13): the strings with their class vectors, the owners of
the rescaled junctions, vertex states and edge coupon over the entrance program, the field decoders of the normalized
vertex states, the gauge, and the constants one. -/
def seedEntrance
    (hword : ∀ c, Cpl₀.word c = data.word c ++
      [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)])
    (law : ∀ c o, Valid E.dim (data.word c) o →
      ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
          Cpl₀.entry c (o ++ [x.val, y.val]) * E.vacStateL (a c) [x.val] * E.vacStateR (b c) [y.val] =
            σ c * (data.packet c).stateEntry (data.state c) o)
    (hscale : ∀ c, τ c * σ c * κ c = 1)
    (jnLaw : ∀ s (j : Fin N) x, x < q → ∀ w y'', Valid E.dim (data.str s 1) w →
      Valid E.dim (data.str s (predGrade N (j.val + 1))) y'' →
      sumOver E.dim (data.str s (j.val + 1)) (fun y => (data.packet (.inl (s, j))).stateEntry
        (data.state (.inl (s, j))) (y ++ (w.reverse ++ y''.reverse)) * data.vec s (j.val + 1) x y) =
        κ (.inl (s, j)) * (data.vec s 1 x w * data.vec s (predGrade N (j.val + 1)) x y''))
    (vxLaw : ∀ s (m : NormalState D N s) x, x < q → ∀ t, Valid E.dim (data.str s (m.1.2.val + 1)) t →
      sumOver E.dim (WordNode.dualWord (data.dd s m).word) (fun z =>
        (data.packet (.inr (.inl ⟨s, m⟩))).stateEntry (data.state (.inr (.inl ⟨s, m⟩))) (t.reverse ++ z.reverse) *
          (data.dd s m).entry (z ++ [x])) =
        κ (.inr (.inl ⟨s, m⟩)) * (E.ι (((framedFieldsOf D s).getD m.1.1.val fun _ => 0) x) *
          data.gauge s x ^ (m.1.2.val + 1) * data.vec s (m.1.2.val + 1) x t))
    (edgeLaw : ∀ x y, x < q → y < q →
      data.gauge false x * data.gauge true y * sumOver E.dim (data.str true 1) (fun w =>
        sumOver E.dim (data.str false 1)
        (fun w' => data.vec true 1 y w * (data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ())))
          (w ++ w') * data.vec false 1 x w')) =
        κ (.inr (.inr ())) * E.ι (framedBlock D x y ^ 2)) :
    EntranceCoupons (seedReplayTable data Cpl₀ τ hτ FD typing) E.ι (framedBlock D) (fun s => normalField D N s) where
  N := N
  N_pos := data.N_pos
  str := data.str
  strOld := data.strOld
  strBased := data.strBased
  vec := data.vec
  matched := by
    intro s j h1 h2 i k hi hk y' vy'
    rw [ReplayTable.sumOver_old_dim _ _ (data.strOld s j)]
    exact data.matched s j h1 h2 i k hi hk y' (ReplayTable.valid_old_dim _ (data.strOld s j) vy')
  fixedWords := seedWordProgram data a b
  fixedOld := fun w _ x hx => seedWordProgram_old data a b w x hx
  jn s j := seedOwner data a b (.inl (s, entranceGradeIndex data.N_pos j))
  jnWithin _ _ := seedOwner_within data a b _
  jnLabels _ _ := seedOwner_labels data Cpl₀ a b τ hτ FD typing _
  jnNormal _ _ := seedOwner_normal data Cpl₀ a b τ hτ FD typing _
  jnValue := by
    intro s j h1 h2 x hx w y'' vw vy
    have hj := entranceGradeIndex_val data.N_pos j h1 h2
    set j' := entranceGradeIndex data.N_pos j with hj'
    clear_value j'
    subst hj
    exact seedOwner_jnValue data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw s j' x hx w y'' vw vy
  fieldCount s := normalCount D N s
  grade s n := normalGrade D N s n
  grade_pos s n := by
    unfold normalGrade
    split <;> omega
  grade_le s n := by
    unfold normalGrade
    split
    · next h => exact (normalAt D N s n h).1.2.isLt
    · exact data.N_pos
  dec s n := if h : n < normalCount D N s then
      TableLabel.number (TableLabel.fieldDecoder (Bank := TableBank DL DR) (Cat := SeedCat D N) s (normalAt D N s n h))
    else TableLabel.number (TableLabel.unitDecoder (Bank := TableBank DL DR) (St := NormalState D N)
      (Cat := SeedCat D N) s)
  decMem s n := by
    split
    · exact number_mem_decoders _ FD typing s _ (by simp [TableLabel.IsDecoder])
    · exact number_mem_decoders _ FD typing s _ (by simp [TableLabel.IsDecoder])
  zword s n := if h : n < normalCount D N s then WordNode.dualWord (data.dd s (normalAt D N s n h)).word else []
  zOld s n := by
    split
    · intro x hx
      obtain ⟨y, hy, e⟩ := mem_dualWord_fst hx
      rw [← e]
      exact (data.dd s _).old y hy
    · intro x hx
      simp at hx
  zBased s n hn := by
    simp only [hn, dite_true]
    exact data.zBased s _
  zwordNe s n hn := by
    simp only [hn, dite_true]
    intro h
    have := congrArg List.length h
    rw [length_dualWord, List.length_nil] at this
    exact data.ddWord s _ (List.eq_nil_of_length_eq_zero this)
  vnode s n := if h : n < normalCount D N s then seedOwner data a b (.inr (.inl ⟨s, normalAt D N s n h⟩))
    else seedOwner data a b (.inr (.inr ()))
  vnodeWithin s n := by
    split
    · exact seedOwner_within data a b _
    · exact seedOwner_within data a b _
  vnodeLabels s n := by
    split
    · exact seedOwner_labels data Cpl₀ a b τ hτ FD typing _
    · exact seedOwner_labels data Cpl₀ a b τ hτ FD typing _
  vnodeNormal s n := by
    split
    · exact seedOwner_normal data Cpl₀ a b τ hτ FD typing _
    · exact seedOwner_normal data Cpl₀ a b τ hτ FD typing _
  vconst _ _ := 1
  vconst_ne _ _ := one_ne_zero
  gauge := data.gauge
  gauge_pow := data.gauge_pow
  vertexValue := by
    intro s n hn x hx t vt
    simp only [normalField, normalGrade, hn, dite_true] at vt ⊢
    exact seedOwner_vertexValue data Cpl₀ a b σ τ κ hτ FD typing hword law hscale vxLaw s _ x hx t vt
  edge := seedOwner data a b (.inr (.inr ()))
  edgeWithin := seedOwner_within data a b _
  edgeLabels := seedOwner_labels data Cpl₀ a b τ hτ FD typing _
  edgeNormal := seedOwner_normal data Cpl₀ a b τ hτ FD typing _
  econst := 1
  econst_ne := one_ne_zero
  edgeValue := by
    intro x y hx hy
    exact seedOwner_edgeValue data Cpl₀ a b σ τ κ hτ FD typing hword law hscale edgeLaw x y hx hy
  hadamard := by
    intro x y hx hy
    have hx' : x < q := hx
    have hy' : y < q := hy
    change (if h : x < q ∧ y < q then E.H ⟨x, h.1⟩ ⟨y, h.2⟩ else 0) = E.ι (framedBlock D x y)
    simp only [hx', hy', and_self, dite_true, framedBlock]
    change E.ι (D.presentation.block ⟨x, hx'⟩ ⟨y, hy'⟩) ^ 1 = _
    rw [pow_one]
  jnShape _ _ := ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  vnodeShape s n := by
    split
    · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  edgeShape := ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

end Entrance

section Typed

variable {E} (data : EntranceSeedData E N) (Cpl₀ : E.CompletedCoupons (SeedCat D N))
  (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label) (σ τ κ : SeedCat D N → E.K.K) (hτ : ∀ c, τ c ≠ 0)
  (FD : (EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport).FieldDecoderSquares)
  (typing : RouteTyping)

/-- **The recipes of the entrance coupons of the seed are typed** (Section 14): every owner on the
words of its ports. -/
theorem seedEntrance_typed (hword) (law) (hscale) (jnLaw) (vxLaw) (edgeLaw) :
    EntranceTyped (seedReplayTable data Cpl₀ τ hτ FD typing)
      (seedEntrance data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw) where
  vnode s n hn := by
    have hn' : n < normalCount D N s := hn
    have h := seedOwner_typed data a b (.inr (.inl ⟨s, normalAt D N s n hn'⟩))
    rw [data.vxWord] at h
    change RecipeTyped (seedWordProgram data a b)
      (if h : n < normalCount D N s then seedOwner data a b (.inr (.inl ⟨s, normalAt D N s n h⟩))
        else seedOwner data a b (.inr (.inr ())))
      (WordNode.dualWord (data.str s (normalGrade D N s n)) ++ WordNode.dualWord
        (if h : n < normalCount D N s then WordNode.dualWord (data.dd s (normalAt D N s n h)).word else []))
    simp only [hn', dite_true, normalGrade, dualWord_dualWord]
    exact h
  jn s j h1 h2 := by
    have hj := entranceGradeIndex_val data.N_pos j h1 h2
    have h := seedOwner_typed data a b (.inl (s, entranceGradeIndex data.N_pos j))
    rw [data.jnWord, hj] at h
    exact h
  edge := by
    have h := seedOwner_typed data a b (.inr (.inr ()))
    rw [data.edgeWord] at h
    exact h

end Typed

/-- **The inputs of the replay table and its entrance from the data of the seed** (Lemma 14.20, Lemma 14.13 and
Section 14): the
completed coupons of the states of the seed, divided by their completion scales and their constants, and the field
decoders of the normalized vertex states are inputs of the replay table whose field decoders are actual, and on that
table the strings, the owners of the completed coupons and the decoders are entrance coupons with the `N` grades of the
seed, typed on the words of their ports, whose vertex states are the normalized vertex states of the datum. The strings
and the decoder words of the entrance are those of the seed, with their lengths. -/
theorem exists_entranceInput (data : EntranceSeedData E N) (typing : RouteTyping)
    (hdvd : ∀ s, framedOrder D s ∣ N)
    (hstr : ∀ s j, 1 ≤ j → j ≤ N → (data.str s j).length ≤ 2 * N + 1)
    (hdd : ∀ s m, (data.dd s m).word.length ≤ N + 1) :
    ∃ (Cpl : E.CompletedCoupons (SeedCat D N))
      (FD : (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).FieldDecoderSquares),
      (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).FieldDecodersActual FD typing ∧
      EntranceInput (EvenTableInputs.ofData E Cpl data.dd E.tableTransport) FD typing (framedFieldsOf D)
        (framedLegal D) N := by
  obtain ⟨Cpl₀, a, b, σ, hword, hσ, law⟩ := E.exists_completedCoupons data.word data.old data.packet data.vector
    data.state
  choose κj hκj jnLaw using data.jnValue
  choose κv hκv vxLaw using data.vxValue
  obtain ⟨κe, hκe, edgeLaw⟩ := data.edgeValue
  let κ : SeedCat D N → E.K.K := fun c => match c with
    | .inl (s, j) => κj s j
    | .inr (.inl ⟨s, m⟩) => κv s m
    | .inr (.inr _) => κe
  have hκ : ∀ c, κ c ≠ 0 := by
    rintro (⟨s, j⟩ | ⟨s, m⟩ | ⟨⟩)
    · exact hκj s j
    · exact hκv s m
    · exact hκe
  let τ : SeedCat D N → E.K.K := fun c => (σ c * κ c)⁻¹
  have hτ : ∀ c, τ c ≠ 0 := fun c => inv_ne_zero (mul_ne_zero (hσ c) (hκ c))
  have hscale : ∀ c, τ c * σ c * κ c = 1 := fun c => by
    simp only [τ]
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hσ c) (hκ c))]
  obtain ⟨FD, actual⟩ := EvenTableInputs.ofData_decoders (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport typing
    data.own data.oppR data.oppL (fun FD => data.placed _ FD typing)
  refine ⟨rescaleCoupons Cpl₀ τ hτ, FD, actual, framedBlock D, fun s => normalField D N s,
    seedEntrance data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw, rfl, hstr, fun s n => ?_,
    seedEntrance_typed data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw,
    vertexStates_of_normal D N _ rfl rfl hdvd (fun _ => rfl) (fun _ _ _ => rfl)⟩
  change (if h : n < normalCount D N s then WordNode.dualWord (data.dd s (normalAt D N s n h)).word else []).length ≤
    N + 1
  split_ifs with h
  · rw [length_dualWord]
    exact hdd s _
  · simp

end SymPlGH.Decision.Even.Exist
