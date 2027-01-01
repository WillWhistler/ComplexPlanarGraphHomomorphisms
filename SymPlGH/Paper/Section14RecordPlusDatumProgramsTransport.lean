module

public import SymPlGH.Paper.Section14RecordPlusDatumProgramsTables
public import SymPlGH.Paper.Section14RecordProgramTreeTabs

/-!
# The transport of the catalogue at the matrix of the datum, as programs (Section 14.10)

The current of the catalogue of the datum carried past the spelled string of a word is the fold of the transport of
the route (`trW (routeTr κ)`). Past a nonempty string it reads the current only through its canonical name, and its
values are among finitely many numbers (`routeTrValues`). So the transport past a string is a table on the numbers up
to a cut (`trTab`): past a concatenation the composite of the tables, past the dual of a node the second table of the
pair of the node (`datumTrLetters`, `TreeEval.gTabsFrom`). The table of the empty string fixes the cut, the table of a
nonempty string does not, and a current beyond the cut is read at the first name (`trW_beyond`). This is the
transport of the current past the string of a node of the program, by a machine (`datumTrNodeP`), without writing the
string.

The coupon of the map `β` past a wire (`past`) is a table on the keys of the transports of the datum
(`keyAt_table`), read at the spelled string, the current of the wire and the words (`datumPastP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.Section14Record.TreeEval
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run)

/-! ## The transport of the route past a word -/

section Route

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} [StarRing Lp.K] (κ : RouteKeyData (K := Lp.K))

theorem canonName_idem (names : List ℕ) (n : ℕ) : canonName names (canonName names n) = canonName names n := by
  unfold canonName
  by_cases h : n ∈ names
  · simp [h]
  · rw [if_neg h]
    cases names with
    | nil => simp
    | cons a l => simp

/-- **Past a nonempty word the transport reads the current only through its canonical name.** -/
theorem trW_canon : ∀ (W : Word), W ≠ [] → ∀ M : ℕ,
    trW (routeTr κ) W M = trW (routeTr κ) W (canonName κ.names M)
  | [], h, _ => absurd rfl h
  | [x], _, M => by simp [trW, routeTr, canonName_idem]
  | x :: y :: W, _, M => by
      rw [trW, trW_canon (y :: W) (List.cons_ne_nil _ _) M]
      rfl

/-- **The cut of the tables of the transport**: above every name and every value of the transport. -/
def trCut : ℕ := (κ.names ++ routeTrValues κ).foldr max 0 + 1

theorem trCut_foldr_le {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

theorem lt_trCut_of_name {n : ℕ} (h : n ∈ κ.names) : n < trCut κ :=
  Nat.lt_succ_of_le (trCut_foldr_le (List.mem_append_left _ h))

theorem trW_ne_nil_lt : ∀ (W : Word), W ≠ [] → ∀ M, trW (routeTr κ) W M < trCut κ
  | [], h, _ => absurd rfl h
  | x :: W, _, M => by
      rw [trW]
      exact Nat.lt_succ_of_le (trCut_foldr_le (List.mem_append_right _ (routeTr_mem Lp κ x _)))

theorem headD_le_trCut : κ.names.headD 0 < trCut κ := by
  cases h : κ.names with
  | nil => simp [trCut, h]
  | cons a l => exact lt_trCut_of_name κ (by simp [h])

end Route

/-! ## The tables at the matrix of the datum -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "κR" => routeKeyData X (routeTyping X)

/-- The transport of the route past the spelled string of a word. -/
abbrev trF (W : Word) : ℕ → ℕ := trW (routeTr κR) (flatWord (routeBlocks X).wl W)

theorem trF_le (W : Word) {M : ℕ} (hM : M ≤ trCut κR) : trF X W M ≤ trCut κR := by
  by_cases h : flatWord (routeBlocks X).wl W = []
  · simp only [trF, h, trW]; exact hM
  · exact (trW_ne_nil_lt κR _ h M).le

/-- **The table of the transport past the spelled string of a word**, on the numbers up to the cut. -/
def trTab (W : Word) : List ℕ := (List.range (trCut κR + 1)).map (trF X W)

theorem length_trTab (W : Word) : (trTab X W).length = trCut κR + 1 := by simp [trTab]

theorem trTab_le (W : Word) : ∀ e ∈ trTab X W, e ≤ trCut κR := by
  intro e he
  simp only [trTab, List.mem_map, List.mem_range] at he
  obtain ⟨m, hm, rfl⟩ := he
  exact trF_le X W (by omega)

theorem trTab_getD (W : Word) {M : ℕ} (hM : M ≤ trCut κR) : (trTab X W).getD M 0 = trF X W M := by
  rw [trTab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- **The table of a juxtaposition is the composite of the tables.** -/
theorem trTab_append (U V : Word) : trTab X (U ++ V) = compT (trTab X U) (trTab X V) := by
  unfold compT
  rw [trTab, show trTab X V = (List.range (trCut κR + 1)).map (trF X V) from rfl, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm' : m ≤ trCut κR := by simp at hm; omega
  simp only [Function.comp_apply, tabAt]
  rw [trTab_getD X U (trF_le X V hm')]
  simp only [trF, flatWord_append, trW_append]

/-- The tables of a string and of its dual. -/
def trPair (w : Word) : Pair := (trTab X w, trTab X (WordNode.dualWord w))

/-- **The fixed tables of the letters** of the transport of the datum. -/
def datumTrLetters : Letters where
  letterT := (List.range (routeBlocks X).nb).map fun a => (trTab X [(a, false)], trTab X [(a, true)])
  letterD := (trTab X [], trTab X [])
  idP := (trTab X [], trTab X [])

theorem trTab_single_of_ge (a : Letter) (h : (routeBlocks X).nb ≤ a.1) : trTab X [a] = trTab X [] := by
  rcases a with ⟨c, o⟩
  unfold trTab trF
  have hw := routeWl_eq_nil X h
  cases o <;> simp [flatWord, flatLetter, hw, WordNode.dualWord]

theorem trPair_nil : trPair X [] = (trTab X [], trTab X []) := rfl

theorem getD_map_trPair (l : List Word) (i : ℕ) :
    (l.map (trPair X)).getD i (trTab X [], trTab X []) = trPair X (l.getD i []) := by
  rw [← trPair_nil, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem gNodeStep_tr (acc : List Word) (nd : WordNode ℕ ℕ) :
    gNodeStep (datumTrLetters X) (acc.map (trPair X)) nd = trPair X (nd.read fun i => acc.getD i []) := by
  rcases nd with _ | ⟨a, o⟩ | ⟨l, r⟩ | x
  · rfl
  · have hl : (datumTrLetters X).letterT.getD a (datumTrLetters X).letterD =
        (trTab X [(a, false)], trTab X [(a, true)]) := by
      simp only [datumTrLetters]
      by_cases ha : a < (routeBlocks X).nb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          trTab_single_of_ge X _ (by simp; omega), trTab_single_of_ge X _ (by simp; omega)]
        rfl
    cases o <;> simp only [gNodeStep, hl, WordNode.read, trPair, WordNode.dualWord] <;> rfl
  · simp only [gNodeStep, datumTrLetters, getD_map_trPair, WordNode.read, trPair, trTab_append,
      WordNode.dualWord_append]
  · simp only [gNodeStep, datumTrLetters, getD_map_trPair, WordNode.read, trPair,
      SymPlGH.Record.Direct.dualWord_dualWord]

theorem gTabsFrom_tr : ∀ (ws : WordProgram) (acc : List Word),
    gTabsFrom (datumTrLetters X) (acc.map (trPair X)) ws = (WordProgram.readsFrom acc ws).map (trPair X)
  | [], _ => rfl
  | nd :: ws, acc => by
      rw [gTabsFrom, WordProgram.readsFrom, gNodeStep_tr, ← gTabsFrom_tr ws, List.map_append]
      rfl

/-- **The tables of a node of a program**: of its string and of the dual. -/
theorem gTabsFrom_tr_getD (ws : WordProgram) (p : ℕ) :
    (gTabsFrom (datumTrLetters X) [] ws).getD p (trTab X [], trTab X []) = trPair X (ws.word p) := by
  have := gTabsFrom_tr X ws []
  simp only [List.map_nil] at this
  rw [this, getD_map_trPair]
  rfl

theorem datumTrLetters_small : (datumTrLetters X).Small (trCut κR + 1) (trCut κR) := by
  have hT : ∀ Q : Word, (trTab X Q).length ≤ trCut κR + 1 ∧ ∀ e ∈ trTab X Q, e ≤ trCut κR :=
    fun Q => ⟨(length_trTab X Q).le, trTab_le X Q⟩
  refine ⟨fun pr hpr => ?_, ?_, ?_⟩
  · simp only [datumTrLetters, List.mem_map, List.mem_range] at hpr
    obtain ⟨a, -, rfl⟩ := hpr
    exact ⟨(hT _).1, (hT _).1, (hT _).2, (hT _).2⟩
  · exact ⟨(hT []).1, (hT []).1, (hT []).2, (hT []).2⟩
  · exact ⟨(hT []).1, (hT []).1, (hT []).2, (hT []).2⟩

/-- The cap of the fold of the tables of the transport. -/
def trTabsCap : ℕ := 2 * (6 * ((trCut κR + 1) * (Nat.size (trCut κR) + 1) + 2) + 1) + 2

/-- **The current past a word, read off its table**: at the current up to the cut, else the current itself past the
empty string (whose table fixes the cut) and the table at the first name past a nonempty string. -/
def readTab (Tb : List ℕ) (M : ℕ) : ℕ :=
  if M < trCut κR + 1 then Tb.getD M 0
  else if Tb.getD (trCut κR) 0 = trCut κR then M else Tb.getD ((κR).names.headD 0) 0

/-- **The current past the spelled string of a word is read off its table.** -/
theorem readTab_trTab (W : Word) (M : ℕ) : readTab X (trTab X W) M = trF X W M := by
  unfold readTab
  by_cases hM : M < trCut κR + 1
  · rw [if_pos hM, trTab_getD X W (by omega)]
  · rw [if_neg hM, trTab_getD X W le_rfl]
    by_cases h : flatWord (routeBlocks X).wl W = []
    · simp only [trF, h, trW, ↓reduceIte]
    · have hlt := trW_ne_nil_lt κR _ h (trCut κR)
      rw [if_neg (by simp only [trF]; omega), trTab_getD X W (headD_le_trCut κR).le]
      have hn : M ∉ (κR).names := fun hn => hM (by have := lt_trCut_of_name κR hn; omega)
      simp only [trF]
      rw [trW_canon κR _ h M]
      unfold canonName
      rw [if_neg hn]

/-- The context of the transport past a node: the program, the node, the orientation and the current. -/
abbrev TrNodeIn : Type := WordProgram × (ℕ × (Bool × ℕ))

/-- The encoding of the context of the transport past a node. -/
abbrev trNodeInBits : BitEncoding TrNodeIn := prodBitEncoding programBits (prodBitEncoding NB (prodBitEncoding BB NB))

/-- **The tables of the string of a node of the program and of its dual**, by a machine. -/
def datumTrPairP : Program TrNodeIn Pair trNodeInBits pairBits :=
  getDP ((projectFirst NB _).comp (projectSecond programBits _))
    ((tabsProgram (datumTrLetters X) (trTabsCap X)).comp (projectFirst _ _)) (trTab X [], trTab X [])

theorem datumTrPairP_run (ws : WordProgram) (p : ℕ) (b : Bool) (M : ℕ) :
    (datumTrPairP X).run (ws, (p, (b, M))) = trPair X (ws.word p) := by
  simp only [datumTrPairP, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    tabsProgram_run (datumTrLetters X) (datumTrLetters_small X) (trTabsCap X) le_rfl, gTabsFrom_tr_getD]

/-- **The table of the string of a node of the program, or of its dual**, by a machine. -/
def datumTrTabP : Program TrNodeIn (List ℕ) trNodeInBits LNB :=
  ifProgram ((projectFirst BB NB).comp ((projectSecond NB _).comp (projectSecond programBits _)))
    ((projectSecond LNB LNB).comp (datumTrPairP X)) ((projectFirst LNB LNB).comp (datumTrPairP X))

theorem datumTrTabP_run (ws : WordProgram) (p : ℕ) (b : Bool) (M : ℕ) :
    (datumTrTabP X).run (ws, (p, (b, M))) =
      if b then trTab X (WordNode.dualWord (ws.word p)) else trTab X (ws.word p) := by
  simp only [datumTrTabP, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, datumTrPairP_run, trPair]

/-- **The current past the string of a node of the program, or its dual**, by a machine. -/
def datumTrNodeP : Program TrNodeIn ℕ trNodeInBits NB :=
  let M : Program TrNodeIn ℕ trNodeInBits NB :=
    (projectSecond BB NB).comp ((projectSecond NB _).comp (projectSecond programBits _))
  ifProgram (ltP M (natProgram (trCut κR + 1))) (getDP M (datumTrTabP X) 0)
    (ifProgram (isNatProgram (getDP (natProgram (trCut κR)) (datumTrTabP X) 0) (trCut κR)) M
      (getDP (natProgram ((κR).names.headD 0)) (datumTrTabP X) 0))

theorem datumTrNodeP_run (ws : WordProgram) (p : ℕ) (b : Bool) (M : ℕ) :
    (datumTrNodeP X).run (ws, (p, (b, M))) =
      (plusCatalogue X (routeBlocks X) (routeBanks X)).trW
        (if b then WordNode.dualWord ((ws.word p).flatMap (plusCatalogue X (routeBlocks X) (routeBanks X)).wl)
          else (ws.word p).flatMap (plusCatalogue X (routeBlocks X) (routeBanks X)).wl) M := by
  have key : (datumTrNodeP X).run (ws, (p, (b, M))) =
      readTab X (if b then trTab X (WordNode.dualWord (ws.word p)) else trTab X (ws.word p)) M := by
    simp only [datumTrNodeP, ifProgram_run, ltP_run, natProgram_run, getDP_run, isNatProgram_run, Program.comp_run,
      projectSecond_run, datumTrTabP_run, readTab, decide_eq_true_eq]
  rw [key]
  show _ = trW (routeTr κR) _ M
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, readTab_trTab]
    rfl
  · simp only [↓reduceIte, readTab_trTab, trF]
    rw [flatWord_dualWord]
    rfl

/-! ## The coupons of the maps `β` -/

/-- The key of the transport of a spelled string past a current, in the orientation `inv`. -/
abbrev pastKey (d : Word × (ℕ × Bool)) : PlusKey := transportKey X d.1 d.2.1 d.2.2

/-- **The spelled string, the current and the orientation of a transport key.** -/
def pastDesc : PlusKey → Word × (ℕ × Bool)
  | .mate _ A _ _ _ inv => (A.dropLast, (A.getLastD (0, false)).1, inv)
  | _ => ([], (0, false))

theorem pastDesc_pastKey (d : Word × (ℕ × Bool)) : pastDesc (pastKey X d) = d := by
  obtain ⟨W, M, inv⟩ := d
  simp [pastDesc, pastKey, transportKey]

/-- The context of the map `β`: the string, the wire, the orientation and the two words. -/
abbrev PastIn : Type := Word × (ℕ × (Bool × (Word × Word)))

/-- The encoding of the context of the map `β`. -/
abbrev pastInBits : BitEncoding PastIn :=
  prodBitEncoding WB (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding WB WB)))

/-- **The coupon of the map `β` of a string past a wire**, a table on the keys of the transports. -/
def datumPastP : Program PastIn (Option ℕ) pastInBits (optionBitEncoding NB) :=
  let W : Program PastIn Word pastInBits WB := projectFirst _ _
  let w : Program PastIn ℕ pastInBits NB := (projectFirst NB _).comp (projectSecond WB _)
  let inv : Program PastIn Bool pastInBits BB :=
    (projectFirst BB _).comp ((projectSecond NB _).comp (projectSecond WB _))
  let u : Program PastIn Word pastInBits WB :=
    (projectFirst WB WB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp (projectSecond WB _)))
  let v : Program PastIn Word pastInBits WB :=
    (projectSecond WB WB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp (projectSecond WB _)))
  (keyTabP X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (pastKey X) pastDesc
      (prodBitEncoding WB (prodBitEncoding NB BB))).comp
    (((datumFlatWordP X W).fanout (((datumWireCurrentP X).comp w).fanout inv)).fanout
      ((datumFlatWordP X u).fanout (datumFlatWordP X v)))

theorem datumPastP_run (W : Word) (w : ℕ) (inv : Bool) (u v : Word) :
    (datumPastP X).run (W, (w, (inv, (u, v)))) =
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).past W w inv u v).map Fin.val := by
  simp only [datumPastP, Program.comp_run, Program.fanout_run, datumFlatWordP_run, datumWireCurrentP_run,
    projectFirst_run, projectSecond_run]
  rw [keyAt_table X _ _ (pastKey X) pastDesc (pastDesc_pastKey X)]
  simp only [plusCatalogue]
  rfl

end SymPlGH.Paper.Section14Record
