module

public import SymPlGH.Paper.Section14RecordProgramTreeEvalLoop

/-!
# The tables of the nodes of the program by a fold (proof of Lemma 14.22)

The tables of the nodes of the program (`gTabsFrom`) are computed one node at a time: a letter is a fixed pair of
tables, a concatenation the composition of the tables of its parts, a dual exchanges the two tables
(`gNodeStep`, `nodeStepProgram`). Every table has a bounded length and bounded entries (`TabsSmall`), so the fold
has polynomially many bits (`tabsProgram`, `tabsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run)

namespace TreeEval

/-- **The fixed tables of the letters**: the pair of tables of the letter `a` (of its string and of its dual), a pair
for the letters off the list, and the pair of a node off the program. -/
structure Letters where
  letterT : List Pair
  letterD : Pair
  idP : Pair

variable (Lt : Letters)

/-- The composition of two tables: first `B`, then `A`. -/
def compT (A B : List ℕ) : List ℕ := B.map (tabAt A)

/-- **One node of the program**: from the tables of the earlier nodes, the tables of the new node. -/
def gNodeStep (acc : List Pair) : WordNode ℕ ℕ → Pair
  | .empty => Lt.idP
  | .letter a o => if o then ((Lt.letterT.getD a Lt.letterD).2, (Lt.letterT.getD a Lt.letterD).1)
      else Lt.letterT.getD a Lt.letterD
  | .cat l r => (compT (acc.getD l Lt.idP).1 (acc.getD r Lt.idP).1, compT (acc.getD r Lt.idP).2 (acc.getD l Lt.idP).2)
  | .dual x => ((acc.getD x Lt.idP).2, (acc.getD x Lt.idP).1)

/-- The tables of all nodes, written after the tables of an earlier prefix. -/
def gTabsFrom : List Pair → WordProgram → List Pair
  | acc, [] => acc
  | acc, nd :: rest => gTabsFrom (acc ++ [gNodeStep Lt acc nd]) rest

/-- The input of one node: the tables so far and the node. -/
abbrev nodeInBits : BitEncoding (List Pair × WordNode ℕ ℕ) := prodBitEncoding (listBitEncoding pairBits) wordNodeBits

/-- The tables so far. -/
abbrev accN : Program (List Pair × WordNode ℕ ℕ) (List Pair) nodeInBits (listBitEncoding pairBits) :=
  projectFirst _ wordNodeBits

/-- The fields of the node. -/
def nodeF : Program (List Pair × WordNode ℕ ℕ) (ℕ × ℕ × ℕ) nodeInBits (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  castP (prodBitEncoding NB (prodBitEncoding NB NB)) (projectSecond (listBitEncoding pairBits) wordNodeBits)
    (fun j => SymPlGH.Record.Direct.wordNodeCode j.2) fun _ => rfl

/-- The tag of the node. -/
def tagN : Program (List Pair × WordNode ℕ ℕ) ℕ nodeInBits NB := (projectFirst NB _).comp nodeF
/-- The first number of the node. -/
def aN : Program (List Pair × WordNode ℕ ℕ) ℕ nodeInBits NB := (projectFirst NB NB).comp ((projectSecond NB _).comp nodeF)
/-- The second number of the node. -/
def bN : Program (List Pair × WordNode ℕ ℕ) ℕ nodeInBits NB := (projectSecond NB NB).comp ((projectSecond NB _).comp nodeF)

/-- The composition of two tables, by a machine. -/
def compP {J : Type} {eJ : BitEncoding J} (A B : Program J (List ℕ) eJ LNB) : Program J (List ℕ) eJ LNB :=
  mapWithProgram B (getDP (projectFirst NB eJ) (inProgram A) 0)

@[simp] theorem compProgram_run {J : Type} {eJ : BitEncoding J} (A B : Program J (List ℕ) eJ LNB) (j : J) :
    (compP A B).run j = compT (A.run j) (B.run j) := by
  simp [compP, compT, tabAt]

/-- The swap of a pair. -/
def swapProgram {J : Type} {eJ : BitEncoding J} (pr : Program J Pair eJ pairBits) : Program J Pair eJ pairBits :=
  ((projectSecond LNB LNB).comp pr).fanout ((projectFirst LNB LNB).comp pr)

/-- **The machine of one node of the program.** -/
def nodeStepProgram : Program (List Pair × WordNode ℕ ℕ) Pair nodeInBits pairBits :=
  let lt := getDP aN (constant nodeInBits (listBitEncoding pairBits) Lt.letterT) Lt.letterD
  let pa := getDP aN accN Lt.idP
  let pb := getDP bN accN Lt.idP
  let fst_ (q : Program _ Pair nodeInBits pairBits) := (projectFirst LNB LNB).comp q
  let snd_ (q : Program _ Pair nodeInBits pairBits) := (projectSecond LNB LNB).comp q
  ifProgram (isNatProgram tagN 1) lt (ifProgram (isNatProgram tagN 2) (swapProgram lt)
    (ifProgram (isNatProgram tagN 3) ((compP (fst_ pa) (fst_ pb)).fanout (compP (snd_ pb) (snd_ pa)))
      (ifProgram (isNatProgram tagN 4) (swapProgram pa) (constant _ pairBits Lt.idP))))

theorem nodeStepProgram_run (acc : List Pair) (nd : WordNode ℕ ℕ) :
    (nodeStepProgram Lt).run (acc, nd) = gNodeStep Lt acc nd := by
  rcases nd with _ | ⟨a, _ | _⟩ | ⟨l, r⟩ | x <;>
    simp [nodeStepProgram, gNodeStep, nodeF, tagN, aN, bN, swapProgram, SymPlGH.Record.Direct.wordNodeCode]

/-- The client of the fold: the tables with the tables of one more node. -/
def tabsClient : Program (List Pair × WordNode ℕ ℕ) (List Pair) nodeInBits (listBitEncoding pairBits) :=
  appP accN (singleProgram (nodeStepProgram Lt))

theorem stateAfter_tabs : ∀ (ws : WordProgram) (acc : List Pair),
    stateAfter (tabsClient Lt).run acc ws = gTabsFrom Lt acc ws
  | [], _ => rfl
  | nd :: ws, acc => by
      rw [stateAfter, List.foldl_cons]
      have := stateAfter_tabs ws (acc ++ [gNodeStep Lt acc nd])
      rw [stateAfter] at this
      simp only [tabsClient, appP_run, singleProgram_run, nodeStepProgram_run] at this ⊢
      exact this

/-! ## The tables stay small -/

/-- **A pair of tables of length at most `l` and entries at most `K`.** -/
def PairSmall (l K : ℕ) (pr : Pair) : Prop :=
  pr.1.length ≤ l ∧ pr.2.length ≤ l ∧ (∀ e ∈ pr.1, e ≤ K) ∧ ∀ e ∈ pr.2, e ≤ K

/-- The fixed tables are small. -/
def Letters.Small (l K : ℕ) : Prop :=
  (∀ pr ∈ Lt.letterT, PairSmall l K pr) ∧ PairSmall l K Lt.letterD ∧ PairSmall l K Lt.idP

theorem getD_small {l K : ℕ} {acc : List Pair} {d : Pair} (h : ∀ pr ∈ acc, PairSmall l K pr) (hd : PairSmall l K d)
    (i : ℕ) : PairSmall l K (acc.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : acc[i]? with _ | pr
  · exact hd
  · exact h pr (List.mem_of_getElem? e)

theorem compT_small {l K : ℕ} {A B : List ℕ} (hA : ∀ e ∈ A, e ≤ K) (hB : B.length ≤ l) :
    (compT A B).length ≤ l ∧ ∀ e ∈ compT A B, e ≤ K := by
  refine ⟨by simpa [compT] using hB, fun e he => ?_⟩
  simp only [compT, List.mem_map] at he
  obtain ⟨i, -, rfl⟩ := he
  exact getD_le hA i

theorem gNodeStep_small {l K : ℕ} (hL : Lt.Small l K) {acc : List Pair} (h : ∀ pr ∈ acc, PairSmall l K pr)
    (nd : WordNode ℕ ℕ) : PairSmall l K (gNodeStep Lt acc nd) := by
  obtain ⟨hT, hD, hI⟩ := hL
  have hlt : ∀ a, PairSmall l K (Lt.letterT.getD a Lt.letterD) := getD_small hT hD
  rcases nd with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x
  · exact hI
  · exact hlt a
  · obtain ⟨h1, h2, h3, h4⟩ := hlt a; exact ⟨h2, h1, h4, h3⟩
  · obtain ⟨a1, a2, a3, a4⟩ := getD_small h hI x
    obtain ⟨b1, b2, b3, b4⟩ := getD_small h hI y
    obtain ⟨c1, c2⟩ := compT_small a3 b1
    obtain ⟨d1, d2⟩ := compT_small b4 a2
    exact ⟨c1, d1, c2, d2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := getD_small h hI x; exact ⟨h2, h1, h4, h3⟩

theorem gTabsFrom_small {l K : ℕ} (hL : Lt.Small l K) : ∀ (ws : WordProgram) (acc : List Pair),
    (∀ pr ∈ acc, PairSmall l K pr) → ∀ pr ∈ gTabsFrom Lt acc ws, PairSmall l K pr
  | [], _, h => h
  | nd :: ws, acc, h => gTabsFrom_small hL ws _ fun pr hpr => by
      rcases List.mem_append.1 hpr with hpr | hpr
      · exact h pr hpr
      · rw [List.mem_singleton.1 hpr]; exact gNodeStep_small Lt hL h nd

theorem length_gTabsFrom : ∀ (ws : WordProgram) (acc : List Pair), (gTabsFrom Lt acc ws).length = acc.length + ws.length
  | [], _ => by simp [gTabsFrom]
  | nd :: ws, acc => by rw [gTabsFrom, length_gTabsFrom ws]; simp; omega

theorem pair_size_le {l K : ℕ} {pr : Pair} (h : PairSmall l K pr) :
    pairBits.size pr ≤ 6 * (l * (Nat.size K + 1) + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := lnb_le pr.1 h3
  have e2 := lnb_le pr.2 h4
  rw [show pairBits.size pr = 2 * LNB.size pr.1 + 1 + LNB.size pr.2 from prodBitEncoding_size LNB LNB pr]
  have := Nat.mul_le_mul_right (Nat.size K + 1) h1
  have := Nat.mul_le_mul_right (Nat.size K + 1) h2
  omega

/-! ## The fold -/

/-- **The tables of the nodes of a program**, with the cap `cst (|ws| + 1)`. -/
def tabsProgram (cst : ℕ) : Program WordProgram (List Pair) programBits (listBitEncoding pairBits) :=
  (projectSecond unaryNatBitEncoding (listBitEncoding pairBits)).comp
    ((cappedThreadFold (listBitEncoding pairBits) wordNodeBits (tabsClient Lt) []).comp
      (((physicalMonomialBudget programBits cst 1).fanout (constant _ (listBitEncoding pairBits) [])).fanout
        (Program.identity programBits)))

/-- **The fold computes the tables**, for a cap that pays for the small tables. -/
theorem tabsProgram_run {l K : ℕ} (hL : Lt.Small l K) (cst : ℕ) (hcst : 2 * (6 * (l * (Nat.size K + 1) + 2) + 1) + 2 ≤ cst)
    (ws : WordProgram) : (tabsProgram Lt cst).run ws = gTabsFrom Lt [] ws := by
  have hprefix : ∀ consumed remaining, ws = consumed ++ remaining →
      (listBitEncoding pairBits).size (stateAfter (tabsClient Lt).run [] consumed) ≤
        cst * (programBits.size ws + 1) ^ 1 := by
    intro consumed remaining h
    rw [stateAfter_tabs]
    have hs := gTabsFrom_small Lt hL consumed [] (by simp)
    have hb := listBitEncoding_size_le pairBits (gTabsFrom Lt [] consumed) _ fun pr hpr => pair_size_le (hs pr hpr)
    rw [length_gTabsFrom] at hb
    have hc : consumed.length ≤ programBits.size ws := by
      have : ws.length ≤ programBits.size ws := length_le_listBitEncodingSize wordNodeBits ws
      have h2 : consumed.length ≤ ws.length := by rw [h]; simp
      omega
    simp only [List.length_nil, Nat.zero_add, pow_one] at hb ⊢
    have := Nat.mul_le_mul_right (6 * (l * (Nat.size K + 1) + 2) + 1) hc
    nlinarith
  have e : (tabsProgram Lt cst).run ws = ((cappedThreadFold (listBitEncoding pairBits) wordNodeBits (tabsClient Lt)
      []).run (((physicalMonomialBudget programBits cst 1).run ws, []), ws)).2 := rfl
  rw [e, physicalMonomialBudget_run, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hprefix]
  simp only [foldWords_eq_stateAfter]
  exact stateAfter_tabs Lt ws []

end TreeEval

end SymPlGH.Paper.Section14Record
