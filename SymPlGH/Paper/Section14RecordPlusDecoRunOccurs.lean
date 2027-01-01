module

public import SymPlGH.Paper.Section14RecordPlusDecoRunExtras
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# Whether a letter of a node of the program occurs in a compressed expression, as a program (Section 14.10)

A node `Q` of a word program occurs in a port of a leaf of a compressed expression when it is found down the
concatenations and duals of the node of the port (`subOcc`). On a program whose nodes refer to no later node
(no node descends into a later one), this is decided by one pass over the program, which marks the nodes that contain `Q`
(`reachTab`, `reachB_tab`). The letter `p` of `Q` occurs (`∃ x, OccLetter ws c Q p x`) exactly when `p` is a letter of
the word of `Q` and some port of a leaf of `c`, read off the tokens of `c`, contains `Q` (`occurs_iff`), and this is
computed by a program (`occursP`, `occursP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run CodeB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run tokensP tokensP_run notP notP_run)

/-! ## Containment of a node, by fuel and by one pass -/

section Reach

variable (ws : WordProgram) (Q : ℕ)

/-- The children of a node of a word program. -/
def kids : WordNode ℕ ℕ → List ℕ
  | .cat a b => [a, b]
  | .dual a => [a]
  | _ => []

/-- **The node `P` contains the node `Q`**, found down the concatenations and duals (`fuel` steps). -/
def reachB : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, P => decide (P = Q) || (kids (ws.getD P .empty)).any fun c => decide (c < P) && reachB f c

theorem subOcc_ne_nil_iff : ∀ (f P : ℕ), subOcc ws Q f P ≠ [] ↔ reachB ws Q f P = true
  | 0, P => by simp [subOcc, reachB]
  | f + 1, P => by
      rw [subOcc, reachB]
      have ha := subOcc_ne_nil_iff f
      cases h : ws.getD P .empty with
      | cat a b =>
          simp only [kids, List.any_cons, List.any_nil, Bool.or_false]
          by_cases hPQ : P = Q
          · simp [hPQ]
          · simp only [hPQ, if_false, List.nil_append, decide_false, Bool.false_or, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            by_cases hla : a < P <;> by_cases hlb : b < P <;>
              simp only [hla, hlb, if_true, if_false, ↓reduceIte, true_and, false_and, or_false, false_or,
                List.append_nil, List.nil_append, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and_or,
                not_true, not_false_eq_true, ← ha a, ← ha b] <;> simp
      | dual a =>
          simp only [kids, List.any_cons, List.any_nil, Bool.or_false]
          by_cases hPQ : P = Q
          · simp [hPQ]
          · simp only [hPQ, if_false, List.nil_append, decide_false, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq]
            by_cases hla : a < P <;> simp [hla, ← ha a]
      | empty => by_cases hPQ : P = Q <;> simp [hPQ, kids]
      | letter c o => by_cases hPQ : P = Q <;> simp [hPQ, kids]

theorem reachB_mono : ∀ (f P : ℕ), reachB ws Q f P = true → reachB ws Q (f + 1) P = true
  | 0, P, h => by simp [reachB] at h
  | f + 1, P, h => by
      rw [reachB] at h ⊢
      simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with h | ⟨c, hc, hr⟩
      · exact Or.inl h
      · simp only [Bool.and_eq_true] at hr
        exact Or.inr ⟨c, hc, by simp [hr.1, reachB_mono f c hr.2]⟩

theorem reachB_mono_le {f g : ℕ} (hfg : f ≤ g) (P : ℕ) (h : reachB ws Q f P = true) : reachB ws Q g P = true := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact reachB_mono ws Q _ P ih

/-- **One step of the pass**: the node after the marked nodes contains `Q` when it is `Q` or a child contains it. -/
def reachStep (R : List Bool) (n : WordNode ℕ ℕ) : List Bool :=
  R ++ [decide (R.length = Q) || (kids n).any fun c => R.getD c false]

/-- **The marks of the pass over a program**: the nodes that contain `Q`. -/
def reachTab : List Bool := ws.foldl (reachStep Q) []

theorem foldl_reachStep_length : ∀ (l : WordProgram) (R : List Bool),
    (l.foldl (reachStep Q) R).length = R.length + l.length
  | [], R => by simp
  | n :: l, R => by
      rw [List.foldl_cons, foldl_reachStep_length l]
      simp [reachStep]; omega

theorem foldl_reachStep_getD : ∀ (l : WordProgram) (R : List Bool) (j : ℕ), j < R.length →
    (l.foldl (reachStep Q) R).getD j false = R.getD j false
  | [], R, j, _ => rfl
  | n :: l, R, j, hj => by
      rw [List.foldl_cons, foldl_reachStep_getD l _ j (by simp [reachStep]; omega)]
      unfold reachStep
      rw [getD_app_left _ _ _ hj]

theorem length_reachTab : (reachTab ws Q).length = ws.length := by
  simp [reachTab, foldl_reachStep_length]

theorem length_reachStep (R : List Bool) (n : WordNode ℕ ℕ) : (reachStep Q R n).length = R.length + 1 := by
  simp [reachStep]

theorem reachStep_getD_lt (R : List Bool) (n : WordNode ℕ ℕ) {j : ℕ} (hj : j < R.length) :
    (reachStep Q R n).getD j false = R.getD j false := by
  unfold reachStep
  exact getD_app_left _ _ _ hj

theorem reachStep_getD_last (R : List Bool) (n : WordNode ℕ ℕ) :
    (reachStep Q R n).getD R.length false = (decide (R.length = Q) || (kids n).any fun c => R.getD c false) := by
  simp [reachStep]

theorem reachTab_split (P : ℕ) (hP : P < ws.length) :
    reachTab ws Q = (ws.drop (P + 1)).foldl (reachStep Q)
      (reachStep Q ((ws.take P).foldl (reachStep Q) []) (ws.getD P .empty)) := by
  have h : ws = ws.take P ++ (ws.getD P .empty :: ws.drop (P + 1)) := by
    rw [List.getD_eq_getElem _ _ hP]
    simp
  unfold reachTab
  conv_lhs => rw [h]
  rw [List.foldl_append, List.foldl_cons]

/-- **The mark of a node** from the marks before it. -/
theorem reachTab_getD (P : ℕ) (hP : P < ws.length) :
    (reachTab ws Q).getD P false = (decide (P = Q) || (kids (ws.getD P .empty)).any fun c =>
      decide (c < P) && (reachTab ws Q).getD c false) := by
  have hlen : ((ws.take P).foldl (reachStep Q) []).length = P := by
    rw [foldl_reachStep_length, List.length_take]; simp; omega
  have hpre : ∀ c < P, (reachTab ws Q).getD c false = ((ws.take P).foldl (reachStep Q) []).getD c false := by
    intro c hc
    rw [reachTab_split ws Q P hP, foldl_reachStep_getD Q _ _ c (by rw [length_reachStep]; omega),
      reachStep_getD_lt Q _ _ (by omega)]
  have hlast : (reachTab ws Q).getD P false =
      (reachStep Q ((ws.take P).foldl (reachStep Q) []) (ws.getD P .empty)).getD P false := by
    rw [reachTab_split ws Q P hP, foldl_reachStep_getD Q _ _ P (by rw [length_reachStep]; omega)]
  have key := reachStep_getD_last Q ((ws.take P).foldl (reachStep Q) []) (ws.getD P .empty)
  rw [hlen] at key
  rw [hlast, key]
  congr 1
  congr 1
  funext c
  by_cases hc : c < P
  · simp only [hc, decide_true, Bool.true_and]
    rw [hpre c hc]
  · simp only [hc, decide_false, Bool.false_and]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- **The pass decides the containment.** -/
theorem reachB_tab : ∀ P < ws.length, ∀ f, P + 1 ≤ f → reachB ws Q f P = (reachTab ws Q).getD P false := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    intro hP f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [reachB, reachTab_getD ws Q P hP]
    congr 1
    congr 1
    funext c
    by_cases hc : c < P
    · simp only [hc, decide_true, Bool.true_and]
      exact ih c hc (by omega) g (by omega)
    · simp [hc]

end Reach

/-! ## The ports of the leaves from the tokens -/

section Ports

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The ports of the leaf of a token**: the port of an identity, a cup or a cap, the two sides of a table entry. -/
def portsT (t : CToken) : List (ℕ × Bool) :=
  if t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then [t.2.2.1] else if t.1 = 2 then [t.2.2.1, t.2.2.2] else []

theorem portsT_letterToks (ls : List (Fin n)) : (ls.map CExpr.letterTok).flatMap portsT = [] := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [portsT, ih]

/-- **The ports of the leaves are read off the tokens.** -/
theorem ports_tokens : ∀ (c : CExpr S) (o : ℕ),
    (leavesFrom c o).flatMap (fun e => (leafPorts ws e.2).map Prod.snd) = c.tokens.flatMap portsT
  | .comp f g, o => by
      simp only [leavesFrom, CExpr.tokens, List.flatMap_append, ports_tokens f, ports_tokens g]
      simp [portsT]
  | .tensor f g, o => by
      simp only [leavesFrom, CExpr.tokens, List.flatMap_append, ports_tokens f, ports_tokens g]
      simp [portsT]
  | .select ls, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT, portsT_letterToks]
  | .occ _, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT]
  | .read _, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT]
  | .table _ _ _, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT]
  | .identity _, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT]
  | .cup _, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT]
  | .cap _, o => by simp [leavesFrom, leafPorts, CExpr.tokens, portsT]

/-- **A letter of a node occurs** exactly when it is a letter of the word of the node and some port of a leaf,
read off the tokens, contains the node. -/
theorem occurs_iff (c : CExpr S) (Q p : ℕ) :
    (∃ x, OccLetter ws c Q p x) ↔
      p < (ws.word Q).length ∧ ∃ w ∈ c.tokens.flatMap portsT, reachB ws Q (w.1 + 1) w.1 = true := by
  rw [← ports_tokens ws c 0]
  unfold OccLetter
  constructor
  · rintro ⟨x, hp, e, he, bp, hbp, kd, hkd, -⟩
    refine ⟨hp, bp.2, List.mem_flatMap.mpr ⟨e, he, List.mem_map_of_mem hbp⟩, ?_⟩
    rw [← subOcc_ne_nil_iff]
    intro hnil
    unfold portOccs at hkd
    rw [hnil] at hkd
    simp at hkd
  · rintro ⟨hp, w, hw, hr⟩
    obtain ⟨e, he, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hw'
    rw [← subOcc_ne_nil_iff] at hr
    obtain ⟨kd₀, hkd₀⟩ := List.exists_mem_of_ne_nil _ hr
    have hkd : (if bp.2.2 then ((ws.word bp.2.1).length - kd₀.1 - (ws.word Q).length, !kd₀.2) else kd₀) ∈
        portOccs ws Q bp.2 := by
      unfold portOccs
      exact List.mem_map_of_mem hkd₀
    exact ⟨_, hp, e, he, bp, hbp, _, hkd, rfl⟩

end Ports

/-! ## Occurrence letters are letters of the expression -/

section RunL

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (Q : ℕ)

theorem getD_ne_empty_lt {P : ℕ} {nd : WordNode ℕ ℕ} (h : ws.getD P .empty = nd) (hn : nd ≠ .empty) :
    P < ws.length := by
  by_contra hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  exact hn h.symm

/-- **An occurrence of `Q` in the word of `P` ends inside that word.** -/
theorem subOcc_bound : ∀ (f P : ℕ), ∀ kd ∈ subOcc ws Q f P, kd.1 + (ws.word Q).length ≤ (ws.word P).length
  | 0, P, kd, h => by simp [subOcc] at h
  | f + 1, P, kd, h => by
      rw [subOcc] at h
      rcases List.mem_append.mp h with h | h
      · by_cases hPQ : P = Q
        · simp [hPQ] at h; subst h; subst hPQ; simp
        · simp [hPQ] at h
      · cases hn : ws.getD P .empty with
        | cat a b =>
            rw [hn] at h
            have hP := getD_ne_empty_lt ws hn (by simp)
            have hw := WordProgram.word_node ws hP
            rw [hn] at hw
            simp only [SymPlGH.NativeOwner.WordNode.read] at hw
            rcases List.mem_append.mp h with h | h
            · by_cases ha : a < P
              · rw [if_pos ha] at h
                have := subOcc_bound f a kd h
                rw [hw, if_pos ha, List.length_append]; omega
              · rw [if_neg ha] at h; simp at h
            · by_cases hb : b < P
              · rw [if_pos hb] at h
                obtain ⟨kd', hk', rfl⟩ := List.mem_map.mp h
                have := subOcc_bound f b kd' hk'
                rw [hw, if_pos hb, List.length_append]
                by_cases ha : a < P <;> simp [ha] <;> omega
              · rw [if_neg hb] at h; simp at h
        | dual a =>
            rw [hn] at h
            dsimp only at h
            have hP := getD_ne_empty_lt ws hn (by simp)
            have hw := WordProgram.word_node ws hP
            rw [hn] at hw
            simp only [SymPlGH.NativeOwner.WordNode.read] at hw
            by_cases ha : a < P
            · rw [if_pos ha] at h
              obtain ⟨kd', hk', rfl⟩ := List.mem_map.mp h
              have := subOcc_bound f a kd' hk'
              rw [hw, if_pos ha]
              simp only [SymPlGH.NativeOwner.WordNode.dualWord, List.length_map, List.length_reverse]
              omega
            · rw [if_neg ha] at h; simp at h
        | empty => rw [hn] at h; simp at h
        | letter c o => rw [hn] at h; simp at h

theorem portOccs_bound (p : ℕ × Bool) : ∀ kd ∈ portOccs ws Q p,
    kd.1 + (ws.word Q).length ≤ (portWordAt ws p).length := by
  intro kd hkd
  unfold portOccs at hkd
  obtain ⟨kd', hk', rfl⟩ := List.mem_map.mp hkd
  have := subOcc_bound ws Q _ _ kd' hk'
  unfold portWordAt
  cases hb : p.2 <;>
    simp [hb, SymPlGH.NativeOwner.WordNode.dualWord] <;> omega

theorem mem_lettersAt (o m : ℕ) (b : Bool) (i : ℕ) (h : i < m) : (o, i) ∈ (lettersAt o m b).map Prod.fst := by
  simpa [lettersAt] using h

/-- **An occurrence letter is a letter of the expression.** -/
theorem runLetter_of_occ (c : CExpr S) (p : ℕ) (x : ℕ × ℕ) (h : OccLetter ws c Q p x) : RunLetter ws c x := by
  obtain ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩ := h
  have hb := portOccs_bound ws Q bp.2 kd hkd
  have hi : (if kd.2 then kd.1 + (ws.word Q).length - 1 - p else kd.1 + p) < (portWordAt ws bp.2).length := by
    split <;> omega
  refine ⟨e, he, rfl, ?_⟩
  obtain ⟨o, c'⟩ := e
  cases c' with
  | identity w =>
      simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
      left; simp only [runSrc]; exact mem_lettersAt o _ false _ (by simpa using hi)
  | cup w =>
      simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
      right; simp only [runTgt, List.map_append, List.mem_append]
      left; exact mem_lettersAt o _ false _ (by simpa using hi)
  | cap w =>
      simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
      left; simp only [runSrc, List.map_append, List.mem_append]
      right; exact mem_lettersAt o _ false _ (by simpa using hi)
  | table l s t =>
      simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl
      · left; simp only [runSrc]; exact mem_lettersAt o _ false _ (by simpa using hi)
      · right
        simp only [runTgt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
        exact ⟨_, hi, rfl⟩
  | _ => simp [leafPorts] at hbp

end RunL

/-! ## The program -/

section Prog

variable {I : Type} {eI : BitEncoding I}

/-- The disjunction of two tests. -/
abbrev orB {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) : Program J Bool eJ BB :=
  ifProgram x (constant eJ BB true) y

/-- The state of the pass: the node `Q` and the marks so far. -/
abbrev RSB : BitEncoding (ℕ × List Bool) := prodBitEncoding NB (listBitEncoding BB)

/-- **One step of the pass as a program.** -/
def reachStepP : Program ((ℕ × List Bool) × WordNode ℕ ℕ) (ℕ × List Bool) (prodBitEncoding RSB wordNodeBits) RSB :=
  let q : Program _ ℕ (prodBitEncoding RSB wordNodeBits) NB := (projectFirst NB _).comp (projectFirst RSB wordNodeBits)
  let R : Program _ (List Bool) (prodBitEncoding RSB wordNodeBits) (listBitEncoding BB) :=
    (projectSecond NB _).comp (projectFirst RSB wordNodeBits)
  let c := wordNodeCodeProgram.comp (projectSecond RSB wordNodeBits)
  let t := (projectFirst NB _).comp c
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp c)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp c)
  let eqq := andP (notP (ltP (lengthProgram R) q)) (notP (ltP q (lengthProgram R)))
  q.fanout (appP R (singleProgram (orB eqq (ifProgram (isNatProgram t 3) (orB (getDP x R false) (getDP y R false))
    (ifProgram (isNatProgram t 4) (getDP x R false) (constant _ BB false))))))


theorem reachStepP_run (q : ℕ) (R : List Bool) (n : WordNode ℕ ℕ) :
    reachStepP.run ((q, R), n) = (q, reachStep q R n) := by
  unfold reachStepP reachStep
  rcases n with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [kids, Direct.wordNodeCode, constant_run, Nat.le_antisymm_iff, Nat.not_lt] <;>
    (by_cases h : R.length = q) <;> (try simp [h, Bool.and_comm]) <;> (try omega)

theorem reachStepP_size (s : ℕ × List Bool) (n : WordNode ℕ ℕ) :
    RSB.size (reachStepP.run (s, n)) ≤ RSB.size s + 0 * wordNodeBits.size n + 6 := by
  obtain ⟨q, R⟩ := s
  rw [reachStepP_run]
  unfold reachStep
  simp only [RSB, prodBitEncoding_size, lsize_snoc]
  cases (decide (R.length = q) || (kids n).any fun c => R.getD c false) <;> simp [boolBitEncoding_size] <;> omega

variable (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
  (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (qP pP : Program I ℕ eI NB)

/-- **The marks of the pass as a program.** -/
def reachTabP : Program I (List Bool) eI (listBitEncoding BB) :=
  (projectSecond NB _).comp ((linFold RSB wordNodeBits reachStepP 0 6 reachStepP_size).comp
    ((qP.fanout (constant eI (listBitEncoding BB) [])).fanout wsP))

theorem foldl_reachStepP (q : ℕ) : ∀ (l : WordProgram) (R : List Bool),
    l.foldl (fun s x => reachStepP.run (s, x)) (q, R) = (q, l.foldl (reachStep q) R)
  | [], R => rfl
  | n :: l, R => by
      rw [List.foldl_cons, reachStepP_run, foldl_reachStepP q l]
      rfl

theorem reachTabP_run (i : I) : (reachTabP wsP qP).run i = reachTab (wsP.run i) (qP.run i) := by
  simp only [reachTabP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, projectSecond_run,
    foldl_reachStepP, reachTab]

/-- The ports of the leaves as a program. -/
def portsTP : Program (CToken × I) (List (ℕ × Bool)) (prodBitEncoding ctokenBits eI) RB :=
  let t := tagP (entProgram (eI := eI) ctokenBits)
  let s := (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (entProgram ctokenBits)))
  let u := (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (entProgram ctokenBits)))
  ifProgram (orB (isNatProgram t 3) (orB (isNatProgram t 4) (isNatProgram t 5))) (singleProgram s)
    (ifProgram (isNatProgram t 2) (EvenProg.consP s (singleProgram u)) (constant _ RB []))

theorem portsTP_run (t : CToken) (i : I) : (portsTP (eI := eI)).run (t, i) = portsT t := by
  unfold portsTP portsT
  by_cases h3 : t.1 = 3 <;> by_cases h4 : t.1 = 4 <;> by_cases h5 : t.1 = 5 <;> by_cases h2 : t.1 = 2 <;>
    simp [h3, h4, h5, h2, constant_run, tagP] <;> omega

/-- The containment at a port: by the marks inside the program, by equality outside. -/
def reachAt (ws : WordProgram) (Q : ℕ) (w : ℕ) : Bool :=
  if w < ws.length then (reachTab ws Q).getD w false else decide (w = Q)

theorem reachAt_eq (ws : WordProgram) (Q : ℕ) (w : ℕ) :
    reachAt ws Q w = reachB ws Q (w + 1) w := by
  unfold reachAt
  split
  · rw [reachB_tab ws Q w ‹_› (w + 1) le_rfl]
  · rw [reachB, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp [kids]

theorem foldl_or_eq_any (l : List Bool) : l.foldl (fun a v => a || v) false = l.any id := by
  suffices h : ∀ b, l.foldl (fun a v => a || v) b = (b || l.any id) by simpa using h false
  induction l with
  | nil => intro b; simp
  | cons x l ih => intro b; rw [List.foldl_cons, ih]; simp [Bool.or_assoc]

/-- **The test of an occurrence as a program**: the letter `p` is a letter of the word of `Q`, and some port of a
leaf contains `Q`. -/
def occursP : Program I Bool eI BB :=
  andP (ltP pP (getDP qP (wordLensProgram.comp wsP) 0))
    (anyBoolFramedListProgram.comp (mapWithProgram (flatMapWithProgram tokP portsTP)
      (let w : Program ((ℕ × Bool) × I) ℕ (prodBitEncoding PB eI) NB := (projectFirst NB BB).comp (entProgram PB)
       ifProgram (ltP w (lengthProgram (inProgram wsP))) (getDP w (inProgram (reachTabP wsP qP)) false)
         (andP (notP (ltP w (inProgram qP))) (notP (ltP (inProgram qP) w))))))

open Classical in
/-- **The program decides whether the letter `p` of the node `Q` occurs in the expression**, on a program whose
nodes refer to no later node. -/
theorem occursP_run {n : ℕ} {S : CouponSignature n} (c : CExpr S) (i : I) (hc : tokP.run i = c.tokens)
 :
    (occursP tokP wsP qP pP).run i = decide (∃ x, OccLetter (wsP.run i) c (qP.run i) (pP.run i) x) := by
  rw [occurs_iff]
  unfold occursP
  simp only [andP_run, ltP_run, getDP_run, Program.comp_run, wordLensProgram_run, anyBoolFramedListProgram_run,
    foldl_or_eq_any, mapWithProgram_run, flatMapWithProgram_run, hc, portsTP_run, ← word_length]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_map, List.any_eq_true, Function.comp_apply, id]
  apply and_congr_right
  intro _
  have key : ∀ w : ℕ × Bool,
      ((ifProgram (ltP ((projectFirst NB BB).comp (entProgram PB)) (lengthProgram (inProgram wsP)))
          (getDP ((projectFirst NB BB).comp (entProgram PB)) (inProgram (reachTabP wsP qP)) false)
          (andP (notP (ltP ((projectFirst NB BB).comp (entProgram PB)) (inProgram qP)))
            (notP (ltP (inProgram qP) ((projectFirst NB BB).comp (entProgram PB)))))).run (w, i) = true) ↔
        reachB (wsP.run i) (qP.run i) (w.1 + 1) w.1 = true := by
    intro w
    rw [← reachAt_eq _ _]
    unfold reachAt
    simp only [ifProgram_run, ltP_run, Program.comp_run, projectFirst_run, entProgram_run, lengthProgram_run, inProgram_run, getDP_run,
      reachTabP_run, andP_run, notP_run]
    by_cases hlt : w.1 < (wsP.run i).length
    · simp [hlt]
    · simp only [hlt, decide_false, if_false, Bool.false_eq_true, ite_false]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases h1 : w.1 < qP.run i <;> by_cases h2 : qP.run i < w.1 <;> simp [h1, h2] <;> omega
  constructor
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, hw, (key w).mp hr⟩
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, hw, (key w).mpr hr⟩

end Prog

end SymPlGH.Paper.Section14Record
