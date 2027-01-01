module

public import SymPlGH.Paper.Section14PlusExpCoords
public import SymPlGH.Paper.Section14PlusDiscFamilyExtractProgram

/-!
# The coordinates of an expansion as programs (proof of Lemma 14.36)

From a program of the postfix tokens of a compressed expression and a program of the weights of its tables, cups and
caps, the tokens with the coordinates of their labels are one pass with a stack (`ecPassP`, `ecPassP_run`): every
state of the pass has at most as many frames and annotated tokens as tokens read, and every coordinate in it is at most
the sum of the weights read (`EcInv`, `ecInv_foldl`), so the pass stays within a polynomial of its input
(`ecState_size_le`). The coordinates of the variables are read off the annotated tokens (`ecVarsP`, `ecVarsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run natProgram natProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run orBP orBP_run isNatProgram
  isNatProgram_run consP consP_run appP appP_run singleProgram singleProgram_run boundedFold boundedFold_run)

/-! ## Encodings -/

/-- An annotated token. -/
abbrev ecEntB : BitEncoding (CToken × ℕ) := prodBitEncoding ctokenBits NB

/-- A frame of the pass. -/
abbrev ecFrameB : BitEncoding EcFrame := prodBitEncoding NB (listBitEncoding ecEntB)

/-- A state of the pass. -/
abbrev ecStateB : BitEncoding (List EcFrame) := listBitEncoding ecFrameB

/-! ## The weights -/

theorem ecTag_true {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB) (m : ℕ) (x : I) :
    (isNatProgram k m).run x = true ↔ k.run x = m := by
  rw [isNatProgram_run, decide_eq_true_iff]

section Weights

variable {I : Type} {eI : BitEncoding I} (lwP : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB)

/-- **The weight of a token**, as a program, from a program of the weights of the tables, the cups and the caps. -/
def ecWP : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB :=
  let tag : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB :=
    (projectFirst NB _).comp (projectFirst ctokenBits eI)
  ifProgram (isNatProgram tag 1) (natProgram 2)
    (ifProgram (orBP (isNatProgram tag 2) (orBP (isNatProgram tag 4) (isNatProgram tag 5))) lwP
      (ifProgram (isNatProgram tag 7) (natProgram 3) (natProgram 1)))

theorem ecWP_run (t : CToken) (x : I) : (ecWP lwP).run (t, x) = ecW (fun t => lwP.run (t, x)) t := by
  simp only [ecWP, ecW, ifProgram_run, ecTag_true, orBP_run, Program.comp_run, projectFirst_run,
    natProgram_run, Bool.or_eq_true]

variable (toksP : Program I (List CToken) eI TB)

/-- **The tokens with their weights**, as a program. -/
def ecWtsP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB) :=
  mapWithProgram toksP ((entProgram ctokenBits).fanout (ecWP lwP))

theorem ecWtsP_run (x : I) :
    (ecWtsP lwP toksP).run x = (toksP.run x).map (ecWt fun t => lwP.run (t, x)) := by
  simp only [ecWtsP, mapWithProgram_run, Program.fanout_run, entProgram_run, ecWP_run]
  rfl

end Weights

/-! ## The step -/

section Step

variable {I : Type} {eI : BitEncoding I} (ks : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB))
  (k : Program I ℕ eI NB)

/-- Shift the coordinates of a list of annotated tokens, as a program. -/
def ecShP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB) :=
  mapWithProgram ks (((projectFirst ctokenBits NB).comp (entProgram ecEntB)).fanout
    (addP ((projectSecond ctokenBits NB).comp (entProgram ecEntB)) (inProgram k)))

theorem ecShP_run (x : I) : (ecShP ks k).run x = (ks.run x).map (ecSh (k.run x)) := by
  simp only [ecShP, mapWithProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, addP_run, inProgram_run]
  rfl

/-- **One step of the pass**, as a program. -/
def ecStepP : Program (List EcFrame × (CToken × ℕ)) (List EcFrame) (prodBitEncoding ecStateB ecEntB) ecStateB :=
  let st := projectFirst ecStateB ecEntB
  let e := projectSecond ecStateB ecEntB
  let tok := (projectFirst ctokenBits NB).comp e
  let w := (projectSecond ctokenBits NB).comp e
  let tag := (projectFirst NB _).comp tok
  let top := getDP (natProgram 0) st (0, [])
  let sec := getDP (natProgram 1) st (0, [])
  let topA := (projectFirst NB (listBitEncoding ecEntB)).comp top
  let topL := (projectSecond NB (listBitEncoding ecEntB)).comp top
  let secA := (projectFirst NB (listBitEncoding ecEntB)).comp sec
  let secL := (projectSecond NB (listBitEncoding ecEntB)).comp sec
  let one : Program _ ℕ _ NB := natProgram 1
  ifProgram (orBP (isNatProgram tag 8) (isNatProgram tag 9))
    (EvenProg.consP ((addP (addP one secA) topA).fanout
      (appP (appP (ecShP secL one) (ecShP topL (addP one secA))) (singleProgram (tok.fanout (natProgram 0)))))
      (dropP (natProgram 2) st))
    (ifProgram (isNatProgram tag 7)
      (EvenProg.consP ((addP topA (natProgram 3)).fanout (appP topL (singleProgram (tok.fanout (addP topA one)))))
        (dropP one st))
      (EvenProg.consP (w.fanout (singleProgram (tok.fanout (natProgram 0)))) st))

theorem ecStepP_run (st : List EcFrame) (e : CToken × ℕ) : ecStepP.run (st, e) = ecStep st e := by
  simp only [ecStepP, ecStep, ifProgram_run, orBP_run, ecTag_true, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, getDP_run, natProgram_run, EvenProg.consP_run, appP_run, ecShP_run, addP_run,
    singleProgram_run, dropP_run, Bool.or_eq_true]

end Step

/-! ## The size of the states -/

theorem ec_nbs (m : ℕ) : NB.size m = natBitEncoding.size m := rfl

section Size

/-- The sum of the numbers of labels of the frames. -/
def ecArS (st : List EcFrame) : ℕ := (st.map Prod.fst).sum

/-- The number of annotated tokens of the frames. -/
def ecEntN (st : List EcFrame) : ℕ := (st.map fun f => f.2.length).sum

theorem ecArS_cons (f : EcFrame) (st : List EcFrame) : ecArS (f :: st) = f.1 + ecArS st := by
  simp [ecArS]

theorem ecEntN_cons (f : EcFrame) (st : List EcFrame) : ecEntN (f :: st) = f.2.length + ecEntN st := by
  simp [ecEntN]

/-- **The invariant of the pass**: the frames have at most `W` labels together, every coordinate is at most the number
of labels of its frame, every token has size at most `T`, and there are at most `N` frames and `N` annotated tokens. -/
def EcInv (W N T : ℕ) (st : List EcFrame) : Prop :=
  ecArS st ≤ W ∧ (∀ f ∈ st, ∀ e ∈ f.2, e.2 ≤ f.1 ∧ ctokenBits.size e.1 ≤ T) ∧ ecEntN st ≤ N ∧ st.length ≤ N

theorem ecArS_two (st : List EcFrame) :
    (st.getD 0 (0, [])).1 + (st.getD 1 (0, [])).1 + ecArS (st.drop 2) ≤ ecArS st := by
  rcases st with _ | ⟨a, _ | ⟨b, st⟩⟩ <;> simp [ecArS] <;> omega

theorem ecEntN_two (st : List EcFrame) :
    (st.getD 0 (0, [])).2.length + (st.getD 1 (0, [])).2.length + ecEntN (st.drop 2) ≤ ecEntN st := by
  rcases st with _ | ⟨a, _ | ⟨b, st⟩⟩ <;> simp [ecEntN] <;> omega

theorem ecArS_one (st : List EcFrame) : (st.getD 0 (0, [])).1 + ecArS (st.drop 1) ≤ ecArS st := by
  rcases st with _ | ⟨a, st⟩ <;> simp [ecArS]

theorem ecEntN_one (st : List EcFrame) : (st.getD 0 (0, [])).2.length + ecEntN (st.drop 1) ≤ ecEntN st := by
  rcases st with _ | ⟨a, st⟩ <;> simp [ecEntN]

theorem getD_mem_or (st : List EcFrame) (i : ℕ) : st.getD i (0, []) ∈ st ∨ st.getD i (0, []) = (0, []) := by
  by_cases h : i < st.length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem ecInv_frame {W N T : ℕ} {st : List EcFrame} (h : EcInv W N T st) (i : ℕ) :
    ∀ e ∈ (st.getD i (0, [])).2, e.2 ≤ (st.getD i (0, [])).1 ∧ ctokenBits.size e.1 ≤ T := by
  rcases getD_mem_or st i with hm | he
  · exact h.2.1 _ hm
  · rw [he]; intro e he'; simp at he'

theorem ecInv_mono_drop {W N T : ℕ} {st : List EcFrame} (h : EcInv W N T st) (k : ℕ) :
    ∀ f ∈ st.drop k, ∀ e ∈ f.2, e.2 ≤ f.1 ∧ ctokenBits.size e.1 ≤ T :=
  fun f hf => h.2.1 f (List.mem_of_mem_drop hf)

theorem length_drop_le' (st : List EcFrame) (k : ℕ) : (st.drop k).length ≤ st.length := by simp

/-- **One step keeps the invariant**, with the weight and three more labels and one more token. -/
theorem ecInv_step {W N T : ℕ} {st : List EcFrame} (h : EcInv W N T st) (e : CToken × ℕ)
    (he : ctokenBits.size e.1 ≤ T) : EcInv (W + e.2 + 3) (N + 1) T (ecStep st e) := by
  obtain ⟨hA, hF, hE, hL⟩ := h
  unfold ecStep
  split_ifs with h89 h7
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := ecArS_two st
      rw [ecArS_cons]
      dsimp only
      omega
    · intro f hf x hx
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
        rcases hx with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | rfl
        · have := ecInv_frame ⟨hA, hF, hE, hL⟩ 1 y hy
          simp only [ecSh]; omega
        · have := ecInv_frame ⟨hA, hF, hE, hL⟩ 0 y hy
          simp only [ecSh]; omega
        · exact ⟨Nat.zero_le _, he⟩
      · exact ecInv_mono_drop ⟨hA, hF, hE, hL⟩ 2 f hf x hx
    · have := ecEntN_two st
      rw [ecEntN_cons]
      simp only [List.length_append, List.length_map, List.length_singleton]
      omega
    · simp only [List.length_cons, List.length_drop]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := ecArS_one st
      rw [ecArS_cons]
      dsimp only
      omega
    · intro f hf x hx
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have := ecInv_frame ⟨hA, hF, hE, hL⟩ 0 x hx
          omega
        · exact ⟨by simp, he⟩
      · exact ecInv_mono_drop ⟨hA, hF, hE, hL⟩ 1 f hf x hx
    · have := ecEntN_one st
      rw [ecEntN_cons]
      simp only [List.length_append, List.length_singleton]
      omega
    · simp only [List.length_cons, List.length_drop]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ecArS_cons]
      dsimp only
      omega
    · intro f hf x hx
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨Nat.zero_le _, he⟩
      · exact hF f hf x hx
    · rw [ecEntN_cons]
      simp only [List.length_singleton]
      omega
    · simp only [List.length_cons]; omega

/-- The sum of the weights and three for every token read. -/
def ecWSum (l : List (CToken × ℕ)) : ℕ := (l.map fun e => e.2 + 3).sum

/-- The largest size of a token read. -/
def ecTMax (l : List (CToken × ℕ)) : ℕ := (l.map fun e => ctokenBits.size e.1).foldr max 0

theorem le_ecTMax {l : List (CToken × ℕ)} {e : CToken × ℕ} (h : e ∈ l) : ctokenBits.size e.1 ≤ ecTMax l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
      simp only [ecTMax, List.map_cons, List.foldr_cons] at ih ⊢
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

theorem ecInv_foldl_gen {T : ℕ} : ∀ (l : List (CToken × ℕ)) (W N : ℕ) (st : List EcFrame), EcInv W N T st →
    (∀ e ∈ l, ctokenBits.size e.1 ≤ T) → EcInv (W + ecWSum l) (N + l.length) T (l.foldl ecStep st)
  | [], W, N, st, h, _ => by simpa [ecWSum] using h
  | e :: l, W, N, st, h, hT => by
      have h1 := ecInv_step h e (hT e (List.mem_cons_self ..))
      have h2 := ecInv_foldl_gen l _ _ _ h1 fun x hx => hT x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, ecWSum, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
      have e1 : W + (e.2 + 3 + (l.map fun e => e.2 + 3).sum) = W + e.2 + 3 + (l.map fun e => e.2 + 3).sum := by
        omega
      have e2 : N + (l.length + 1) = N + 1 + l.length := by omega
      rw [e1, e2]
      exact h2

/-- **The invariant after the pass over a list of weighted tokens.** -/
theorem ecInv_foldl (l : List (CToken × ℕ)) : EcInv (ecWSum l) l.length (ecTMax l) (l.foldl ecStep []) := by
  have h := ecInv_foldl_gen (T := ecTMax l) l 0 0 [] ⟨by simp [ecArS], by simp, by simp [ecEntN], by simp⟩
    fun e he => le_ecTMax he
  simpa using h

theorem size_sum_le : ∀ l : List ℕ, natBitEncoding.size l.sum ≤ (l.map fun x => natBitEncoding.size x + 1).sum
  | [] => by simp [natBitEncoding_size_eq_natSize]
  | x :: l => by
      have := natBitEncoding_size_add_le x l.sum
      have ih := size_sum_le l
      simp only [List.sum_cons, List.map_cons]
      omega

theorem size_ecWSum_le (l : List (CToken × ℕ)) : natBitEncoding.size (ecWSum l) ≤ 4 * (listBitEncoding ecEntB).size l := by
  have h1 := size_sum_le (l.map fun e => e.2 + 3)
  have h2 : ∀ l : List (CToken × ℕ), ((l.map fun e => e.2 + 3).map fun x => natBitEncoding.size x + 1).sum ≤
      4 * (listBitEncoding ecEntB).size l := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
        simp only [List.map_cons, List.sum_cons, listBitEncoding_size_cons', prodBitEncoding_size]
        have h3 : natBitEncoding.size (e.2 + 3) ≤ natBitEncoding.size e.2 + 3 := by
          have a := natBitEncoding_size_succ_le e.2
          have b := natBitEncoding_size_succ_le (e.2 + 1)
          have c := natBitEncoding_size_succ_le (e.2 + 1 + 1)
          rw [show e.2 + 3 = e.2 + 1 + 1 + 1 by omega]
          omega
        nlinarith
  exact h1.trans (h2 l)

theorem ecTMax_le (l : List (CToken × ℕ)) : ecTMax l ≤ (listBitEncoding ecEntB).size l := by
  induction l with
  | nil => simp [ecTMax]
  | cons e l ih =>
      simp only [ecTMax, List.map_cons, List.foldr_cons] at ih ⊢
      rw [listBitEncoding_size_cons']
      have h : ecEntB.size e = 2 * ctokenBits.size e.1 + 1 + NB.size e.2 := prodBitEncoding_size _ _ e
      exact max_le (by omega) (by omega)

theorem length_le_lsize {α : Type} (e : BitEncoding α) (l : List α) : l.length ≤ (listBitEncoding e).size l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [listBitEncoding_size_cons', List.length_cons]; omega

/-- **The size of a state under the invariant.** -/
theorem ecState_size_le {W N T : ℕ} {st : List EcFrame} (h : EcInv W N T st) :
    ecStateB.size st ≤ 2 * (N * (2 * natBitEncoding.size W + 1 +
      2 * (N * (2 * T + natBitEncoding.size W + 1 + 1) + 1) + 1) + 1) := by
  obtain ⟨hA, hF, hE, hL⟩ := h
  have hfr : ∀ f ∈ st, ecFrameB.size f ≤
      2 * natBitEncoding.size W + 1 + 2 * (N * (2 * T + natBitEncoding.size W + 1 + 1) + 1) := by
    intro f hf
    have hfa : f.1 ≤ W := by
      have : f.1 ≤ ecArS st := by
        unfold ecArS
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      omega
    have hlen : f.2.length ≤ N := by
      have : f.2.length ≤ ecEntN st := by
        unfold ecEntN
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      omega
    rw [prodBitEncoding_size, ec_nbs]
    have h1 := natBitEncoding_size_mono hfa
    have h2 := lsize_le_of_forall ecEntB (2 * T + natBitEncoding.size W + 1) f.2 (fun e he => by
      obtain ⟨hc, ht⟩ := hF f hf e he
      rw [prodBitEncoding_size, ec_nbs]
      have := natBitEncoding_size_mono (hc.trans hfa)
      omega)
    have h3 := Nat.mul_le_mul_right (2 * T + natBitEncoding.size W + 1 + 1) hlen
    omega
  have h5 := lsize_le_of_forall ecFrameB _ st hfr
  have h4 := Nat.mul_le_mul_right (2 * natBitEncoding.size W + 1 +
    2 * (N * (2 * T + natBitEncoding.size W + 1 + 1) + 1) + 1) hL
  show (listBitEncoding ecFrameB).size st ≤ _
  omega

/-- **Every state of the pass is within the cube of its input.** -/
theorem ecPass_bound (l : List (CToken × ℕ)) (consumed remaining : List (CToken × ℕ))
    (hs : l = consumed ++ remaining) :
    ecStateB.size (consumed.foldl ecStep []) ≤
      100 * ((prodBitEncoding ecStateB (listBitEncoding ecEntB)).size ([], l) + 1) ^ 3 := by
  have h := ecState_size_le (ecInv_foldl consumed)
  have hc : (listBitEncoding ecEntB).size consumed ≤ (listBitEncoding ecEntB).size l := by
    rw [hs]; exact listBitEncoding_size_append_le _ _ _
  have hin : (listBitEncoding ecEntB).size l ≤ (prodBitEncoding ecStateB (listBitEncoding ecEntB)).size ([], l) := by
    rw [prodBitEncoding_size]; dsimp only; omega
  generalize (prodBitEncoding ecStateB (listBitEncoding ecEntB)).size ([], l) = s at hin ⊢
  have hW := size_ecWSum_le consumed
  have hT := ecTMax_le consumed
  have hN := length_le_lsize ecEntB consumed
  generalize natBitEncoding.size (ecWSum consumed) = A at h hW
  generalize ecTMax consumed = Tm at h hT
  generalize consumed.length = Nn at h hN
  have hA : A ≤ 4 * s := by omega
  have hTm : Tm ≤ s := by omega
  have hNn : Nn ≤ s := by omega
  have m1 : Nn * (2 * Tm + A + 1 + 1) ≤ s * (6 * s + 2) := Nat.mul_le_mul hNn (by omega)
  have m2 : Nn * (2 * A + 1 + 2 * (Nn * (2 * Tm + A + 1 + 1) + 1) + 1) ≤
      s * (8 * s + 1 + 2 * (s * (6 * s + 2) + 1) + 1) := Nat.mul_le_mul hNn (by omega)
  have k3 : 2 * (s * (8 * s + 1 + 2 * (s * (6 * s + 2) + 1) + 1) + 1) ≤ 100 * (s + 1) ^ 3 := by
    nlinarith [Nat.zero_le s]
  omega

end Size

/-! ## The pass -/

section Pass

variable {I : Type} {eI : BitEncoding I} (lwP : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB)
  (toksP : Program I (List CToken) eI TB)

/-- **The pass over the tokens**, as a program: the last frame. -/
def ecPassP : Program I EcFrame eI ecFrameB :=
  getDP (natProgram 0) ((boundedFold ecStateB ecEntB ecStepP [] 100 3).comp
    ((constant eI ecStateB []).fanout (ecWtsP lwP toksP))) (0, [])

/-- **The pass prints the number of labels and the annotated tokens** of a compressed expression whose tokens the
program of the tokens prints. -/
theorem ecPassP_run {n : ℕ} {S : CouponSignature n} (x : I) (c : CExpr S) (h : toksP.run x = c.tokens) :
    (ecPassP lwP toksP).run x = (ecAr (fun t => lwP.run (t, x)) c, ecAnn (fun t => lwP.run (t, x)) c) := by
  have hfun : (fun s e => ecStepP.run (s, e)) = ecStep := funext fun s => funext fun e => ecStepP_run s e
  simp only [ecPassP, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    ecWtsP_run, h]
  rw [boundedFold_run]
  · rw [hfun, foldl_ecStep_tokens]
    rfl
  · intro consumed remaining hs
    unfold stateAfter
    rw [hfun]
    exact ecPass_bound _ consumed remaining hs

/-- The coordinates of the variables of annotated tokens, as a program. -/
def ecVarsP (annP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB)) :
    Program I (List ℕ) eI (listBitEncoding NB) :=
  (mapFramedList ((ifProgram (isNatProgram ((projectFirst NB _).comp (projectFirst ctokenBits NB)) 1)
      (addP (projectSecond ctokenBits NB) (natProgram 1)) (projectSecond ctokenBits NB)))).comp
    (filterWithProgram annP (orBP (isNatProgram ((projectFirst NB _).comp
        ((projectFirst ctokenBits NB).comp (entProgram ecEntB))) 0)
      (orBP (isNatProgram ((projectFirst NB _).comp ((projectFirst ctokenBits NB).comp (entProgram ecEntB))) 1)
        (isNatProgram ((projectFirst NB _).comp ((projectFirst ctokenBits NB).comp (entProgram ecEntB))) 7))))

theorem ecVars_eq_map_filter (l : List (CToken × ℕ)) :
    ecVars l = (l.filter fun e => e.1.1 = 0 ∨ e.1.1 = 1 ∨ e.1.1 = 7).map
      fun e => if e.1.1 = 1 then e.2 + 1 else e.2 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [ecVars, List.filterMap_cons, ecVarOf] at ih ⊢
      rw [ih]
      by_cases h0 : e.1.1 = 0
      · simp [h0]
      by_cases h1 : e.1.1 = 1
      · simp [h1]
      by_cases h7 : e.1.1 = 7
      · simp [h7]
      · simp [h0, h1, h7]

theorem ecVarsP_run (annP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB)) (x : I) :
    (ecVarsP annP).run x = ecVars (annP.run x) := by
  rw [ecVars_eq_map_filter]
  simp only [ecVarsP, Program.comp_run, mapFramedList_run, filterWithProgram_run]
  rw [List.filter_congr (q := fun e => decide (e.1.1 = 0 ∨ e.1.1 = 1 ∨ e.1.1 = 7))
    (fun e _ => Bool.eq_iff_iff.mpr (by
      simp only [orBP_run, isNatProgram_run, entProgram_run, Program.comp_run, projectFirst_run, Bool.or_eq_true]
      rcases e with ⟨⟨t, _⟩, _⟩
      by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> by_cases h7 : t = 7 <;> simp_all))]
  refine List.map_congr_left fun e _ => ?_
  by_cases h : e.1.1 = 1 <;> simp [ifProgram_run, addP_run, h]

end Pass

end SymPlGH.Paper.Section14Composite
