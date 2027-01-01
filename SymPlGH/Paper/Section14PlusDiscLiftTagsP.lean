module

public import SymPlGH.Paper.Section14PlusDiscLiftTags
public import SymPlGH.Paper.Section14PlusDiscFamilyROffFold
public import SymPlGH.Paper.Section14PlusDiscFamilyROffStep
public import SymPlGH.Paper.Section14PlusDiscCOffProg

/-!
# The positions in a disc with seams as a program on the tokens (Lemma 14.36)

The tags of the tokens of a symbolic disc are its tags (`Disc.stoks_fst`), and a disc written with strings of another
kind has the same tags (`discRel_lpTags`). The walk of `lpLift` is a program (`lpLiftGP`): one part is skipped by a
bounded fold (`lpSkipP`), a step of the walk is a fixed composite of such programs (`lpStepP`), and the walk is a
bounded fold over the tags of the second disc, its state bounded by the sizes of its inputs (every part of the state is
a suffix of an input, or a position read so far of at most four steps per step).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run
  orBP orBP_run andBP andBP_run addP addP_run subP subP_run leP leP_run boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

/-! ## The tags of the tokens -/

section Tags

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem Term.stoks_fst : ∀ t : STerm P, (Term.stoks t).map Prod.fst = Term.lpTags t
  | .atom _ => rfl
  | .ident _ => rfl
  | .comp f g => by simp [Term.stoks, Term.lpTags, Term.stoks_fst f, Term.stoks_fst g]
  | .tensor f g => by simp [Term.stoks, Term.lpTags, Term.stoks_fst f, Term.stoks_fst g]

mutual
/-- **The tags of the tokens of a symbolic disc are its tags.** -/
theorem Disc.stoks_fst : ∀ d : SDisc P, (Disc.stoks Cat ws d).map Prod.fst = Disc.lpTags d
  | .local _ none b => by simp [Disc.stoks, Disc.lpTags, Body.stoks_fst b]
  | .local _ (some l) b => by simp [Disc.stoks, Disc.lpTags, Term.stoks_fst l, Body.stoks_fst b]
  | .wrap _ _ chi d => by simp [Disc.stoks, Disc.lpTags, Term.stoks_fst chi, Disc.stoks_fst d]
  | .bend _ => rfl
  | .pairing d _ _ _ _ => by simp [Disc.stoks, Disc.lpTags, Disc.stoks_fst d]
  | .bendFront _ d _ => by simp [Disc.stoks, Disc.lpTags, Disc.stoks_fst d]

theorem Body.stoks_fst : ∀ b : SBody P, (Body.stoks Cat ws b).map Prod.fst = Body.lpTags b
  | .nil => rfl
  | .disc d r => by simp [Body.stoks, Body.lpTags, Disc.stoks_fst d, Body.stoks_fst r]
  | .leg _ r => by simp [Body.stoks, Body.lpTags, Body.stoks_fst r]
end

end Tags

section Rel

variable {W W' A A' : Type} {sp : List W → List W'} {RA RL : A → A' → Prop}

theorem termRel_lpTags {R : A → A' → Prop} : ∀ (t : Term W A) (t' : Term W' A'), TermRel sp R t t' →
    Term.lpTags t = Term.lpTags t'
  | .atom _, t', h => by cases t' <;> first | rfl | exact h.elim
  | .ident _, t', h => by cases t' <;> first | rfl | exact h.elim
  | .comp f g, t', h => by
      cases t' <;> first
        | exact h.elim
        | simp only [Term.lpTags, termRel_lpTags f _ h.1, termRel_lpTags g _ h.2]
  | .tensor f g, t', h => by
      cases t' <;> first
        | exact h.elim
        | simp only [Term.lpTags, termRel_lpTags f _ h.1, termRel_lpTags g _ h.2]

mutual
/-- **A disc written with strings of another kind has the same tags.** -/
theorem discRel_lpTags : ∀ (d : Disc W A) (d' : Disc W' A'), DiscRel sp RA RL d d' → Disc.lpTags d = Disc.lpTags d'
  | .local _ none b, d', h => by
      rcases d' with ⟨_, _ | _, b'⟩ | _ | _ | _ | _ <;> first
        | exact h.elim
        | simp only [Disc.lpTags, bodyRel_lpTags b b' h.2]
  | .local _ (some l) b, d', h => by
      rcases d' with ⟨_, _ | l', b'⟩ | _ | _ | _ | _ <;> first
        | exact h.elim
        | simp only [Disc.lpTags, termRel_lpTags l l' h.2.1, bodyRel_lpTags b b' h.2.2]
  | .wrap _ _ chi d, d', h => by
      rcases d' with ⟨_, _ | _, _⟩ | ⟨_, _, chi', d'⟩ | _ | _ | _ <;> first
        | exact h.elim
        | simp only [Disc.lpTags, termRel_lpTags chi chi' h.2.2.1, discRel_lpTags d d' h.2.2.2]
  | .bend _, d', h => by
      rcases d' with ⟨_, _ | _, _⟩ | _ | _ | _ | _ <;> first | exact h.elim | rfl
  | .pairing d _ _ _ _, d', h => by
      rcases d' with ⟨_, _ | _, _⟩ | _ | _ | ⟨d', _, _, _, _⟩ | _ <;> first
        | exact h.elim
        | simp only [Disc.lpTags, discRel_lpTags d d' h.1]
  | .bendFront _ d _, d', h => by
      rcases d' with ⟨_, _ | _, _⟩ | _ | _ | _ | ⟨_, d', _⟩ <;> first
        | exact h.elim
        | simp only [Disc.lpTags, discRel_lpTags d d' h.2.1]

theorem bodyRel_lpTags : ∀ (b : Body W A) (b' : Body W' A'), BodyRel sp RA RL b b' → Body.lpTags b = Body.lpTags b'
  | .nil, b', h => by rcases b' with _ | _ | _ <;> first | exact h.elim | rfl
  | .disc d r, b', h => by
      rcases b' with _ | ⟨d', r'⟩ | _ <;> first
        | exact h.elim
        | simp only [Body.lpTags, discRel_lpTags d d' h.1, bodyRel_lpTags r r' h.2]
  | .leg _ r, b', h => by
      rcases b' with _ | _ | ⟨_, r'⟩ <;> first
        | exact h.elim
        | simp only [Body.lpTags, bodyRel_lpTags r r' h.2]
end

end Rel

/-! ## Sizes -/

theorem lp_natSize_le (y : ℕ) : natBitEncoding.size y ≤ y := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem lp_lsize_suffix {α : Type} (e : BitEncoding α) {a l : List α} (h : a <:+ l) :
    (listBitEncoding e).size a ≤ (listBitEncoding e).size l := by
  obtain ⟨p, rfl⟩ := h
  have h1 := listBitEncoding_size_append e p a
  have h2 := lsize_ge_length e p
  omega

/-! ## Prefixes of positions -/

/-- The test of a step. -/
def lpStepIsP (s : Step) : Program Step Bool stepBits BB :=
  @ofFiniteDomain Step Bool coStepFin stepBits BB (fun t => decide (s = t))

section Pre

variable {I : Type} {eI : BitEncoding I}

/-- **The steps `l` start the position**, as a program. -/
def lpPreP : List Step → Program I (List Step) eI stepsBits → Program I Bool eI BB
  | [], _ => constant eI BB true
  | s :: l, q => andBP (andBP (leP (natProgram 1) (lengthProgram q))
      ((lpStepIsP s).comp (getDP (natProgram 0) q Step.compL))) (lpPreP l (dropP (natProgram 1) q))

theorem lpPreP_run : ∀ (l : List Step) (q : Program I (List Step) eI stepsBits) (x : I),
    (lpPreP l q).run x = lpPre l (q.run x)
  | [], q, x => by simp [lpPreP, lpPre]
  | s :: l, q, x => by
      rw [lpPreP, andBP_run, andBP_run, lpPreP_run l, leP_run, Program.comp_run, lengthProgram_run, getDP_run,
        dropP_run, natProgram_run, natProgram_run]
      generalize q.run x = u
      rcases u with _ | ⟨t, r⟩ <;> simp [lpPre, lpStepIsP]

/-- The number of parts of a construction with the tag `t`, as a program. -/
def lpArityP (t : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (orBP (isNatProgram t 1) (orBP (isNatProgram t 2) (orBP (isNatProgram t 7)
      (orBP (isNatProgram t 11) (isNatProgram t 12))))) (natProgram 2)
    (ifProgram (orBP (isNatProgram t 0) (orBP (isNatProgram t 4) (orBP (isNatProgram t 5) (isNatProgram t 8))))
      (natProgram 1) (natProgram 0))

theorem lpArityP_run (t : Program I ℕ eI NB) (x : I) : (lpArityP t).run x = lpArity (t.run x) := by
  simp [lpArityP, lpArity]

end Pre

/-! ## Skipping one part -/

/-- Lists of tags. -/
abbrev lpTB : BitEncoding (List ℕ) := listBitEncoding NB

/-- Pairs of numbers. -/
abbrev lpPairB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB

/-- One tag read, as a program. -/
def lpSkipStepP : Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding lpPairB NB) lpPairB :=
  ifProgram (isNatProgram ((projectFirst NB NB).comp (projectFirst lpPairB NB)) 0) (projectFirst lpPairB NB)
    ((addP (subP ((projectFirst NB NB).comp (projectFirst lpPairB NB)) (natProgram 1))
        (lpArityP (projectSecond lpPairB NB))).fanout
      (addP ((projectSecond NB NB).comp (projectFirst lpPairB NB)) (natProgram 1)))

theorem lpSkipStepP_run (s : ℕ × ℕ) (t : ℕ) : lpSkipStepP.run (s, t) = lpSkipStep s t := by
  by_cases h : s.1 = 0 <;> simp [lpSkipStepP, lpSkipStep, lpArityP_run, h]

theorem lpArity_le (t : ℕ) : lpArity t ≤ 2 := by
  unfold lpArity; split_ifs <;> omega

theorem foldl_lpSkipStep_le : ∀ (l : List ℕ) (s : ℕ × ℕ),
    (l.foldl lpSkipStep s).1 ≤ s.1 + l.length ∧ (l.foldl lpSkipStep s).2 ≤ s.2 + l.length
  | [], s => by simp
  | t :: l, s => by
      have h := foldl_lpSkipStep_le l (lpSkipStep s t)
      have h1 : (lpSkipStep s t).1 ≤ s.1 + 1 ∧ (lpSkipStep s t).2 ≤ s.2 + 1 := by
        unfold lpSkipStep
        split_ifs
        · omega
        · have := lpArity_le t
          simp only
          omega
      simp only [List.foldl_cons, List.length_cons]
      omega

/-- **The tags past the first part, as a program**: a bounded fold counting the parts still expected. -/
def lpSkipP : Program (List ℕ) (List ℕ) lpTB lpTB :=
  dropP ((projectSecond NB NB).comp ((boundedFold lpPairB NB lpSkipStepP (0, 0) 3 1).comp
    ((constant lpTB lpPairB (1, 0)).fanout (Program.identity lpTB)))) (Program.identity lpTB)

theorem lpSkipP_run (l : List ℕ) : lpSkipP.run l = lpSkip l := by
  have hfun : (fun s t => lpSkipStepP.run (s, t)) = lpSkipStep :=
    funext fun s => funext fun t => lpSkipStepP_run s t
  simp only [lpSkipP, dropP_run, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    projectSecond_run]
  rw [boundedFold_run]
  · rw [hfun]; rfl
  intro consumed remaining h
  unfold stateAfter
  rw [hfun, prodBitEncoding_size, prodBitEncoding_size, pow_one]
  have hb := foldl_lpSkipStep_le consumed (1, 0)
  have hk : NB.size (consumed.foldl lpSkipStep (1, 0)).1 ≤ _ := lp_natSize_le _
  have hn : NB.size (consumed.foldl lpSkipStep (1, 0)).2 ≤ _ := lp_natSize_le _
  have hl := lsize_ge_length NB l
  have hlen : consumed.length ≤ l.length := by rw [h]; simp
  simp only at hb ⊢
  omega

theorem lpSkip_suffix (l : List ℕ) : lpSkip l <:+ l := List.drop_suffix _ _

theorem lpSeamIn_suffix (a : List ℕ) : lpSeamIn a <:+ a := by
  unfold lpSeamIn lpSeamB3 lpSeamB1
  exact (List.tail_suffix _).trans ((lpSkip_suffix _).trans ((List.tail_suffix _).trans ((List.tail_suffix _).trans
    ((lpSkip_suffix _).trans (List.tail_suffix _)))))

/-! ## A step of the walk -/

/-- The states of the walk. -/
abbrev lpStateB : BitEncoding LpState :=
  prodBitEncoding NB (prodBitEncoding lpTB (prodBitEncoding lpTB (prodBitEncoding stepsBits stepsBits)))

/-- A state and an entry read. -/
abbrev lpInB : BitEncoding (LpState × ℕ) := prodBitEncoding lpStateB NB

/-- The parts of the state read by a step. -/
abbrev lpSP : Program (LpState × ℕ) LpState lpInB lpStateB := projectFirst lpStateB NB
abbrev lpMP : Program (LpState × ℕ) ℕ lpInB NB := (projectFirst NB _).comp lpSP
abbrev lpAP : Program (LpState × ℕ) (List ℕ) lpInB lpTB := (projectFirst lpTB _).comp ((projectSecond NB _).comp lpSP)
abbrev lpA'P : Program (LpState × ℕ) (List ℕ) lpInB lpTB :=
  (projectFirst lpTB _).comp ((projectSecond lpTB _).comp ((projectSecond NB _).comp lpSP))
abbrev lpQP : Program (LpState × ℕ) (List Step) lpInB stepsBits :=
  (projectFirst stepsBits stepsBits).comp ((projectSecond lpTB _).comp ((projectSecond lpTB _).comp
    ((projectSecond NB _).comp lpSP)))
abbrev lpOutP : Program (LpState × ℕ) (List Step) lpInB stepsBits :=
  (projectSecond stepsBits stepsBits).comp ((projectSecond lpTB _).comp ((projectSecond lpTB _).comp
    ((projectSecond NB _).comp lpSP)))

/-- The first tag is `k`. -/
abbrev lpIsP (l : Program (LpState × ℕ) (List ℕ) lpInB lpTB) (k : ℕ) : Program (LpState × ℕ) Bool lpInB BB :=
  isNatProgram (getDP (natProgram 0) l 99) k

/-- The tail. -/
abbrev lpTlP (l : Program (LpState × ℕ) (List ℕ) lpInB lpTB) : Program (LpState × ℕ) (List ℕ) lpInB lpTB :=
  dropP (natProgram 1) l

/-- Past the first part. -/
abbrev lpSkP (l : Program (LpState × ℕ) (List ℕ) lpInB lpTB) : Program (LpState × ℕ) (List ℕ) lpInB lpTB :=
  lpSkipP.comp l

/-- A state from its parts. -/
abbrev lpMkP (k : ℕ) (a a' : Program (LpState × ℕ) (List ℕ) lpInB lpTB)
    (q out : Program (LpState × ℕ) (List Step) lpInB stepsBits) : Program (LpState × ℕ) LpState lpInB lpStateB :=
  (natProgram k).fanout (a.fanout (a'.fanout (q.fanout out)))

/-- The position read so far with the steps `l` added. -/
abbrev lpApP (l : List Step) : Program (LpState × ℕ) (List Step) lpInB stepsBits :=
  appP lpOutP (constant lpInB stepsBits l)

/-- The rest of the position past `k` steps. -/
abbrev lpDqP (k : ℕ) : Program (LpState × ℕ) (List Step) lpInB stepsBits := dropP (natProgram k) lpQP

/-- Both first tags are `k`. -/
abbrev lpBothP (k : ℕ) : Program (LpState × ℕ) Bool lpInB BB := andBP (lpIsP lpAP k) (lpIsP lpA'P k)

/-- The tags past the outer local tensor of a seam. -/
abbrev lpB1P : Program (LpState × ℕ) (List ℕ) lpInB lpTB := lpSkP (lpTlP lpA'P)
/-- The tags past the inner local tensor of a seam. -/
abbrev lpB3P : Program (LpState × ℕ) (List ℕ) lpInB lpTB := lpSkP (lpTlP (lpTlP lpB1P))
/-- The tags of the disc inside a seam. -/
abbrev lpInP : Program (LpState × ℕ) (List ℕ) lpInB lpTB := lpTlP lpB3P
/-- The tags past the disc inside a seam. -/
abbrev lpB4P : Program (LpState × ℕ) (List ℕ) lpInB lpTB := lpSkP lpInP

/-- The tags of the second disc start with a seam. -/
abbrev lpSeamP : Program (LpState × ℕ) Bool lpInB BB :=
  andBP (andBP (andBP (andBP (andBP (lpIsP lpA'P 1) (lpIsP lpB1P 7)) (lpIsP (lpTlP lpB1P) 1)) (lpIsP lpB3P 7))
    (lpIsP lpB4P 6)) (lpIsP (lpTlP lpB4P) 6)

/-- **One step of the walk, as a program** (the entry read is not used). -/
def lpStepP : Program (LpState × ℕ) LpState lpInB lpStateB :=
  ifProgram (isNatProgram lpMP 1)
    (ifProgram (andBP (lpIsP lpAP 2) lpSeamP) (lpMkP 1 lpAP lpInP lpQP (lpApP lpSeamSteps)) <|
     ifProgram (lpBothP 0) (lpMkP 2 (lpTlP lpAP) (lpTlP lpA'P) lpQP lpOutP) <|
     ifProgram (andBP (lpBothP 1) (lpPreP [Step.compR] lpQP))
       (lpMkP 2 (lpSkP (lpTlP lpAP)) (lpSkP (lpTlP lpA'P)) (lpDqP 1) (lpApP [Step.compR])) <|
     ifProgram (andBP (lpBothP 2) (lpPreP lpWrapSteps lpQP))
       (lpMkP 1 (lpSkP (lpTlP lpAP)) (lpSkP (lpTlP lpA'P)) (lpDqP 4) (lpApP lpWrapSteps)) <|
     ifProgram (andBP (lpBothP 4) (lpPreP [Step.compL] lpQP))
       (lpMkP 1 (lpTlP lpAP) (lpTlP lpA'P) (lpDqP 1) (lpApP [Step.compL])) <|
     ifProgram (andBP (lpBothP 5) (lpPreP [Step.compR, Step.tens_l] lpQP))
       (lpMkP 1 (lpTlP lpAP) (lpTlP lpA'P) (lpDqP 2) (lpApP [Step.compR, Step.tens_l])) <|
     lpMkP 0 lpAP lpA'P lpQP lpOutP) <|
  ifProgram (isNatProgram lpMP 2)
    (ifProgram (andBP (lpBothP 7) (lpPreP [Step.tens_l] lpQP))
       (lpMkP 1 (lpTlP lpAP) (lpTlP lpA'P) (lpDqP 1) (lpApP [Step.tens_l])) <|
     ifProgram (andBP (lpBothP 7) (lpPreP [Step.tens_r] lpQP))
       (lpMkP 2 (lpSkP (lpTlP lpAP)) (lpSkP (lpTlP lpA'P)) (lpDqP 1) (lpApP [Step.tens_r])) <|
     ifProgram (andBP (lpBothP 8) (lpPreP [Step.tens_r] lpQP))
       (lpMkP 2 (lpTlP lpAP) (lpTlP lpA'P) (lpDqP 1) (lpApP [Step.tens_r])) <|
     lpMkP 0 lpAP lpA'P lpQP lpOutP)
  lpSP

set_option maxHeartbeats 1600000 in
theorem lpStepP_run (s : LpState) (e : ℕ) : lpStepP.run (s, e) = lpStep s := by
  obtain ⟨m, a, a', q, out⟩ := s
  simp only [lpStepP, ifProgram_run, andBP_run, isNatProgram_run, getDP_run, dropP_run, natProgram_run,
    Program.comp_run, lpSkipP_run, lpPreP_run, appP_run, constant_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lpSP, lpMP, lpAP, lpA'P, lpQP, lpOutP, lpIsP, lpTlP, lpSkP, lpMkP, lpApP, lpDqP, lpBothP,
    lpB1P, lpB3P, lpInP, lpB4P, lpSeamP]
  simp only [lpStep, lpSeamOK, lpSeamIn, lpSeamB1, lpSeamB3, lpSeamB4, lpHd, List.drop_one]
  rfl

/-! ## The walk -/

/-- The bound on the state of the walk: every list a suffix of an input, at most four steps read per step. -/
def LpInv (ta ta' : List ℕ) (q0 : List Step) (t : ℕ) (s : LpState) : Prop :=
  s.1 ≤ 2 ∧ s.2.1 <:+ ta ∧ s.2.2.1 <:+ ta' ∧ s.2.2.2.1 <:+ q0 ∧ s.2.2.2.2.length ≤ 4 * t

set_option maxHeartbeats 1600000 in
theorem lpStep_inv {ta ta' : List ℕ} {q0 : List Step} {t : ℕ} {s : LpState} (h : LpInv ta ta' q0 t s) :
    LpInv ta ta' q0 (t + 1) (lpStep s) := by
  obtain ⟨hm, ha, ha', hq, ho⟩ := h
  unfold lpStep
  split_ifs
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals first
    | omega
    | exact (List.tail_suffix _).trans ha
    | exact (List.tail_suffix _).trans ha'
    | exact (lpSkip_suffix _).trans ((List.tail_suffix _).trans ha)
    | exact (lpSkip_suffix _).trans ((List.tail_suffix _).trans ha')
    | exact (lpSeamIn_suffix _).trans ha'
    | exact (List.drop_suffix _ _).trans hq
    | (simp only [List.length_append, lpSeamSteps, lpWrapSteps, List.length_cons, List.length_nil]; omega)

theorem lpStep_iterate_inv {ta ta' : List ℕ} {q0 : List Step} :
    ∀ (n t : ℕ) (s : LpState), LpInv ta ta' q0 t s → LpInv ta ta' q0 (t + n) (lpStep^[n] s)
  | 0, _, _, h => h
  | n + 1, t, s, h => by
      rw [Function.iterate_succ_apply, show t + (n + 1) = (t + 1) + n by omega]
      exact lpStep_iterate_inv n (t + 1) _ (lpStep_inv h)

section Walk

variable {I : Type} {eI : BitEncoding I}

/-- **The walk of `lpLift`, as a program**: a bounded fold of `lpStepP` over the tags of the second disc, from the
tags `taP`, `ta'P` and the position `qP`. -/
def lpLiftGP (taP ta'P : Program I (List ℕ) eI lpTB) (qP : Program I (List Step) eI stepsBits) :
    Program I (List Step) eI stepsBits :=
  (appP ((projectSecond stepsBits stepsBits).comp ((projectSecond lpTB _).comp ((projectSecond lpTB _).comp
      (projectSecond NB _))))
    ((projectFirst stepsBits stepsBits).comp ((projectSecond lpTB _).comp ((projectSecond lpTB _).comp
      (projectSecond NB _))))).comp
  ((boundedFold lpStateB NB lpStepP (0, [], [], [], []) 64 1).comp
    (((natProgram 1).fanout (taP.fanout (ta'P.fanout (qP.fanout (constant eI stepsBits []))))).fanout ta'P))

set_option maxHeartbeats 800000 in
/-- **The program of the walk computes `lpLift`.** -/
theorem lpLiftGP_run (taP ta'P : Program I (List ℕ) eI lpTB) (qP : Program I (List Step) eI stepsBits) (x : I) :
    (lpLiftGP taP ta'P qP).run x = lpLift (taP.run x) (ta'P.run x) (qP.run x) := by
  have hfun : (fun s e => lpStepP.run (s, e)) = fun s _ => lpStep s :=
    funext fun s => funext fun e => lpStepP_run s e
  simp only [lpLiftGP, Program.comp_run, Program.fanout_run, constant_run, natProgram_run]
  rw [boundedFold_run]
  · rw [hfun, foldl_lpStep]
    simp [lpLift, lpRes]
  intro consumed remaining h
  unfold stateAfter
  rw [hfun, foldl_lpStep, pow_one]
  obtain ⟨hm, ha, ha', hq, ho⟩ := lpStep_iterate_inv (ta := taP.run x) (ta' := ta'P.run x) (q0 := qP.run x)
    consumed.length 0 (1, taP.run x, ta'P.run x, qP.run x, [])
    ⟨by simp, List.suffix_refl _, List.suffix_refl _, List.suffix_refl _, by simp⟩
  generalize lpStep^[consumed.length] (1, taP.run x, ta'P.run x, qP.run x, []) = s at hm ha ha' hq ho
  obtain ⟨m, a, a', q, out⟩ := s
  dsimp only at hm ha ha' hq ho
  have h1 := lp_lsize_suffix NB ha
  have h2 := lp_lsize_suffix NB ha'
  have h3 := lp_lsize_suffix stepBits hq
  have h4 := stepsBits_size_le out
  have h5 : NB.size m ≤ m := lp_natSize_le m
  have h6 := lsize_ge_length NB (ta'P.run x)
  have hlen : consumed.length ≤ (ta'P.run x).length := by rw [h]; simp
  simp only [prodBitEncoding_size]
  nlinarith

end Walk

end SymPlGH.Paper.Section14Record
