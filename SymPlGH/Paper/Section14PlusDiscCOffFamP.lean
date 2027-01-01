module

public import SymPlGH.Paper.Section14PlusDiscCOffFam
public import SymPlGH.Paper.Section14PlusDiscCOffProg

/-!
# The tokens of the discs of the family at their positions, as a program (proof of Lemma 14.36)

* `coFamStepP`: one token on the stack of the discs of the family, as a program;
* `CoFamInv`, `coFamState_size_le`: every stack of the fold has at most twice as many frames and entries as tokens
  read, positions of at most four steps per token and tokens of the input, so its size is at most a cube of the size of
  the input;
* `coFamP`, `coFamP_run`: **the fold, as a program**;
* `coTokAtP`, `coTokAtP_run`: **the first token of the disc of the family at a position, as a program**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run lengthProgram lengthProgram_run eqP eqP_run
  filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run appP appP_run orBP orBP_run
  isNatProgram isNatProgram_run boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

variable {P : PlusData}

/-! ## Encodings and the step -/

/-- An entry: a position and a token. -/
abbrev famEntB (P : PlusData) : BitEncoding (List Step × DTok P) := prodBitEncoding stepsBits (dtokBits P)

/-- A frame. -/
abbrev famFrameB (P : PlusData) : BitEncoding (List (List Step × DTok P)) := listBitEncoding (famEntB P)

/-- A stack. -/
abbrev famStateB (P : PlusData) : BitEncoding (List (List (List Step × DTok P))) := listBitEncoding (famFrameB P)

section Pieces

variable {I : Type} {eI : BitEncoding I}

/-- The entries of a frame moved to a part, as a program. -/
def famPreP (ps : List Step) (l : Program I (List (List Step × DTok P)) eI (famFrameB P)) :
    Program I (List (List Step × DTok P)) eI (famFrameB P) :=
  let e := entProgram (eI := eI) (famEntB P)
  mapWithProgram l ((appP (constant _ stepsBits ps) ((projectFirst stepsBits _).comp e)).fanout
    ((projectSecond stepsBits _).comp e))

theorem famPreP_run (ps : List Step) (l : Program I (List (List Step × DTok P)) eI (famFrameB P)) (x : I) :
    (famPreP ps l).run x = famPre ps (l.run x) := by
  simp only [famPreP, mapWithProgram_run, Program.fanout_run, appP_run, constant_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, famPre]

end Pieces

/-- **One token on the stack of the discs of the family, as a program.** -/
def coFamStepP : Program (List (List (List Step × DTok P)) × DTok P) (List (List (List Step × DTok P)))
    (prodBitEncoding (famStateB P) (dtokBits P)) (famStateB P) :=
  let st := projectFirst (famStateB P) (dtokBits P)
  let t := projectSecond (famStateB P) (dtokBits P)
  let tag := (projectFirst NB _).comp t
  let F := getDP (natProgram 0) st []
  let G := getDP (natProgram 0) (dropP (natProgram 1) st) []
  let r1 := dropP (natProgram 1) st
  let r2 := dropP (natProgram 2) st
  let top := (constant _ stepsBits []).fanout t
  ifProgram (isNatProgram tag 0) (consP (consP top F) r1) <|
  ifProgram (isNatProgram tag 1) (consP (consP top (famPreP [.compR] G)) r2) <|
  ifProgram (isNatProgram tag 2) (consP (consP top (famPreP [.compR, .compR, .tens_r, .tens_l] G)) r2) <|
  ifProgram (isNatProgram tag 3) (consP (consP top (constant _ _ [])) st) <|
  ifProgram (isNatProgram tag 4) (consP (consP top (famPreP [.compL] F)) r1) <|
  ifProgram (isNatProgram tag 5) (consP (consP top (famPreP [.compR, .tens_l] F)) r1) <|
  ifProgram (isNatProgram tag 6) (consP (constant _ _ []) st) <|
  ifProgram (isNatProgram tag 7) (consP (appP (famPreP [.tens_l] F) (famPreP [.tens_r] G)) r2) <|
  ifProgram (isNatProgram tag 8) (consP (famPreP [.tens_r] F) r1) <|
  ifProgram (orBP (isNatProgram tag 9) (isNatProgram tag 10)) (consP (constant _ _ []) st) <|
  ifProgram (orBP (isNatProgram tag 11) (isNatProgram tag 12)) (consP (constant _ _ []) r2) st

theorem coFamStepP_run (s : List (List (List Step × DTok P))) (t : DTok P) :
    coFamStepP.run (s, t) = coFamStep s t := by
  have hhead (l : List (List (List Step × DTok P))) : l.getD 0 [] = l.headD [] := by cases l <;> rfl
  have htail (l : List (List (List Step × DTok P))) : l.drop 2 = l.tail.tail := by
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
  obtain ⟨k, w, a, l, n⟩ := t
  simp only [coFamStepP, coFamStep, ifProgram_run, isNatProgram_run, orBP_run, consP_run, appP_run, famPreP_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, dropP_run,
    natProgram_run, constant_run, hhead, htail, List.drop_one]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [decide_eq_true_eq, ↓reduceIte, Nat.reduceEqDiff, Bool.or_eq_true, decide_eq_true_eq,
      Bool.false_or, Bool.or_false, or_self, or_false, false_or, decide_false, decide_true] <;> rfl

/-! ## The invariant and the size -/

/-- The number of frames and entries of a stack. -/
def famCnt (s : List (List (List Step × DTok P))) : ℕ := (s.map fun f => f.length + 1).sum

/-- **The invariant of the stack after the tokens `c`.** -/
structure CoFamInv (c : List (DTok P)) (s : List (List (List Step × DTok P))) : Prop where
  cnt : famCnt s ≤ 2 * c.length
  ent : ∀ f ∈ s, ∀ e ∈ f, e.1.length ≤ 4 * c.length ∧ e.2 ∈ c

private theorem famSplit (s : List (List (List Step × DTok P))) :
    (s.headD []).length + 1 + ((s.tail.headD []).length + 1) + famCnt s.tail.tail ≤ famCnt s + 2 ∧
      (s.headD []).length + 1 + famCnt s.tail ≤ famCnt s + 1 ∧
      (∀ f ∈ s.tail, f ∈ s) ∧ (∀ f ∈ s.tail.tail, f ∈ s) ∧ (s.headD [] ∈ s ∨ s.headD [] = []) ∧
      (s.tail.headD [] ∈ s ∨ s.tail.headD [] = []) := by
  rcases s with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [famCnt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [famCnt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [famCnt]; omega
    · simp [famCnt]
    · intro f hf; simp only [List.tail_cons] at hf; simp [hf]
    · intro f hf; simp only [List.tail_cons] at hf; simp [hf]
    · simp
    · simp

private theorem famEnt_of {c : List (DTok P)} {s : List (List (List Step × DTok P))}
    (h : ∀ f ∈ s, ∀ e ∈ f, e.1.length ≤ 4 * c.length ∧ e.2 ∈ c) {F : List (List Step × DTok P)}
    (hF : F ∈ s ∨ F = []) : ∀ e ∈ F, e.1.length ≤ 4 * c.length ∧ e.2 ∈ c := by
  rcases hF with hF | rfl
  · exact h F hF
  · intro e he; simp at he

private theorem famPre_ent {c : List (DTok P)} (t : DTok P) {F : List (List Step × DTok P)} {ps : List Step}
    (hps : ps.length ≤ 4) (h : ∀ e ∈ F, e.1.length ≤ 4 * c.length ∧ e.2 ∈ c) :
    ∀ e ∈ famPre ps F, e.1.length ≤ 4 * (c ++ [t]).length ∧ e.2 ∈ c ++ [t] := by
  intro e he
  simp only [famPre, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨h1, h2⟩ := h e' he'
  simp only [List.length_append, List.length_cons, List.length_nil, List.mem_append]
  exact ⟨by omega, Or.inl h2⟩

private theorem famLen_pre (ps : List Step) (F : List (List Step × DTok P)) : (famPre ps F).length = F.length := by
  simp [famPre]

private theorem famInv_mk {c : List (DTok P)} {s : List (List (List Step × DTok P))} (t : DTok P)
    (nf : List (List Step × DTok P)) (rest : List (List (List Step × DTok P)))
    (h : CoFamInv c s) (hr : ∀ f ∈ rest, f ∈ s) (hcnt : nf.length + 1 + famCnt rest ≤ 2 * (c.length + 1))
    (hnf : ∀ e ∈ nf, e.1.length ≤ 4 * (c ++ [t]).length ∧ e.2 ∈ c ++ [t]) :
    CoFamInv (c ++ [t]) (nf :: rest) := by
  refine ⟨by simp only [famCnt, List.map_cons, List.sum_cons, List.length_append, List.length_cons,
    List.length_nil] at hcnt ⊢; omega, ?_⟩
  intro f hf e he
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hnf e he
  · obtain ⟨a, b⟩ := h.ent f (hr f hf) e he
    simp only [List.length_append, List.length_cons, List.length_nil, List.mem_append]
    exact ⟨by omega, Or.inl b⟩

private theorem famOld_ent {c : List (DTok P)} (t : DTok P) {F : List (List Step × DTok P)}
    (h : ∀ e ∈ F, e.1.length ≤ 4 * c.length ∧ e.2 ∈ c) :
    ∀ e ∈ F, e.1.length ≤ 4 * (c ++ [t]).length ∧ e.2 ∈ c ++ [t] := by
  intro e he
  obtain ⟨a, b⟩ := h e he
  simp only [List.length_append, List.length_cons, List.length_nil, List.mem_append]
  exact ⟨by omega, Or.inl b⟩

private theorem famTop_ent {c : List (DTok P)} (t : DTok P) :
    (([] : List Step), t).1.length ≤ 4 * (c ++ [t]).length ∧ (([] : List Step), t).2 ∈ c ++ [t] := by
  simp

set_option maxHeartbeats 1600000 in
/-- **One token keeps the invariant.** -/
theorem coFamInv_step {c : List (DTok P)} {s : List (List (List Step × DTok P))} (h : CoFamInv c s) (t : DTok P) :
    CoFamInv (c ++ [t]) (coFamStep s t) := by
  obtain ⟨h2, h1, hm1, hm2, hF, hG⟩ := famSplit s
  have eF := famEnt_of h.ent hF
  have eG := famEnt_of h.ent hG
  have hc := h.cnt
  have hself : ∀ f ∈ s, f ∈ s := fun f hf => hf
  simp only [coFamStep]
  split_ifs
  · exact famInv_mk t _ _ h hm1 (by simp only [List.length_cons]; omega)
      (List.forall_mem_cons.mpr ⟨famTop_ent t, famOld_ent t eF⟩)
  · exact famInv_mk t _ _ h hm2 (by simp only [List.length_cons, famLen_pre]; omega)
      (List.forall_mem_cons.mpr ⟨famTop_ent t, famPre_ent t (by simp) eG⟩)
  · exact famInv_mk t _ _ h hm2 (by simp only [List.length_cons, famLen_pre]; omega)
      (List.forall_mem_cons.mpr ⟨famTop_ent t, famPre_ent t (by simp) eG⟩)
  · exact famInv_mk t _ _ h hself (by simp only [List.length_cons, List.length_nil]; omega)
      (List.forall_mem_cons.mpr ⟨famTop_ent t, by simp⟩)
  · exact famInv_mk t _ _ h hm1 (by simp only [List.length_cons, famLen_pre]; omega)
      (List.forall_mem_cons.mpr ⟨famTop_ent t, famPre_ent t (by simp) eF⟩)
  · exact famInv_mk t _ _ h hm1 (by simp only [List.length_cons, famLen_pre]; omega)
      (List.forall_mem_cons.mpr ⟨famTop_ent t, famPre_ent t (by simp) eF⟩)
  · exact famInv_mk t _ _ h hself (by simp only [List.length_nil]; omega) (by simp)
  · exact famInv_mk t _ _ h hm2 (by simp only [List.length_append, famLen_pre]; omega)
      (List.forall_mem_append.mpr ⟨famPre_ent t (by simp) eF, famPre_ent t (by simp) eG⟩)
  · exact famInv_mk t _ _ h hm1 (by simp only [famLen_pre]; omega) (famPre_ent t (by simp) eF)
  · exact famInv_mk t _ _ h hself (by simp only [List.length_nil]; omega) (by simp)
  · exact famInv_mk t _ _ h hm2 (by simp only [List.length_nil]; omega) (by simp)
  · exact ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      fun f hf e he => famOld_ent t (h.ent f hf) e he⟩

/-- **The invariant after the tokens of a list.** -/
theorem coFamInv_foldl : ∀ (l c : List (DTok P)) (s : List (List (List Step × DTok P))), CoFamInv c s →
    CoFamInv (c ++ l) (l.foldl coFamStep s)
  | [], c, s, h => by simpa using h
  | t :: l, c, s, h => by
      have := coFamInv_foldl l (c ++ [t]) _ (coFamInv_step h t)
      simpa using this

/-- **Every stack of the fold is at most a cube of the size of its input.** -/
theorem coFamState_size_le (c L : List (DTok P)) (hc : ∃ r, L = c ++ r) :
    (famStateB P).size (c.foldl coFamStep []) ≤
      4000 * ((prodBitEncoding (famStateB P) (listBitEncoding (dtokBits P))).size ([], L) + 1) ^ 3 := by
  have hi := coFamInv_foldl c [] [] ⟨by simp [famCnt], by simp⟩
  simp only [List.nil_append] at hi
  obtain ⟨r, rfl⟩ := hc
  set N := (prodBitEncoding (famStateB P) (listBitEncoding (dtokBits P))).size ([], c ++ r) with hN
  have hLN : (listBitEncoding (dtokBits P)).size (c ++ r) ≤ N := by
    rw [hN, prodBitEncoding_size]; dsimp only; omega
  have hlen := lsize_ge_length (dtokBits P) (c ++ r)
  have hk : c.length ≤ N := by simp only [List.length_append] at hlen; omega
  have hE : ∀ f ∈ c.foldl coFamStep [], ∀ e ∈ f, (famEntB P).size e ≤ 60 * (N + 1) := by
    intro f hf e he
    obtain ⟨h1, h2⟩ := hi.ent f hf e he
    have hp := stepsBits_size_le e.1
    have ht := size_le_lsize_of_mem (dtokBits P) (c ++ r) e.2 (List.mem_append_left r h2)
    have hs := prodBitEncoding_size stepsBits (dtokBits P) e
    simp only [famEntB]
    rw [hs]
    omega
  have hF : ∀ f ∈ c.foldl coFamStep [], (famFrameB P).size f ≤ 2 * (2 * (N + 1) * (60 * (N + 1) + 1) + 1) := by
    intro f hf
    have hl := lsize_le_of_forall (famEntB P) _ f (hE f hf)
    have hn : f.length ≤ 2 * (N + 1) := by
      have : f.length + 1 ≤ famCnt (c.foldl coFamStep []) := by
        unfold famCnt; exact List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      have := hi.cnt; omega
    have hm := Nat.mul_le_mul_right (60 * (N + 1) + 1) hn
    simp only [famFrameB] at hl ⊢
    omega
  have hl := lsize_le_of_forall (famFrameB P) _ (c.foldl coFamStep []) hF
  have hn : (c.foldl coFamStep []).length ≤ 2 * (N + 1) := by
    have : ∀ s : List (List (List Step × DTok P)), s.length ≤ famCnt s := by
      intro s; induction s with
      | nil => simp
      | cons f s ih => simp only [famCnt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    have := this (c.foldl coFamStep []); have := hi.cnt; omega
  have hm := Nat.mul_le_mul_right (2 * (2 * (N + 1) * (60 * (N + 1) + 1) + 1) + 1) hn
  simp only [famStateB] at hl ⊢
  have h3 : 2 * (2 * (N + 1) * (2 * (2 * (N + 1) * (60 * (N + 1) + 1) + 1) + 1) + 1) ≤ 4000 * (N + 1) ^ 3 := by
    have : 1 ≤ N + 1 := by omega
    nlinarith [this]
  omega

/-! ## The programs -/

/-- **The fold of the tokens on the stack of the discs of the family, as a program.** -/
def coFamFoldP : Program (List (DTok P)) (List (List (List Step × DTok P))) (dtoksBits P) (famStateB P) :=
  (boundedFold (famStateB P) (dtokBits P) coFamStepP [] 4000 3).comp ((constant _ _ []).fanout (Program.identity _))

theorem coFamFoldP_run (L : List (DTok P)) : coFamFoldP.run L = L.foldl coFamStep [] := by
  have hfun : (fun s t => (coFamStepP (P := P)).run (s, t)) = coFamStep := funext fun s => funext fun t => coFamStepP_run s t
  simp only [coFamFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · rw [hfun]
  intro consumed remaining h
  unfold stateAfter
  rw [hfun]
  exact coFamState_size_le consumed L ⟨remaining, h⟩

section Progs

variable {I : Type} {eI : BitEncoding I} (toksP : Program I (List (DTok P)) eI (dtoksBits P))

/-- **The discs of the family of the disc of the tokens at their positions, as a program.** -/
def coFamP : Program I (List (List Step × DTok P)) eI (famFrameB P) :=
  getDP (natProgram 0) (coFamFoldP.comp (SymPlGH.Record.Direct.CoreProg.revProgram toksP)) []

theorem coFamP_run (Cat : PlusCatalogue P) (ws : SymPlGH.Record.Direct.WordProgram) (d : SDisc P) (x : I)
    (ht : toksP.run x = Disc.stoks Cat ws d) : (coFamP toksP).run x = famToks Cat ws d.family := by
  rw [coFamP, getDP_run, natProgram_run, Program.comp_run, SymPlGH.Record.Direct.CoreProg.revProgram_run,
    coFamFoldP_run, ht, coFam_disc]
  rfl

/-- The first token of the entry at a position of a list of entries. -/
def famLook (q : List Step) (l : List (List Step × DTok P)) : DTok P :=
  ((l.find? fun e => decide (e.1 = q)).map Prod.snd).getD dtokNil

variable (qP : Program I (List Step) eI stepsBits)

/-- **The first token of the disc of the family at a position, as a program.** -/
def coTokAtP : Program I (DTok P) eI (dtokBits P) :=
  let filt := filterWithProgram (coFamP toksP)
    (coPathEqP ((projectFirst stepsBits _).comp (entProgram (eI := eI) (famEntB P))) (inProgram qP))
  (projectSecond stepsBits _).comp (getDP (natProgram 0) filt ([], dtokNil))

theorem coTokAtP_run (x : I) : (coTokAtP toksP qP).run x = famLook (qP.run x) ((coFamP toksP).run x) := by
  simp only [coTokAtP, Program.comp_run, projectSecond_run, getDP_run, natProgram_run, filterWithProgram_run,
    coPathEqP_run, projectFirst_run, entProgram_run, inProgram_run, famLook]
  have key : ∀ m : List (List Step × DTok P), (m.getD 0 ([], dtokNil)).2 = (m.head?.map Prod.snd).getD dtokNil := by
    intro m; cases m <;> rfl
  rw [← List.head?_filter]
  exact key _

end Progs

/-- **The first token at the position of a disc of the family is its first token**, where the positions of the family
are distinct. -/
theorem famLook_family (Cat : PlusCatalogue P) (ws : SymPlGH.Record.Direct.WordProgram) {d : SDisc P}
    (hn : (d.family.map Prod.snd).Nodup) {e : SDisc P × List Step} (he : e ∈ d.family) :
    famLook e.2 (famToks Cat ws d.family) = (Disc.stoks Cat ws e.1).headD dtokNil := by
  unfold famLook famToks
  rw [List.find?_map]
  have : (d.family.find? ((fun x => decide (x.1 = e.2)) ∘ fun e => (e.2, (Disc.stoks Cat ws e.1).headD dtokNil))) =
      some e := by
    have h2 := find_pos_of_nodup hn he
    simpa [Function.comp_def] using h2
  rw [this]
  rfl

end SymPlGH.Paper.Section14Record
