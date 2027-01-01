module

public import SymPlGH.Paper.Section14PlusLegWalk
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTreeProgram
public import SymPlGH.Paper.Section14PlusWrapLeafTableProgram
public import SymPlGH.Paper.Section14PlusExpCoordsP
public import SymPlGH.Paper.Section14PlusDiscLiftTagsP

/-!
# The walk of a position on the tokens, as a program (proof of Lemma 14.36)

One step of the walk is a program (`legStepP`, `legStepP_run`), and the walk of a position is a capped fold of it over
the steps (`legWalkP`, `legWalkP_run`): along the walk the tokens are a suffix of the given tokens, the level is the
number of steps read, and every index map read carries a string of a token and a number at most the level or a length
of a token, so every state stays within a polynomial of the input (`LegInv`, `legInv_foldl`, `legState_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run isNatProgram
  isNatProgram_run appP appP_run singleProgram singleProgram_run boundedFold boundedFold_run)

variable {P : PlusData}

/-! ## Encodings -/

/-- An index map read off the tokens. -/
abbrev legRawB : BitEncoding LegRawD := prodBitEncoding NB (prodBitEncoding swBits NB)

/-- A state of the walk. -/
abbrev legStateB (P : PlusData) : BitEncoding (LegWState P) :=
  prodBitEncoding (dtoksBits P) (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding legRawB)))

theorem legHead_eq (l : List (DTok P)) : l.head?.getD legDtok = l.getD 0 legDtok := by
  cases l <;> rfl

/-! ## The step -/

section Step

variable {I : Type} {eI : BitEncoding I} (ts : Program I (List (DTok P)) eI (dtoksBits P))

/-- The normalisation of the tokens, as a program. -/
def legNormP : Program I (List (DTok P)) eI (dtoksBits P) :=
  ifProgram (isNatProgram ((projectFirst NB _).comp (getDP (natProgram 0) ts legDtok)) 0) (dropP (natProgram 1) ts) ts

theorem legNormP_run (x : I) : (legNormP ts).run x = legNorm (ts.run x) := by
  simp only [legNormP, legNorm, ifProgram_run, SymPlGH.Paper.Section14Composite.ecTag_true, Program.comp_run, projectFirst_run, getDP_run,
    natProgram_run, dropP_run, legHead_eq]

end Step

/-- **One step of the walk**, as a program. -/
def legStepP : Program (LegWState P × Step) (LegWState P) (prodBitEncoding (legStateB P) stepBits) (legStateB P) :=
  let st := projectFirst (legStateB P) stepBits
  let s := projectSecond (legStateB P) stepBits
  let ts := (projectFirst (dtoksBits P) _).comp st
  let c := (projectFirst NB _).comp ((projectSecond (dtoksBits P) _).comp st)
  let pend := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond (dtoksBits P) _).comp st))
  let pds := (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond (dtoksBits P) _).comp st))
  let t := getDP (natProgram 0) ts legDtok
  let tag := (projectFirst NB _).comp t
  let strs := (projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp t)
  let rest := dropP (natProgram 1) ts
  let skip := legNormP ((projectSecond (dtoksBits P) (dtoksBits P)).comp (takeDTreesP rest))
  let c1 := addP c (natProgram 1)
  let st0 := fun (ts' : Program _ (List (DTok P)) _ (dtoksBits P)) (k : ℕ)
      (ds' : Program _ (List LegRawD) _ (listBitEncoding legRawB)) => ts'.fanout (c1.fanout ((natProgram k).fanout ds'))
  let fr := (projectSecond (listBitEncoding (compressBits (S := P.R.signature))) NB).comp
    ((projectSecond (optionBitEncoding (spieceBits P)) _).comp
      ((projectSecond (listBitEncoding swBits) _).comp ((projectSecond NB _).comp (getDP (natProgram 0) rest legDtok))))
  let raw := fun (k : ℕ) (w : Program _ (List SItem) _ swBits) (n : Program _ ℕ _ NB) =>
    appP pds (singleProgram ((natProgram k).fanout (w.fanout n)))
  ifProgram (isNatProgram pend 0)
    (ifProgram (isNatProgram tag 1) (st0 skip 0 pds)
    (ifProgram (isNatProgram tag 7)
      (ifProgram (isNatProgram (stepCodeP.comp s) 2) (st0 (legNormP rest) 0 pds)
        (st0 skip 0 (raw 1 (constant _ swBits []) fr)))
    (ifProgram (isNatProgram tag 8) (st0 (legNormP rest) 0 (raw 0 (getDP (natProgram 0) strs []) (natProgram 0)))
    (ifProgram (isNatProgram tag 2) (st0 skip 3 (raw 0 (getDP (natProgram 1) strs []) (natProgram 0)))
    (ifProgram (isNatProgram tag 4) (st0 (legNormP rest) 0 (raw 2 (getDP (natProgram 1) strs []) c))
    (ifProgram (isNatProgram tag 5) (st0 (legNormP rest) 1 pds)
      (st0 (constant _ (dtoksBits P) []) 0 pds)))))))
    (ts.fanout (c1.fanout ((subP pend (natProgram 1)).fanout pds)))

theorem stepCode_eq_two (s : Step) : stepCode s = 2 ↔ s = Step.tens_l := by
  cases s <;> simp [stepCode]

theorem legStepP_run (st : LegWState P) (s : Step) : legStepP.run (st, s) = legStep st s := by
  obtain ⟨ts, c, pend, pds⟩ := st
  simp only [legStepP, legStep, ifProgram_run, SymPlGH.Paper.Section14Composite.ecTag_true, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, natProgram_run, dropP_run, legNormP_run, takeDTreesP_run, addP_run, subP_run,
    appP_run, singleProgram_run, constant_run, stepCodeP_run, stepCode_eq_two, legHead_eq]
  by_cases hp : pend = 0
  · simp only [hp, ne_eq, not_true_eq_false, ite_false, ite_true]
  · simp only [hp, ne_eq, not_false_eq_true, ite_true, ite_false]

/-! ## The size of the states -/

section Size

/-- **The invariant of the walk** after `k` steps from the tokens `init`: the tokens are a suffix of `init`, the level is
`k`, at most three steps are pending, at most `k` index maps are read, each with a tag at most two, a string of at most
the size of `init`, and a number of at most the size of `init` and `k`. -/
def LegInv (init : List (DTok P)) (k : ℕ) (st : LegWState P) : Prop :=
  (∃ n, st.1 = init.drop n) ∧ st.2.1 = k ∧ st.2.2.1 ≤ 3 ∧ st.2.2.2.length ≤ k ∧
    ∀ r ∈ st.2.2.2, r.1 ≤ 2 ∧ swBits.size r.2.1 ≤ (dtoksBits P).size init ∧
      natBitEncoding.size r.2.2 ≤ (dtoksBits P).size init + k

theorem lsize_two_le {α : Type} (e : BitEncoding α) (l : List α) : 2 ≤ (listBitEncoding e).size l := by
  induction l with
  | nil => rw [lsize_nil]
  | cons x l ih => rw [listBitEncoding_size_cons']; omega

theorem legNbs (m : ℕ) : NB.size m = natBitEncoding.size m := rfl

theorem legStrs_size (t : DTok P) (i : ℕ) : swBits.size (t.2.1.getD i []) ≤ (dtokBits P).size t := by
  have h1 : (listBitEncoding swBits).size t.2.1 ≤ (dtokBits P).size t := by
    obtain ⟨a, b, c⟩ := t
    simp only [prodBitEncoding_size]
    omega
  by_cases hi : i < t.2.1.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (size_le_lsize_of_mem _ _ _ (List.getElem_mem hi)).trans h1
  · rw [List.getD_eq_default _ _ (by omega)]
    have := lsize_two_le swBits t.2.1
    have h0 : swBits.size ([] : List SItem) = 2 := lsize_nil _
    omega

theorem legFront_size (t : DTok P) : natBitEncoding.size t.2.2.2.2 ≤ (dtokBits P).size t := by
  obtain ⟨a, b, c, d, f⟩ := t
  simp only [prodBitEncoding_size, legNbs]
  try omega

theorem legHeadStrs_size (init : List (DTok P)) (n i : ℕ) :
    swBits.size (((init.drop n).head?.getD legDtok).2.1.getD i []) ≤ (dtoksBits P).size init := by
  rcases h : (init.drop n).head? with _ | t
  · have h2 := lsize_two_le (dtokBits P) init
    have e : ((legDtok : DTok P).2.1.getD i []) = [] := by simp [legDtok]
    simp only [Option.getD_none]
    rw [e, lsize_nil]
    exact h2
  · have hm : t ∈ init := List.mem_of_mem_drop (List.mem_of_mem_head? h)
    exact (legStrs_size t i).trans (size_le_lsize_of_mem _ init t hm)

theorem legHeadFront_size (init : List (DTok P)) (n : ℕ) :
    natBitEncoding.size ((init.drop n).head?.getD legDtok).2.2.2.2 ≤ (dtoksBits P).size init := by
  rcases h : (init.drop n).head? with _ | t
  · simp [natBitEncoding_size_eq_natSize]
  · have hm : t ∈ init := List.mem_of_mem_drop (List.mem_of_mem_head? h)
    exact (legFront_size t).trans (size_le_lsize_of_mem _ init t hm)

theorem takeDTrees_snd_drop (l : List (DTok P)) : ∃ m, (takeDTrees l).2 = l.drop m := ⟨_, rfl⟩

theorem legNorm_drop (init : List (DTok P)) (n : ℕ) : ∃ m, legNorm (init.drop n) = init.drop m := by
  unfold legNorm
  split_ifs
  · exact ⟨n + 1, by simp [List.drop_drop, Nat.add_comm]⟩
  · exact ⟨n, rfl⟩

/-- **One step keeps the invariant.** -/
theorem legInv_step {init : List (DTok P)} {k : ℕ} {st : LegWState P} (h : LegInv init k st) (s : Step) :
    LegInv init (k + 1) (legStep st s) := by
  obtain ⟨ts, c, pend, pds⟩ := st
  obtain ⟨⟨n, hn⟩, hc, hp, hl, hr⟩ := h
  simp only at hn hc hp hl hr
  subst hn
  subst hc
  have hS : 2 ≤ (dtoksBits P).size init := lsize_two_le _ init
  have hdrop1 : ∃ m', legNorm ((takeDTrees ((init.drop n).drop 1)).2) = init.drop m' := by
    obtain ⟨m, hm⟩ := takeDTrees_snd_drop ((init.drop n).drop 1)
    rw [hm, List.drop_drop, List.drop_drop]
    exact legNorm_drop init _
  have hdrop2 : ∃ m', legNorm ((init.drop n).drop 1) = init.drop m' := by
    rw [List.drop_drop]; exact legNorm_drop init _
  have hold : ∀ r ∈ pds, r.1 ≤ 2 ∧ swBits.size r.2.1 ≤ (dtoksBits P).size init ∧
      natBitEncoding.size r.2.2 ≤ (dtoksBits P).size init + (c + 1) := fun r hr' => by
    obtain ⟨a, b, c⟩ := hr r hr'; exact ⟨a, b, by omega⟩
  have hk : natBitEncoding.size c ≤ (dtoksBits P).size init + (c + 1) := by
    have := lp_natSize_le c; omega
  have hT := legHeadStrs_size init n
  have hT1 := legHeadFront_size init (n + 1)
  rw [← List.drop_drop] at hT1
  have hnew : ∀ (tag : ℕ) (w : List SItem) (m : ℕ), tag ≤ 2 → swBits.size w ≤ (dtoksBits P).size init →
      natBitEncoding.size m ≤ (dtoksBits P).size init + (c + 1) →
      ∀ r ∈ pds ++ [(tag, w, m)], r.1 ≤ 2 ∧ swBits.size r.2.1 ≤ (dtoksBits P).size init ∧
        natBitEncoding.size r.2.2 ≤ (dtoksBits P).size init + (c + 1) := by
    intro tag w m h1 h2 h3 r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact hold r hr'
    · rw [List.mem_singleton] at hr'; subst hr'; exact ⟨h1, h2, h3⟩
  unfold legStep
  simp only
  split_ifs
  · exact ⟨⟨n, rfl⟩, rfl, by (try dsimp only); omega, by (try dsimp only); omega, hold⟩
  · exact ⟨hdrop1, rfl, by (try dsimp only); omega, by (try dsimp only); omega, hold⟩
  · exact ⟨hdrop2, rfl, by (try dsimp only); omega, by (try dsimp only); omega, hold⟩
  · refine ⟨hdrop1, rfl, by (try dsimp only); omega, by (try dsimp only); simp; omega, hnew 1 [] _ (by (try dsimp only); omega) (by rw [lsize_nil]; exact hS) ?_⟩
    omega
  · exact ⟨hdrop2, rfl, by (try dsimp only); omega, by (try dsimp only); simp; omega,
      hnew 0 _ 0 (by (try dsimp only); omega) (hT _) (by simp [natBitEncoding_size_eq_natSize])⟩
  · exact ⟨hdrop1, rfl, by (try dsimp only); omega, by (try dsimp only); simp; omega,
      hnew 0 _ 0 (by (try dsimp only); omega) (hT _) (by simp [natBitEncoding_size_eq_natSize])⟩
  · exact ⟨hdrop2, rfl, by (try dsimp only); omega, by (try dsimp only); simp; omega, hnew 2 _ c (by (try dsimp only); omega) (hT _) hk⟩
  · exact ⟨hdrop2, rfl, by (try dsimp only); omega, by (try dsimp only); omega, hold⟩
  · exact ⟨⟨init.length, by simp⟩, rfl, by (try dsimp only); omega, by (try dsimp only); omega, hold⟩

theorem legInv_foldl {init : List (DTok P)} : ∀ (p : List Step) {k : ℕ} {st : LegWState P}, LegInv init k st →
    LegInv init (k + p.length) (p.foldl legStep st)
  | [], _, _, h => by simpa using h
  | s :: p, k, st, h => by
      have := legInv_foldl p (legInv_step h s)
      simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1] using this

/-- **The size of a state under the invariant.** -/
theorem legState_size_le {init : List (DTok P)} {k : ℕ} {st : LegWState P} (h : LegInv init k st) :
    (legStateB P).size st ≤ 2 * (dtoksBits P).size init + 2 * k + 12 +
      2 * (k * (2 * (dtoksBits P).size init + (dtoksBits P).size init + k + 7 + 1) + 1) := by
  obtain ⟨ts, c, pend, pds⟩ := st
  obtain ⟨⟨n, hn⟩, hc, hp, hl, hr⟩ := h
  simp only at hn hc hp hl hr
  have h1 : (dtoksBits P).size ts ≤ (dtoksBits P).size init := by rw [hn]; exact lsize_drop_le _ _ _
  have h2 : natBitEncoding.size c ≤ k := by rw [hc]; exact lp_natSize_le k
  have h3 : natBitEncoding.size pend ≤ 3 := (lp_natSize_le _).trans hp
  have h4 := lsize_le_of_forall legRawB (2 * (dtoksBits P).size init + (dtoksBits P).size init + k + 7) pds
    (fun r hr' => by
      obtain ⟨a, b, c⟩ := hr r hr'
      have ha : natBitEncoding.size r.1 ≤ 2 := (lp_natSize_le _).trans a
      simp only [legRawB, prodBitEncoding_size, legNbs]
      omega)
  have h5 := Nat.mul_le_mul_right (2 * (dtoksBits P).size init + (dtoksBits P).size init + k + 7 + 1) hl
  simp only [legStateB, prodBitEncoding_size, legNbs]
  omega

end Size

/-! ## The walk -/

section Walk

variable {I : Type} {eI : BitEncoding I} (toksP : Program I (List (DTok P)) eI (dtoksBits P))
  (pathP : Program I (List Step) eI stepsBits)

theorem legWalk_bound (st₀ : LegWState P) (h₀ : LegInv st₀.1 0 st₀) (path consumed remaining : List Step)
    (hs : path = consumed ++ remaining) :
    (legStateB P).size (consumed.foldl legStep st₀) ≤
      100 * ((prodBitEncoding (legStateB P) stepsBits).size (st₀, path) + 1) ^ 3 := by
  have h := legState_size_le (legInv_foldl consumed h₀)
  rw [Nat.zero_add] at h
  have hc : stepsBits.size consumed ≤ stepsBits.size path := by
    rw [hs]; exact listBitEncoding_size_append_le _ _ _
  have hN : consumed.length ≤ stepsBits.size consumed := length_le_lsize stepBits consumed
  have hS : (dtoksBits P).size st₀.1 ≤ (prodBitEncoding (legStateB P) stepsBits).size (st₀, path) := by
    obtain ⟨a, b⟩ := st₀
    simp only [legStateB, prodBitEncoding_size]
    omega
  have hP : stepsBits.size path ≤ (prodBitEncoding (legStateB P) stepsBits).size (st₀, path) := by
    rw [prodBitEncoding_size]; dsimp only; omega
  generalize (prodBitEncoding (legStateB P) stepsBits).size (st₀, path) = s at hS hP ⊢
  generalize (dtoksBits P).size st₀.1 = S at h hS
  generalize consumed.length = k at h hN
  have hk : k ≤ s := by omega
  have m1 : k * (2 * S + S + k + 7 + 1) ≤ s * (4 * s + 8) := Nat.mul_le_mul hk (by omega)
  have k3 : 2 * S + 2 * k + 12 + 2 * (s * (4 * s + 8) + 1) ≤ 100 * (s + 1) ^ 3 := by
    nlinarith [Nat.zero_le s]
  omega

/-- **The walk of a position on the tokens**, as a program: the capped fold of the step over the steps. -/
def legWalkP : Program I (LegWState P) eI (legStateB P) :=
  (boundedFold (legStateB P) stepBits legStepP ([], 0, 0, []) 100 3).comp
    (((legNormP toksP).fanout (constant eI _ ((0, 0, []) : ℕ × ℕ × List LegRawD))).fanout pathP)

theorem legWalkP_run (x : I) :
    (legWalkP toksP pathP).run x = legWalk (pathP.run x) (legNorm (toksP.run x), 0, 0, []) := by
  have hfun : (fun st s => legStepP.run (st, s)) = (legStep (P := P)) :=
    funext fun st => funext fun s => legStepP_run st s
  simp only [legWalkP, Program.comp_run, Program.fanout_run, constant_run, legNormP_run]
  rw [boundedFold_run]
  · rw [hfun]; rfl
  · intro consumed remaining hs
    unfold stateAfter
    rw [hfun]
    exact legWalk_bound (legNorm (toksP.run x), 0, 0, []) ⟨⟨0, rfl⟩, rfl, by simp, by simp, by simp⟩ _ consumed
      remaining hs

end Walk

end SymPlGH.Paper.Section14Record
