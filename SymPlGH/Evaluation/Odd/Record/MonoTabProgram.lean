module

public import SymPlGH.Evaluation.Odd.Record.TransferCodes
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# The table of the monomial codes of the flagged members as a program

Lemma 15.24 (every flagged member is a projected generalized monomial, decoded from the flags).

The table of the codes of the monomials of the flagged members of every level (`monoTab`) is a fold over the flags of
the levels (`monoStepZ`, carrying the codes of the unit monomial, `foldl_monoStepZ`). As a program (`monoStepZP`) its
capped fold computes its cap from the encoded size of the input by a fixed polynomial (`monoTabProgram`, `monoTabProgram_run`):
after `k` levels the codes have length at most `k` and entries at most `d` (`MonoInv`, `monoStates_inv`), there are as
many of them as the flags of the level (`monoStates_len`), and so every state fits the cap (`monoState_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg
open scoped BigOperators

namespace CChain

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "BB" => boolBitEncoding

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

/-! ## The fold -/

/-- **One level of the table of the monomial codes**, carrying the codes `z` of the unit monomial. -/
def monoStepZ (st : List ℕ × List (List ℕ)) (σ : List ℕ) : List ℕ × List (List ℕ) :=
  (0 :: st.1, (List.range σ.length).map fun c =>
    if σ.getD c 0 = 0 then 0 :: st.1 else st.2.getD ((σ.getD c 0 - 1) / d) [] ++ [(σ.getD c 0 - 1) % d + 1])

/-- Folding the monomial step over the first `N` signatures gives `N` zeros and the monomial table
of length `N`. -/
theorem foldl_monoStepZ {K : Type} (hist : List (Entry K)) :
    ∀ N, ((List.range N).map (sigAt hist)).foldl (monoStepZ d) ([], [[]]) = (List.replicate N 0, monoTab d hist N)
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_monoStepZ hist N]
    rfl

/-- **One level of the table of the monomial codes** as a program. -/
def monoStepZP : Program ((List ℕ × List (List ℕ)) × List ℕ) (List ℕ × List (List ℕ))
    (prodBitEncoding (prodBitEncoding NL NLL) NL) (prodBitEncoding NL NLL) :=
  let E0 := prodBitEncoding (prodBitEncoding NL NLL) NL
  let E1 := prodBitEncoding NB E0
  let z0 : Program _ (List ℕ) E0 NL := (projectFirst NL NLL).comp (projectFirst (prodBitEncoding NL NLL) NL)
  let t0 : Program _ (List (List ℕ)) E0 NLL := (projectSecond NL NLL).comp (projectFirst (prodBitEncoding NL NLL) NL)
  let σ0 : Program _ (List ℕ) E0 NL := projectSecond (prodBitEncoding NL NLL) NL
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  let s1 : Program _ ℕ E1 NB := (getAt NB 0).comp ((projectFirst NB E0).fanout (σ0.comp x1))
  let q1 : Program _ (ℕ × ℕ) E1 (prodBitEncoding NB NB) := naturalDivMod.comp ((subtract.comp (s1.fanout (constant E1 NB 1))).fanout
    (constant E1 NB d))
  let unit1 : Program _ (List ℕ) E1 NL := (consFramedList NB).comp ((constant E1 NB 0).fanout (z0.comp x1))
  let par1 : Program _ (List ℕ) E1 NL := (getAt NL []).comp (((projectFirst NB NB).comp q1).fanout (t0.comp x1))
  let last1 : Program _ ℕ E1 NB := add.comp (((projectSecond NB NB).comp q1).fanout (constant E1 NB 1))
  let mem1 : Program _ (List ℕ) E1 NL :=
    (appendFramedList NB).comp ((par1.fanout ((singletonFramedList NB).comp last1)))
  let entry1 : Program _ (List ℕ) E1 NL :=
    (selectByBool NL).comp ((equal.comp (s1.fanout (constant E1 NB 0))).fanout (unit1.fanout mem1))
  ((consFramedList NB).comp ((constant E0 NB 0).fanout z0)).fanout (mapOver ((rangeLen NB).comp σ0) entry1)

/-- Running `monoStepZP` performs one monomial step. -/
theorem monoStepZP_run (z : List ℕ) (tab : List (List ℕ)) (σ : List ℕ) :
    (monoStepZP d).run ((z, tab), σ) = monoStepZ d (z, tab) σ := by
  simp only [monoStepZP, monoStepZ, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, consFramedList_run, mapOver_run, rangeLen_run, selectFramedListGetD_run, equal_run,
    selectByBool_run, appendFramedList_run, singletonFramedList_run, add_run, naturalDivMod_run, subtract_run]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [← List.getD_eq_getElem?_getD]
  by_cases h0 : σ.getD c 0 = 0
  · simp only [h0]
    rfl
  · simp

/-- The encoding of the states of the fold. -/
abbrev monoBits : BitEncoding (List ℕ × List (List ℕ)) := prodBitEncoding NL NLL

/-- **The capped fold of the levels of the table of the monomial codes.** -/
def monoFoldProgram : Program ((ℕ × (List ℕ × List (List ℕ))) × List (List ℕ)) (ℕ × (List ℕ × List (List ℕ)))
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding monoBits) NL) (cappedThreadStateEncoding monoBits) :=
  cappedThreadFold monoBits NL (monoStepZP d) ([], [])

/-- Running `monoFoldProgram` with a cap bounding all intermediate state sizes folds the monomial step
over the list. -/
theorem monoFoldProgram_run (cap : ℕ) (st₀ : List ℕ × List (List ℕ)) (σs : List (List ℕ))
    (hcap : ∀ m ≤ σs.length, monoBits.size ((σs.take m).foldl (monoStepZ d) st₀) ≤ cap) :
    (monoFoldProgram d).run ((cap, st₀), σs) = (cap, σs.foldl (monoStepZ d) st₀) := by
  have hstep : (fun state entry => (monoStepZP d).run (state, entry)) = monoStepZ d := by
    funext st σ
    exact monoStepZP_run d st.1 st.2 σ
  rw [monoFoldProgram, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ fun consumed remaining h => by
    have hc : consumed = σs.take consumed.length := by rw [h, List.take_left]
    have := hcap consumed.length (by rw [h, List.length_append]; omega)
    rw [← hc] at this
    unfold TM2ThreadedListFold.stateAfter
    rw [hstep]
    exact this]
  unfold TM2ThreadedListFold.foldWords
  rw [hstep]

/-! ## The sizes of the states -/

/-- The invariant of the states after `k` levels: the unit codes of length `k`, codes of length at most `k` with
entries at most `d`. -/
def MonoInv (k : ℕ) (st : List ℕ × List (List ℕ)) : Prop :=
  st.1 = List.replicate k 0 ∧ ∀ l ∈ st.2, l.length ≤ k ∧ ∀ x ∈ l, x ≤ d

/-- The monomial step preserves the monomial invariant, raising its level by one. -/
theorem monoStepZ_inv (hd : 0 < d) {k : ℕ} {st : List ℕ × List (List ℕ)} (h : MonoInv d k st) (σ : List ℕ) :
    MonoInv d (k + 1) (monoStepZ d st σ) := by
  obtain ⟨hz, hl⟩ := h
  refine ⟨by rw [monoStepZ, hz]; rfl, fun l hlm => ?_⟩
  simp only [monoStepZ, List.mem_map, List.mem_range] at hlm
  obtain ⟨c, -, rfl⟩ := hlm
  split_ifs
  · refine ⟨by rw [hz]; simp, fun x hx => ?_⟩
    rw [hz] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.zero_le _
    · rw [(List.mem_replicate.mp hx).2]
      exact Nat.zero_le _
  · have hpar : (st.2.getD ((σ.getD c 0 - 1) / d) []).length ≤ k ∧
        ∀ x ∈ st.2.getD ((σ.getD c 0 - 1) / d) [], x ≤ d := by
      by_cases hi : (σ.getD c 0 - 1) / d < st.2.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hl _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
        simp
    refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hpar.2 x hx
    · rw [List.mem_singleton] at hx
      rw [hx]
      have := Nat.mod_lt (σ.getD c 0 - 1) hd
      omega

/-- The cap of the fold of the table of the monomial codes, for at most `n` members on at most `k` levels. -/
def monoCap (k n : ℕ) : ℕ :=
  2 * (2 * (k * (0 + 1) + 1)) + 1 + 2 * (n * (2 * (k * (Nat.size d + 1) + 1) + 1) + 1)

/-- A state satisfying the monomial invariant at level `k` with at most `n` rows has size at most
`monoCap d k n`. -/
theorem monoState_size_le {k n : ℕ} {st : List ℕ × List (List ℕ)} (h : MonoInv d k st) (hn : st.2.length ≤ n) :
    monoBits.size st ≤ monoCap d k n := by
  obtain ⟨hz, hl⟩ := h
  have h1 : (listBitEncoding natBitEncoding).size st.1 ≤ 2 * (k * (0 + 1) + 1) := by
    rw [hz]
    refine (listBitEncoding_size_le _ _ 0 fun x hx => ?_).trans (by simp)
    rw [(List.mem_replicate.mp hx).2]
    rfl
  have h2 : (listBitEncoding (listBitEncoding natBitEncoding)).size st.2 ≤ 2 * (n * (2 * (k * (Nat.size d + 1) + 1) + 1) + 1) := by
    refine (listBitEncoding_size_le _ _ (2 * (k * (Nat.size d + 1) + 1)) fun l hlm => ?_).trans ?_
    · refine (listBitEncoding_size_le _ _ (Nat.size d) fun x hx => ?_).trans ?_
      · rw [natBitEncoding_size_eq_natSize]
        exact Nat.size_le_size ((hl l hlm).2 x hx)
      · have := Nat.mul_le_mul_right (Nat.size d + 1) (hl l hlm).1
        omega
    · have := Nat.mul_le_mul_right (2 * (k * (Nat.size d + 1) + 1) + 1) hn
      omega
  simp only [monoBits, prodBitEncoding_size, monoCap]
  omega

/-- The monomial cap is monotone in both arguments. -/
theorem monoCap_mono {k k' n n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') : monoCap d k n ≤ monoCap d k' n' := by
  unfold monoCap
  gcongr

/-- Every prefix fold of the monomial step from the initial state satisfies the monomial invariant
at its length. -/
theorem monoStates_inv (hd : 0 < d) (σs : List (List ℕ)) :
    ∀ m ≤ σs.length, MonoInv d m ((σs.take m).foldl (monoStepZ d) ([], [[]]))
  | 0, _ => ⟨rfl, fun l hl => by simp at hl; simp [hl]⟩
  | m + 1, hm => by
    have hlt : m < σs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact monoStepZ_inv d hd (monoStates_inv hd σs m (by omega)) _

/-- When every signature has length at most `B ≥ 1`, every prefix fold has at most `B` rows. -/
theorem monoStates_len (σs : List (List ℕ)) {B : ℕ} (hB : 1 ≤ B) (hσ : ∀ σ ∈ σs, σ.length ≤ B) :
    ∀ m ≤ σs.length, ((σs.take m).foldl (monoStepZ d) ([], [[]])).2.length ≤ B
  | 0, _ => by simpa using hB
  | m + 1, hm => by
    have hlt : m < σs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    simp only [monoStepZ, List.length_map, List.length_range]
    exact hσ _ (List.getElem_mem hlt)

/-! ## The program -/

local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-- The encoding of a pair of records. -/
abbrev recPairBits : BitEncoding (List (Entry P.K) × List (Entry P.K)) :=
  prodBitEncoding (listBitEncoding (recEntryBits P)) (listBitEncoding (recEntryBits P))

/-- **The polynomial of the cap of the table of the monomial codes** in the encoded size of the input. -/
def monoCapPoly : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let c := fun n : ℕ => (Polynomial.C n : Polynomial ℕ)
  c 2 * (c 2 * (X * (c 0 + c 1) + c 1)) + c 1 + c 2 * ((X + c 1) * (c 2 * (X * (c (Nat.size d) + c 1) + c 1) + c 1) +
    c 1)

/-- The polynomial `monoCapPoly d` at `s` is the monomial cap `monoCap d s (s + 1)`. -/
theorem monoCapPoly_eval (s : ℕ) : (monoCapPoly d).eval s = monoCap d s (s + 1) := by
  simp only [monoCapPoly, monoCap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- The flags of the levels of the old record, one for each level of the new record. -/
def monoEntriesProgram : Program (List (Entry P.K) × List (Entry P.K)) (List (List ℕ)) (recPairBits P) NLL :=
  let E0 := recPairBits P
  mapOver ((rangeLen (recEntryBits P)).comp (projectSecond (listBitEncoding (recEntryBits P))
      (listBitEncoding (recEntryBits P))))
    ((projectFirst NL KLL).comp ((getAt (recEntryBits P) ([], [])).comp ((projectFirst NB E0).fanout
      ((projectFirst (listBitEncoding (recEntryBits P)) (listBitEncoding (recEntryBits P))).comp
        (projectSecond NB E0)))))

/-- Running `monoEntriesProgram` gives the signatures of the history at every position. -/
theorem monoEntriesProgram_run (hist' hist'' : List (Entry P.K)) :
    (monoEntriesProgram P).run (hist', hist'') = (List.range hist''.length).map (sigAt hist') := by
  simp only [monoEntriesProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    rangeLen_run, selectFramedListGetD_run]
  refine List.map_congr_left fun k _ => ?_
  rw [sigAt, List.getD_eq_getElem?_getD]

/-- The input of the capped fold of the table: the cap from the encoded size, the start state, the flags. -/
def monoInProgram : Program (List (Entry P.K) × List (Entry P.K)) ((ℕ × (List ℕ × List (List ℕ))) × List (List ℕ))
    (recPairBits P) (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding monoBits) NL) :=
  (((fixedNaturalPolynomialEval (monoCapPoly d)).comp ((framedListLengthUnary boolBitEncoding).comp
    (frameBoolList.comp (encodeAsBits (recPairBits P))))).fanout
      (constant (recPairBits P) monoBits ([], [[]]))).fanout (monoEntriesProgram P)

/-- Running `monoInProgram` gives the cap, the initial state and the list of signatures. -/
theorem monoInProgram_run (hist' hist'' : List (Entry P.K)) :
    (monoInProgram P d).run (hist', hist'') = (((monoCapPoly d).eval ((recPairBits P).size (hist', hist'')), ([], [[]])),
      (List.range hist''.length).map (sigAt hist')) := by
  simp only [monoInProgram, Program.fanout_run, Program.comp_run, fixedNaturalPolynomialEval_run, framedListLengthUnary_run,
    frameBoolList_run, encodeAsBits_run, constant_run, monoEntriesProgram_run]
  rfl

/-- The capped fold of the table of the monomial codes on its input. -/
def monoCoreProgram : Program (List (Entry P.K) × List (Entry P.K)) (ℕ × (List ℕ × List (List ℕ))) (recPairBits P)
    (prodBitEncoding unaryNatBitEncoding monoBits) :=
  (monoFoldProgram d).comp (monoInProgram P d)

/-- Running `monoCoreProgram` gives the cap together with the folded state: zeros and the monomial table.
-/
theorem monoCoreProgram_run (hd : 0 < d) (hist' hist'' : List (Entry P.K)) :
    (monoCoreProgram P d).run (hist', hist'') = ((monoCapPoly d).eval ((recPairBits P).size (hist', hist'')),
      (List.replicate hist''.length 0, monoTab d hist' hist''.length)) := by
  rw [monoCoreProgram, Program.comp_run, monoInProgram_run]
  have hs : 2 * (listBitEncoding (recEntryBits P)).size hist' + 1 + (listBitEncoding (recEntryBits P)).size hist'' =
      (recPairBits P).size (hist', hist'') := by
    simp only [recPairBits, prodBitEncoding_size]
  rw [monoFoldProgram_run d _ _ _ fun m hm => ?_, foldl_monoStepZ]
  rw [List.length_map, List.length_range] at hm
  have hN := length_le_listSize (recEntryBits P) hist''
  have hσ : ∀ σ ∈ (List.range hist''.length).map (sigAt hist'), σ.length ≤ (recPairBits P).size (hist', hist'') + 1 := by
    intro σ hσm
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hσm
    rcases Nat.lt_or_ge k hist'.length with hk | hk
    · have hmem : hist'.getD k ([], []) ∈ hist' := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem hk
      have h1 := size_le_listSize_of_mem (recEntryBits P) hmem
      have h2 := length_le_listSize natBitEncoding (hist'.getD k ([], [])).1
      simp only [prodBitEncoding_size] at h1
      rw [sigAt]
      omega
    · rw [sigAt, List.getD_eq_default _ _ hk]
      simp
  have hinv := monoStates_inv d hd ((List.range hist''.length).map (sigAt hist')) m
    (by rw [List.length_map, List.length_range]; exact hm)
  have hlen := monoStates_len d ((List.range hist''.length).map (sigAt hist')) (Nat.le_add_left 1 _) hσ m
    (by rw [List.length_map, List.length_range]; exact hm)
  rw [monoCapPoly_eval]
  exact (monoState_size_le d hinv hlen).trans (monoCap_mono d (by omega) le_rfl)

/-- **The table of the monomial codes of the flagged members as a program**: the codes of the flagged members of the
old record at the length of the new record. -/
def monoTabProgram : Program (List (Entry P.K) × List (Entry P.K)) (List (List ℕ)) (recPairBits P) NLL :=
  (projectSecond NL NLL).comp ((projectSecond unaryNatBitEncoding monoBits).comp (monoCoreProgram P d))

/-- Running `monoTabProgram` gives the monomial table of the history. -/
theorem monoTabProgram_run (hd : 0 < d) (hist' hist'' : List (Entry P.K)) :
    (monoTabProgram P d).run (hist', hist'') = monoTab d hist' hist''.length := by
  rw [monoTabProgram, Program.comp_run, Program.comp_run, monoCoreProgram_run P d hd, projectSecond_run, projectSecond_run]

end CChain

end SymPlGH.Evaluation.Odd.Record
