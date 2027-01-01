module

public import SymPlGH.Algorithm.Bands.FnFold
public import SymPlGH.Even.Direct.FnStepProgram

/-!
# The reduction on band addresses as a program

See Lemma 14.34. A sequence of strict wins by
the same last band on the same line is performed at once. The reduction by run steps on addresses is a capped fold of
run steps (`reduceFProgram`, `reduceFProgram_run`): `5 (n + 1)³` ticks for a marked shape of `n` bits, which exceeds the
fuel of the reduction, and the cap `20000 (m + 1)⁹`, `m` the bits of the shape with the program. Every state of the fold
stays below the cap (`reduceF_prefixBound`): the shape does not grow, the program grows by composite nodes alone, a
bounded number per step (`fpb_size_le`), and the records are bounded (`crecBits_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

section Sizes

variable {B : Type} (eB : BitEncoding B)

/-- The bit size of a band with a number is twice the size of its first component, plus 4, plus the
    size of its number. -/
theorem bandNB_size (b : Band ℕ) : bandNB.size b = 2 * natBitEncoding.size b.1 + 4 + natBitEncoding.size b.2.2 := by
  simp only [prodBitEncoding_size, boolBitEncoding_size, NB]
  omega

/-- **A system of addresses below `F` has at most `4 r s` more bits than its shape**, `r` bands, `s` the bits of `F`. -/
theorem sysNB_size_le {S : System ℕ} {F : ℕ} (h : ∀ b ∈ S.bands, b.2.2 < F) :
    sysNB.size S ≤ sysB.size (boolView S) + 4 * S.bands.length * natBitEncoding.size F := by
  have key : ∀ l : List (Band ℕ), (∀ b ∈ l, b.2.2 < F) →
      (l.map fun x => bandNB.size x + 1).sum ≤
        ((l.map fun b => (b.1, b.2.1, false)).map fun x => bandB.size x + 1).sum +
          l.length * natBitEncoding.size F := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have h2 : natBitEncoding.size b.2.2 ≤ natBitEncoding.size F :=
          natBitEncoding_size_mono (hl b List.mem_cons_self).le
        have e1 := bandNB_size b
        have e2 : bandB.size (b.1, b.2.1, false) = 2 * natBitEncoding.size b.1 + 5 := bandB_size _
        have e3 : (l.length + 1) * natBitEncoding.size F = l.length * natBitEncoding.size F + natBitEncoding.size F :=
          by ring
        omega
  have hb := key S.bands h
  have e1 : sysNB.size S = 2 * (listBitEncoding bandNB).size S.bands + 1 +
      (2 * LNB.size S.src + 1 + LNB.size S.img) := by simp only [prodBitEncoding_size]
  have e2 : sysB.size (boolView S) = 2 * (listBitEncoding bandB).size (S.bands.map fun b => (b.1, b.2.1, false)) +
      1 + (2 * LNB.size S.src + 1 + LNB.size S.img) := by simp only [prodBitEncoding_size]; rfl
  have l1 := listBitEncoding_size_eq_sum bandNB S.bands
  have l2 := listBitEncoding_size_eq_sum bandB (S.bands.map fun b => (b.1, b.2.1, false))
  have : 4 * S.bands.length * natBitEncoding.size F = 4 * (S.bands.length * natBitEncoding.size F) := by ring
  omega

/-- **A program grown by composite nodes alone** has at most `2 (3 s + 5)` bits per new node, `s` the bits of its
length. -/
theorem fpb_size_le {fp0 fp : List (FnNode B)} (h : CompAppend fp0 fp) :
    (fPB eB).size fp ≤ (fPB eB).size fp0 + 2 * (fp.length - fp0.length) * (3 * natBitEncoding.size fp.length + 5) := by
  obtain ⟨e, rfl, he⟩ := h
  rw [listBitEncoding_size_eq_sum, listBitEncoding_size_eq_sum, List.map_append, List.sum_append]
  have hs := sum_map_le_mul (fun x => (fnNodeBits eB).size x + 1) (3 * natBitEncoding.size (fp0 ++ e).length + 5) e
    fun x hx => by
      obtain ⟨a, c, rfl, ha, hc⟩ := he x hx
      rw [fnNodeBits_comp_size]
      have := natBitEncoding_size_mono ha.le
      have := natBitEncoding_size_mono hc.le
      omega
  have hl : (fp0 ++ e).length - fp0.length = e.length := by simp
  rw [hl]
  have : 2 * e.length * (3 * natBitEncoding.size (fp0 ++ e).length + 5) =
      2 * (e.length * (3 * natBitEncoding.size (fp0 ++ e).length + 5)) :=
    by ring
  omega

/-- **A record on addresses with numbers at most `M`, at most `r` slices and addresses below `F`** has at most
`(r + 1)(8 s + 8 t + 40)` bits, `s` and `t` the bits of `M` and `F`. -/
theorem crecBits_size_le {M r F : ℕ} {x : CRecord ℕ} (hb : (toMRecB x).Bounded M r) (ha : x.AddrsLt F) :
    crecBits.size x ≤ (r + 1) * (8 * natBitEncoding.size M + 8 * natBitEncoding.size F + 40) := by
  have h2 : natBitEncoding.size 2 ≤ 2 := size_le_of_lt_two_pow (by norm_num)
  have h1 : natBitEncoding.size 1 ≤ 2 := size_le_of_lt_two_pow (by norm_num)
  have h0 : natBitEncoding.size 0 = 0 := rfl
  have hnil : (listBitEncoding cSlB).size [] = 2 := rfl
  rw [crecBits_size]
  cases x with
  | iso w ρ f =>
      have := natBitEncoding_size_mono (show w ≤ M from hb)
      have := natBitEncoding_size_mono (show f ≤ F from (show f < F from ha).le)
      simp only [crecCode, prodBitEncoding_size, boolBitEncoding_size, NB]
      nlinarith
  | move l s ρ f =>
      have hb' : l ≤ M ∧ s ≤ M := hb
      have := natBitEncoding_size_mono hb'.1
      have := natBitEncoding_size_mono hb'.2
      have := natBitEncoding_size_mono (show f ≤ F from (show f < F from ha).le)
      simp only [crecCode, prodBitEncoding_size, boolBitEncoding_size, NB]
      nlinarith
  | batch k t sl img =>
      have hb' : k ≤ M ∧ (sl.map fun x => (x.1, x.2.1, x.2.2.1)).length ≤ r ∧
          ∀ y ∈ sl.map (fun x => (x.1, x.2.1, x.2.2.1)), y.1 ≤ M ∧ y.2.1 ≤ M := hb
      have ha' : t < F ∧ ∀ y ∈ sl, y.2.2.2 < F := ha
      have hk := natBitEncoding_size_mono hb'.1
      have ht := natBitEncoding_size_mono ha'.1.le
      have hlen : sl.length ≤ r := by simpa using hb'.2.1
      have hsl : (listBitEncoding cSlB).size sl ≤
          2 * (sl.length * (4 * natBitEncoding.size M + natBitEncoding.size F + 5 + 1) + 1) :=
        listBitEncoding_size_le _ _ _ fun y hy => by
          have hy' : y.1 ≤ M ∧ y.2.1 ≤ M := hb'.2.2 (y.1, y.2.1, y.2.2.1) (List.mem_map_of_mem hy)
          have := natBitEncoding_size_mono hy'.1
          have := natBitEncoding_size_mono hy'.2
          have := natBitEncoding_size_mono (ha'.2 y hy).le
          simp only [prodBitEncoding_size, boolBitEncoding_size, NB]
          omega
      have hmul : sl.length * (4 * natBitEncoding.size M + natBitEncoding.size F + 5 + 1) ≤
          r * (4 * natBitEncoding.size M + natBitEncoding.size F + 6) :=
        Nat.mul_le_mul hlen (by omega)
      simp only [crecCode, prodBitEncoding_size, boolBitEncoding_size, NB]
      nlinarith

/-- A marked system has at most as many bands as bits. -/
theorem bands_length_le (S : System Bool) : S.bands.length ≤ sysB.size S := by
  have e : sysB.size S = 2 * (listBitEncoding bandB).size S.bands + 1 + (2 * LNB.size S.src + 1 + LNB.size S.img) :=
    by simp only [prodBitEncoding_size]
  have h := sum_map_le_mul (fun _ => 1) 1 S.bands fun _ _ => le_rfl
  rw [e, listBitEncoding_size_eq_sum]
  have : S.bands.length ≤ (S.bands.map fun x => bandB.size x + 1).sum := by
    have : ∀ l : List (Band Bool), l.length ≤ (l.map fun x => bandB.size x + 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact this S.bands
  omega

/-- A program has at most as many nodes as bits. -/
theorem fp_length_le (fp : List (FnNode B)) : fp.length ≤ (fPB eB).size fp := by
  rw [listBitEncoding_size_eq_sum]
  have : ∀ l : List (FnNode B), l.length ≤ (l.map fun x => (fnNodeBits eB).size x + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := this fp
  omega

end Sizes

section Program

variable {B : Type} (eB : BitEncoding B)

/-- The encoding of the state of the reduction on addresses: the system, the program and the records. -/
abbrev redFB : BitEncoding ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) :=
  prodBitEncoding (sysFpB eB) (listBitEncoding crecBits)

/-- The bit size of the reduction state is the sum of the sizes of its components with framing bits. -/
theorem redFB_size (st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)) :
    (redFB eB).size st = 2 * (2 * sysNB.size st.1.1 + 1 + (fPB eB).size st.1.2) + 1 +
      (listBitEncoding crecBits).size st.2 := by
  simp only [prodBitEncoding_size]

/-- **The states of the fold of run steps on addresses stay below the cap.** -/
theorem reduceF_prefixBound {T : System ℕ} {fp0 : List (FnNode B)} (hT : T.WF) (hfn : FnAll T fp0)
    (consumed remaining : List Unit)
    (hsplit : List.replicate (5 * (sysB.size (boolView T) + 1) ^ 3) () = consumed ++ remaining) :
    (redFB eB).size (consumed.foldl (fun s _ => rstepFT s) ((T, fp0), [])) ≤
      20000 * ((prodBitEncoding sysB (fPB eB)).size (boolView T, fp0) + 1) ^ 9 := by
  set n0 := sysB.size (boolView T) with hn0
  set q0 := (fPB eB).size fp0 with hq0
  have hc : consumed = List.replicate consumed.length () := List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
  have hn : consumed.length ≤ 5 * (n0 + 1) ^ 3 := by
    have := congrArg List.length hsplit
    simp only [List.length_replicate, List.length_append] at this
    omega
  have hfacts := foldl_rstepFT_facts consumed.length 0 _ (foldFactsF_init hT hfn)
  rw [Nat.zero_add, ← hc] at hfacts
  generalize consumed.foldl (fun s _ => rstepFT s) ((T, fp0), []) = st at hfacts ⊢
  -- the parameters of the system
  have hr : T.bands.length ≤ n0 := by
    have h1 := bands_length_le (boolView T)
    have h2 : (boolView T).bands.length = T.bands.length := by
      simp only [boolView, System.bands, List.length_map]
    rw [h2] at h1
    exact h1
  have hsrc : T.src.length ≤ n0 := src_length_le (boolView T)
  have hM : natBitEncoding.size T.size ≤ 2 * n0 + 1 := by
    have h1 := size_size_le (boolView T)
    rw [size_boolView] at h1
    exact (natBitEncoding_size_mono (Nat.le_succ _)).trans h1
  have hMs : Nat.size T.size ≤ 2 * n0 + 1 := by rw [← natBitEncoding_size_eq_natSize]; exact hM
  have hf0 : fp0.length ≤ q0 := fp_length_le eB fp0
  set Y := n0 + q0 + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  set A := Y ^ 4 with hA
  have hYA : Y ≤ A := Nat.le_self_pow (by norm_num) Y
  have hA1 : 1 ≤ A := hY1.trans hYA
  -- the length of the program
  have hF : st.1.2.length ≤ 31 * A := by
    have h1 := hfacts.len
    have h2 : consumed.length * (2 * Nat.size T.size + 2 * T.bands.length + 1) ≤ 5 * Y ^ 3 * (6 * Y) := by
      refine Nat.mul_le_mul (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))) (by omega)
    have h3 : 5 * Y ^ 3 * (6 * Y) = 30 * A := by rw [hA]; ring
    omega
  have hNF : natBitEncoding.size st.1.2.length ≤ st.1.2.length := by
    rw [natBitEncoding_size_eq_natSize]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  -- the system
  have hsys : sysNB.size st.1.1 ≤ Y + 124 * (Y * A) := by
    have h1 := sysNB_size_le (F := st.1.2.length) fun b hb => hfacts.fn b hb
    rw [hfacts.bands] at h1
    have h2 : T.bands.length * natBitEncoding.size st.1.2.length ≤ Y * (31 * A) :=
      Nat.mul_le_mul (by omega) (hNF.trans hF)
    have h3 : 4 * T.bands.length * natBitEncoding.size st.1.2.length =
        4 * (T.bands.length * natBitEncoding.size st.1.2.length) := by ring
    have h4 : Y * (31 * A) = 31 * (Y * A) := by ring
    have := hfacts.shape
    omega
  -- the program
  have hfp : (fPB eB).size st.1.2 ≤ Y + 6076 * (A * A) := by
    have h1 := fpb_size_le eB hfacts.app
    have h2 : (st.1.2.length - fp0.length) * (3 * natBitEncoding.size st.1.2.length + 5) ≤ (31 * A) * (98 * A) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * (st.1.2.length - fp0.length) * (3 * natBitEncoding.size st.1.2.length + 5) =
        2 * ((st.1.2.length - fp0.length) * (3 * natBitEncoding.size st.1.2.length + 5)) := by ring
    have h4 : 31 * A * (98 * A) = 3038 * (A * A) := by ring
    omega
  -- the records
  have hcount : st.2.length ≤ 5 * A := by
    have h1 := hfacts.nrec
    have h2 : consumed.length * (T.src.length + 1) ≤ 5 * Y ^ 3 * Y :=
      Nat.mul_le_mul (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))) (by omega)
    have h3 : 5 * Y ^ 3 * Y = 5 * A := by rw [hA]; ring
    omega
  have hel : ∀ x ∈ st.2, crecBits.size x ≤ 312 * (Y * A) := by
    intro x hx
    obtain ⟨hb, ha⟩ := hfacts.recs x hx
    have h1 := crecBits_size_le hb ha
    have h2 : (T.src.length + 1) * (8 * natBitEncoding.size T.size + 8 * natBitEncoding.size st.1.2.length + 40) ≤
        Y * (312 * A) := by
      refine Nat.mul_le_mul (by omega) ?_
      have := hNF.trans hF
      omega
    have h3 : Y * (312 * A) = 312 * (Y * A) := by ring
    omega
  have hrecs : (listBitEncoding crecBits).size st.2 ≤ 3130 * (Y * A * A) + 2 := by
    have h1 := listBitEncoding_size_le crecBits st.2 (312 * (Y * A)) hel
    have h2 : st.2.length * (312 * (Y * A) + 1) ≤ 5 * A * (313 * (Y * A)) :=
      Nat.mul_le_mul hcount (by have : 1 ≤ Y * A := Nat.one_le_iff_ne_zero.mpr (by positivity); omega)
    have h3 : 5 * A * (313 * (Y * A)) = 1565 * (Y * A * A) := by ring
    omega
  -- the total
  have hYAA : Y * A ≤ Y * A * A := Nat.le_mul_of_pos_right _ hA1
  have hAA : A * A ≤ Y * A * A := by
    calc A * A = 1 * A * A := by ring
      _ ≤ Y * A * A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hY1)
  have hY9 : Y * A * A = Y ^ 9 := by rw [hA]; ring
  have hYYA : Y ≤ Y * A := Nat.le_mul_of_pos_right _ hA1
  have hsz := redFB_size eB st
  have htot : (redFB eB).size st ≤ 20000 * (Y * A * A) := by omega
  have hX : Y ≤ (prodBitEncoding sysB (fPB eB)).size (boolView T, fp0) + 1 := by
    rw [prodBitEncoding_size]
    dsimp only
    omega
  rw [hY9] at htot
  exact htot.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 9))

/-- The step of the reduction on addresses on its state. -/
def rstepFS (x : ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) × Unit) :
    (System ℕ × List (FnNode B)) × List (CRecord ℕ) := rstepFT x.1

/-- One run step on addresses on a state of the reduction, as a program. -/
def rstepFClient0 : Program (((System ℕ × List (FnNode B)) × List (CRecord ℕ)) × Unit)
    ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) (prodBitEncoding (redFB eB) unitBitEncoding) (redFB eB) :=
  let I := prodBitEncoding (redFB eB) unitBitEncoding
  let st : Program _ ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) I (redFB eB) := projectFirst _ _
  let Sfp : Program _ (System ℕ × List (FnNode B)) I (sysFpB eB) := (projectFirst _ _).comp st
  let acc : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) := (projectSecond _ _).comp st
  let J := prodBitEncoding (fStepB eB) I
  let x : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) J (fStepB eB) := projectFirst _ _
  optCase ((rstepFProgram eB).comp Sfp) ((([], [], []) : System ℕ), [], [])
    ((((projectFirst sysNB _).comp x).fanout ((projectFirst (fPB eB) _).comp ((projectSecond sysNB _).comp x))).fanout
      ((appendFramedList crecBits).comp (((projectSecond (fPB eB) _).comp ((projectSecond sysNB _).comp x)).fanout
        (acc.comp (projectSecond (fStepB eB) I)))))
    st

/-- Running the program `rstepFClient0 eB` on `x` returns `rstepFS x`. -/
theorem rstepFClient0_run (x : ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) × Unit) :
    (rstepFClient0 eB).run x = rstepFS x := by
  obtain ⟨⟨⟨S, fp⟩, acc⟩, u⟩ := x
  unfold rstepFClient0
  rw [optCase_run]
  simp only [Program.comp_run, projectFirst_run, rstepFProgram_run]
  unfold rstepFS rstepFT
  cases rstepF S fp with
  | none => rfl
  | some y =>
      simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appendFramedList_run]

/-- **One run step on addresses on a state of the reduction**, its run the step. -/
def rstepFClient : Program (((System ℕ × List (FnNode B)) × List (CRecord ℕ)) × Unit)
    ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) (prodBitEncoding (redFB eB) unitBitEncoding) (redFB eB) :=
  (rstepFClient0 eB).transport rstepFS (rstepFClient0_run eB)

/-- The input of the fold of run steps on addresses: the cap `20000 (m + 1)⁹`, the state with no records, and
`5 (n + 1)³` ticks. -/
def reduceFInputProgram : Program (System ℕ × List (FnNode B))
    ((ℕ × ((System ℕ × List (FnNode B)) × List (CRecord ℕ))) × List Unit) (sysFpB eB)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (redFB eB)) unitBitEncoding) :=
  let I := sysFpB eB
  let SB : Program _ (System Bool) I sysB := boolViewProgram.comp (projectFirst _ _)
  let fuel : Program _ (List Unit) I (listBitEncoding unitBitEncoding) :=
    unaryMarkers.comp ((physicalMonomialBudget sysB 5 3).comp SB)
  let cap : Program _ ℕ I unaryNatBitEncoding :=
    (physicalMonomialBudget (prodBitEncoding sysB (fPB eB)) 20000 9).comp (SB.fanout (projectSecond _ _))
  let init : Program _ ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) I (redFB eB) :=
    (Program.identity I).fanout (constant I (listBitEncoding crecBits) [])
  (cap.fanout init).fanout fuel

/-- Running the reduction input program returns the fuel bound and the initial state. -/
theorem reduceFInputProgram_run (T : System ℕ) (fp0 : List (FnNode B)) :
    (reduceFInputProgram eB).run (T, fp0) =
      ((20000 * ((prodBitEncoding sysB (fPB eB)).size (boolView T, fp0) + 1) ^ 9, ((T, fp0), [])),
        List.replicate (5 * (sysB.size (boolView T) + 1) ^ 3) ()) := by
  simp only [reduceFInputProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    physicalMonomialBudget_run, projectFirst_run, projectSecond_run, boolViewProgram_run]
  rfl

/-- The state of a capped fold without its cap. -/
def capStateFProgram : Program (ℕ × ((System ℕ × List (FnNode B)) × List (CRecord ℕ)))
    ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) (cappedThreadStateEncoding (redFB eB)) (redFB eB) :=
  projectSecond unaryNatBitEncoding (redFB eB)

/-- **The reduction by run steps on addresses as a program**: a capped fold of run steps over `5 (n + 1)³` ticks with
the cap `20000 (m + 1)⁹`, input `(T, fp)`. -/
def reduceFProgram : Program (System ℕ × List (FnNode B)) ((System ℕ × List (FnNode B)) × List (CRecord ℕ))
    (sysFpB eB) (redFB eB) :=
  (capStateFProgram eB).comp ((cappedThreadFold (redFB eB) unitBitEncoding (rstepFClient eB)
    (((([], [], []) : System ℕ), []), [])).comp (reduceFInputProgram eB))

/-- **On a well-formed system with its addresses in the program, the program computes the reduction**: the program
and the records of the reduction by run steps within its fuel. -/
theorem reduceFProgram_run {T : System ℕ} {fp0 : List (FnNode B)} (hT : T.WF) (hfn : FnAll T fp0)
    {rs : List (CRecord ℕ)} {fpf : List (FnNode B)} (h : rreduceF (fuelF T) T fp0 = some (rs, fpf)) :
    ((reduceFProgram eB).run (T, fp0)).1.2 = fpf ∧ ((reduceFProgram eB).run (T, fp0)).2 = rs := by
  simp only [reduceFProgram, Program.comp_run, reduceFInputProgram_run]
  rw [cappedThreadFold_run_of_prefixBound (redFB eB) unitBitEncoding (rstepFClient eB) _ ((T, fp0), []) _ _
    (fun consumed remaining hc => reduceF_prefixBound eB hT hfn consumed remaining hc)]
  simp only [capStateFProgram, projectSecond_run]
  show (List.foldl (fun s e => rstepFS (s, e)) ((T, fp0), [])
    (List.replicate (5 * (sysB.size (boolView T) + 1) ^ 3) ())).1.2 = fpf ∧ _
  have hfuel : fuelF T ≤ 5 * (sysB.size (boolView T) + 1) ^ 3 := by
    have := rFuel_le_size (boolView T)
    rw [size_boolView] at this
    exact this
  obtain ⟨e, he⟩ : ∃ e, 5 * (sysB.size (boolView T) + 1) ^ 3 = fuelF T + e := ⟨_, (Nat.add_sub_cancel' hfuel).symm⟩
  rw [he]
  have := foldl_rstepFT (fuelF T) T fp0 rs fpf [] e h
  rw [List.append_nil] at this
  exact this

/-! ## From a coded system -/

/-- The encoding of a band of codes encoded by `eB`. -/
abbrev bandBE : BitEncoding (Band B) := prodBitEncoding NB (prodBitEncoding BB eB)

/-- The encoding of a system of codes encoded by `eB`. -/
abbrev sysBE : BitEncoding (System B) := prodBitEncoding (listBitEncoding (bandBE eB)) (prodBitEncoding LNB LNB)

/-- A base node of a function program, input its code. -/
def baseNodeProgram : Program B (FnNode B) eB (fnNodeBits eB) :=
  let code : Program _ (Option B × ℕ × ℕ) eB (fNCB eB) :=
    (optionSome eB).fanout ((constant eB NB 0).fanout (constant eB NB 0))
  Structured.Program.ofEncodedWord (fnNodeBits eB) ((encodeAsBits (fNCB eB)).comp code) (fun b => .base b)
    fun b => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, optionSome_run]
      rfl

/-- Running the program `baseNodeProgram eB` on `b` returns `.base b`. -/
@[simp] theorem baseNodeProgram_run (b : B) : (baseNodeProgram eB).run b = .base b := rfl

/-- **The system of addresses of a coded system**: every band at its own index. -/
def initSysProgram : Program (System B) (System ℕ) (sysBE eB) sysNB :=
  let I := sysBE eB
  let entry : Program (ℕ × Band B) (Band ℕ) (prodBitEncoding NB (bandBE eB)) bandNB :=
    ((projectFirst NB _).comp (projectSecond _ _)).fanout
      (((projectFirst BB eB).comp ((projectSecond NB _).comp (projectSecond _ _))).fanout (projectFirst _ _))
  ((mapFramedList entry).comp ((enumerateFramedList (bandBE eB)).comp (projectFirst _ _))).fanout
    (projectSecond (listBitEncoding (bandBE eB)) (prodBitEncoding LNB LNB) : Program _ _ I _)

/-- Running the program `initSysProgram eB` on `S` returns `initSys S`. -/
theorem initSysProgram_run (S : System B) : (initSysProgram eB).run S = initSys S := by
  simp only [initSysProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    enumerateFramedList_run, mapFramedList_run]
  unfold initSys
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp

/-- **The function program of the base codes** of a coded system. -/
def initFpProgram : Program (System B) (List (FnNode B)) (sysBE eB) (fPB eB) :=
  (mapFramedList ((baseNodeProgram eB).comp ((projectSecond BB eB).comp (projectSecond NB _)))).comp
    (projectFirst _ _)

/-- Running the program `initFpProgram eB` on `S` returns `initFp S`. -/
theorem initFpProgram_run (S : System B) : (initFpProgram eB).run S = initFp S := by
  simp only [initFpProgram, Program.comp_run, projectFirst_run, mapFramedList_run]
  unfold initFp
  refine List.map_congr_left fun b _ => ?_
  simp only [Program.comp_run, projectSecond_run, baseNodeProgram_run]

/-- **The records of the reduction of a coded system by run steps on addresses, as a program**, with the function
program. -/
def runRecordsFProgram : Program (System B) ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) (sysBE eB) (redFB eB) :=
  (reduceFProgram eB).comp ((initSysProgram eB).fanout (initFpProgram eB))

/-- **On a well-formed coded system the program computes the records and the program of the reduction.** -/
theorem runRecordsFProgram_run {S : System B} (hS : S.WF) :
    ((runRecordsFProgram eB).run S).2 = (runRecordsF S).1 ∧
      ((runRecordsFProgram eB).run S).1.2 = (runRecordsF S).2 := by
  obtain ⟨fpR, hred, he⟩ := runRecordsF_eq hS
  simp only [runRecordsFProgram, Program.comp_run, Program.fanout_run, initSysProgram_run, initFpProgram_run]
  obtain ⟨h1, h2⟩ := reduceFProgram_run eB hS.initSys (fnAll_initSys S) hred
  exact ⟨h2, h1.trans he.symm⟩

end Program

end SymPlGH.Record.Direct.CompileProg
