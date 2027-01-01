module

public import SymPlGH.Evaluation.Odd.Record.TransfersProgram
public import SymPlGH.Evaluation.Odd.Record.ConvertCoordsAt
public import SymPlGH.Evaluation.Odd.Record.KeyPrograms

/-!
# The change of coordinates between two records as a program with its own cap

Lemma 15.24 (the coordinates of the flagged members of one record of a chain over the flagged members
of another record of the same chain; the bit lengths are polynomial).

The change of coordinates `CChain.convert` is a fold over the levels of the two records (`CChain.convStep`,
`CChain.convert_eq_foldl`). Along the fold every row keeps a coordinate bound: a level multiplies the denominator of a
row by the denominator of the coordinates of the level of the second record (`CChain.convSteps_bd`), so every state of
the fold fits a cap that is a fixed polynomial of the encoded size of the input (`CChain.convCapPoly`,
`CChain.convCap_le`). The program `CChain.convertP` computes the cap from the encoded size of its input, runs the
capped fold of `CChain.convStepProgram` and combines the rows of the last level with the coordinates: it returns
`convertCoords d hist hist' hist'.length ζ` for every input (`CChain.convertProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg KeyProg
open scoped BigOperators

namespace CChain

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

/-! ## The change of coordinates as a fold over the levels -/

section Fold

variable {K : Type} [Field K] (d : ℕ)

/-- **One level of the change of coordinates**: from the rows `M` of a level, the rows of the next level for the
entries `(e, e')` of the two records there; a flag `0` gives the unit row of `e'`, a flag `r + 1` the rows of the
candidates `(·, r % d)` of `e'` combined with the row `r / d` of `M`. -/
def convStep (M : List (List K)) (ee : Entry K × Entry K) : List (List K) :=
  (List.range ee.1.1.length).map fun c =>
    if ee.1.1.getD c 0 = 0 then lcomb ee.2.1.length [1] fun _ => ee.2.2.getD 0 []
    else lcomb ee.2.1.length (M.getD ((ee.1.1.getD c 0 - 1) / d) [])
      fun e' => ee.2.2.getD (candIdx d e' ((ee.1.1.getD c 0 - 1) % d)) []

/-- The entries of two records at the levels below `N`. -/
def convLevels (hist hist' : List (Entry K)) (N : ℕ) : List (Entry K × Entry K) :=
  (List.range N).map fun k => (hist.getD k ([], []), hist'.getD k ([], []))

omit [Field K] in
/-- The conversion levels have length `N`. -/
theorem length_convLevels (hist hist' : List (Entry K)) (N : ℕ) : (convLevels hist hist' N).length = N := by
  simp [convLevels]

/-- The conversion at `k + 1` is one conversion step after the conversion at `k`. -/
theorem convert_succ (hist hist' : List (Entry K)) (k : ℕ) :
    convert d hist hist' (k + 1) =
      convStep d (convert d hist hist' k) (hist.getD k ([], []), hist'.getD k ([], [])) :=
  rfl

/-- **The change of coordinates is the fold of its levels.** -/
theorem convert_eq_foldl (hist hist' : List (Entry K)) :
    ∀ N, convert d hist hist' N = (convLevels hist hist' N).foldl (convStep d) [[1]]
  | 0 => rfl
  | N + 1 => by
    rw [convert_succ, convert_eq_foldl hist hist' N]
    simp only [convLevels, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

/-- The combination of the coefficient list `[1]` with one row is the row, to the given length. -/
theorem lcomb_one (n : ℕ) (r : List K) : lcomb n [1] (fun _ => r) = (List.range n).map fun c => r.getD c 0 := by
  simp [lcomb]

end Fold

/-! ## The program -/

section Program

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

local notation "C" => commonDenominator P.structureValues
local notation "S" => commonNumeratorBound P.structureValues
local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-- The encoding of the entries of two records at one level. -/
abbrev convEvBits : BitEncoding (Entry P.K × Entry P.K) := prodBitEncoding (recEntryBits P) (recEntryBits P)

/-- The encoding of the rows of a level with the entries of the next level. -/
abbrev convCtxBits : BitEncoding (List (List P.K) × (Entry P.K × Entry P.K)) := prodBitEncoding KLL (convEvBits P)

/-- **The row `c` of the next level** as a program. -/
def convRowProgram : Program (ℕ × (List (List P.K) × (Entry P.K × Entry P.K))) (List P.K)
    (prodBitEncoding NB (convCtxBits P)) KL :=
  let E0 := convCtxBits P
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding NB E1
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  let M1 : Program _ (List (List P.K)) E1 KLL := (projectFirst KLL (convEvBits P)).comp x1
  let ee1 : Program _ (Entry P.K × Entry P.K) E1 (convEvBits P) := (projectSecond KLL (convEvBits P)).comp x1
  let sig1 : Program _ (List ℕ) E1 NL :=
    (projectFirst NL KLL).comp ((projectFirst (recEntryBits P) (recEntryBits P)).comp ee1)
  let e1' : Program _ (Entry P.K) E1 (recEntryBits P) := (projectSecond (recEntryBits P) (recEntryBits P)).comp ee1
  let fl1 : Program _ (List ℕ) E1 NL := (projectFirst NL KLL).comp e1'
  let gam1 : Program _ (List (List P.K)) E1 KLL := (projectSecond NL KLL).comp e1'
  let s1 : Program _ ℕ E1 NB := kAt sig1 (projectFirst NB E0)
  let r1 : Program _ ℕ E1 NB := kSub s1 (kConst 1)
  let unit1 : Program _ (List P.K) E1 KL := (lcombProgram P).comp (fl1.fanout ((constant E1 KL [1]).fanout
    ((singletonFramedList KL).comp ((getAt KL []).comp ((kConst 0).fanout gam1)))))
  let v1 : Program _ (List P.K) E1 KL := (getAt KL []).comp ((kDiv r1 (kConst d)).fanout M1)
  let x2 : Program _ _ E2 E1 := projectSecond NB E1
  let idx2 : Program _ ℕ E2 NB :=
    kAdd (kConst 1) (kAdd (kMul (projectFirst NB E1) (kConst d)) (kMod (r1.comp x2) (kConst d)))
  let rows1 : Program _ (List (List P.K)) E1 KLL :=
    mapOver ((rangeLen KB).comp v1) ((getAt KL []).comp (idx2.fanout (gam1.comp x2)))
  kIf KL (kEq s1 (kConst 0)) unit1 ((lcombProgram P).comp (fl1.fanout (v1.fanout rows1)))

/-- **One level of the change of coordinates** as a program. -/
def convStepProgram : Program (List (List P.K) × (Entry P.K × Entry P.K)) (List (List P.K)) (convCtxBits P) KLL :=
  mapOver ((rangeLen NB).comp ((projectFirst NL KLL).comp ((projectFirst (recEntryBits P) (recEntryBits P)).comp
    (projectSecond KLL (convEvBits P))))) (convRowProgram P d)

/-- **The program of one level computes the level.** -/
theorem convStepProgram_run (M : List (List P.K)) (ee : Entry P.K × Entry P.K) :
    (convStepProgram P d).run (M, ee) = convStep d M ee := by
  simp only [convStepProgram, mapOver_run, Program.comp_run, rangeLen_run, projectFirst_run, projectSecond_run]
  unfold convStep
  refine List.map_congr_left fun c _ => ?_
  simp only [convRowProgram, kIf_run, kEq_run, kAt_run, kSub_run, kDiv_run, kMod_run, kAdd_run, kMul_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    singletonFramedList_run, mapOver_run, rangeLen_run, lcombProgram_run, selectFramedListGetD_run,
    ← List.getD_eq_getElem?_getD]
  by_cases hs : ee.1.1.getD c 0 = 0
  · simp only [hs, Nat.beq_refl, ↓reduceIte]
    refine lcomb_congr_rows _ _ fun e he => ?_
    have he0 : e = 0 := by simpa using he
    subst he0
    rfl
  · have hb : Nat.beq (ee.1.1.getD c 0) 0 = false := by
      cases h : Nat.beq (ee.1.1.getD c 0) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hs
    simp only [hb, hs, Bool.false_eq_true, ↓reduceIte]
    refine lcomb_congr_rows _ _ fun e he => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, List.getElem_range]
    rfl

/-- **The capped fold of the levels.** -/
def convFoldProgram : Program ((ℕ × List (List P.K)) × List (Entry P.K × Entry P.K)) (ℕ × List (List P.K))
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding KLL) (convEvBits P))
    (cappedThreadStateEncoding KLL) :=
  cappedThreadFold KLL (convEvBits P) (convStepProgram P d) []

/-- The conversion fold program computes the fold. -/
theorem convFoldProgram_run (cap : ℕ) (M₀ : List (List P.K)) (evs : List (Entry P.K × Entry P.K))
    (hcap : ∀ m ≤ evs.length,
      (listBitEncoding (listBitEncoding P.bitEncoding)).size ((evs.take m).foldl (convStep d) M₀) ≤ cap) :
    (convFoldProgram P d).run ((cap, M₀), evs) = (cap, evs.foldl (convStep d) M₀) := by
  have hstep : (fun state entry => (convStepProgram P d).run (state, entry)) = convStep d := by
    funext M ee
    exact convStepProgram_run P d M ee
  rw [convFoldProgram, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ fun consumed remaining h => by
    have hc : consumed = evs.take consumed.length := by rw [h, List.take_left]
    have := hcap consumed.length (by rw [h, List.length_append]; omega)
    rw [← hc] at this
    unfold TM2ThreadedListFold.stateAfter
    rw [hstep]
    exact this]
  unfold TM2ThreadedListFold.foldWords
  rw [hstep]

/-- The encoding of the input of the change of coordinates: the two records and the coordinates. -/
abbrev convInBits : BitEncoding ((List (Entry P.K) × List (Entry P.K)) × List P.K) := prodBitEncoding (recPairBits P) KL

/-- The entries of the two records at the levels below the length of the second record, as a program. -/
def convLevelsProgram : Program ((List (Entry P.K) × List (Entry P.K)) × List P.K) (List (Entry P.K × Entry P.K))
    (convInBits P) (listBitEncoding (convEvBits P)) :=
  let E0 := convInBits P
  let E1 := prodBitEncoding NB E0
  let RL := listBitEncoding (recEntryBits P)
  let h0 : Program _ (List (Entry P.K)) E0 RL := (projectFirst RL RL).comp (projectFirst (recPairBits P) KL)
  let h0' : Program _ (List (Entry P.K)) E0 RL := (projectSecond RL RL).comp (projectFirst (recPairBits P) KL)
  let k1 : Program _ ℕ E1 NB := projectFirst NB E0
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  mapOver ((rangeLen (recEntryBits P)).comp h0')
    (((getAt (recEntryBits P) ([], [])).comp (k1.fanout (h0.comp x1))).fanout
      ((getAt (recEntryBits P) ([], [])).comp (k1.fanout (h0'.comp x1))))

/-- The conversion levels program computes the levels. -/
theorem convLevelsProgram_run (hist hist' : List (Entry P.K)) (ζ : List P.K) :
    (convLevelsProgram P).run ((hist, hist'), ζ) = convLevels hist hist' hist'.length := by
  simp only [convLevelsProgram, convLevels, mapOver_run, Program.comp_run, Program.fanout_run, rangeLen_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- The encoded size of the input of the change of coordinates, in unary. -/
def convSizeProgram : Program ((List (Entry P.K) × List (Entry P.K)) × List P.K) ℕ (convInBits P) unaryNatBitEncoding :=
  (framedListLengthUnary boolBitEncoding).comp (frameBoolList.comp (encodeAsBits (convInBits P)))

/-- The conversion size program computes the size. -/
theorem convSizeProgram_run (x : (List (Entry P.K) × List (Entry P.K)) × List P.K) :
    (convSizeProgram P).run x = (convInBits P).size x := by
  simp [convSizeProgram, BitEncoding.size]

/-! ## The bound along the levels -/

/-- The binary size budget of the coordinates of one level of a record of encoded size at most `s`. -/
def convG (s : ℕ) : ℕ := (2 * P.dimension + 8) * s + 1

/-- The binary size budget of the denominators of the rows after `m` levels. -/
def convZD (s m : ℕ) : ℕ := tsz (P := P) [1] + 1 + m * (convG P s + Nat.size C)

/-- The binary size budget of the numerator bounds of the rows after `m` levels. -/
def convZB (s m : ℕ) : ℕ :=
  tsz (P := P) [1] + 1 + m * (convG P s + (s + 1) + Nat.size (P.dimension * P.dimension * S))

/-- **Along the levels every row keeps a coordinate bound**, of binary sizes growing linearly in the number of
levels; the numbers of rows and their lengths stay below the encoded size of the input. -/
theorem convSteps_bd (hist hist' : List (Entry P.K)) (ζ : List P.K) {s : ℕ}
    (hs : (convInBits P).size ((hist, hist'), ζ) ≤ s) :
    ∀ m ≤ hist'.length, (((convLevels hist hist' hist'.length).take m).foldl (convStep d) [[1]]).length ≤ s + 1 ∧
      ∀ row ∈ ((convLevels hist hist' hist'.length).take m).foldl (convStep d) [[1]], row.length ≤ s + 1 ∧
        ∃ D B : ℕ, LBd P D B row ∧ Nat.size D ≤ convZD P s m ∧ Nat.size B ≤ convZB P s m
  | 0, _ => by
    obtain ⟨D₀, B₀, hl, hD, hB⟩ := exists_lbd (P := P) [1]
    refine ⟨by simp, fun row hrow => ?_⟩
    simp only [List.take_zero, List.foldl_nil, List.mem_singleton] at hrow
    subst hrow
    exact ⟨by simp, D₀, B₀, hl, by simpa [convZD] using hD, by simpa [convZB] using hB⟩
  | m + 1, hm => by
    have hC : 0 < C := commonDenominator_pos _
    have hsz : 2 * (2 * (listBitEncoding (recEntryBits P)).size hist + 1 +
        (listBitEncoding (recEntryBits P)).size hist') + 1 + (listBitEncoding P.bitEncoding).size ζ ≤ s := by
      simp only [convInBits, recPairBits, prodBitEncoding_size] at hs
      exact hs
    obtain ⟨hlenM, hrowsM⟩ := convSteps_bd hist hist' ζ hs m (by omega)
    have hlt : m < (convLevels hist hist' hist'.length).length := by rw [length_convLevels]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    set M := ((convLevels hist hist' hist'.length).take m).foldl (convStep d) [[1]] with hMdef
    have hee : (convLevels hist hist' hist'.length)[m] = (hist.getD m ([], []), hist'.getD m ([], [])) := by
      simp [convLevels]
    rw [hee]
    -- the entry of the second record at the level
    have hm' : m < hist'.length := by omega
    have he' : hist'.getD m ([], []) = hist'[m] := List.getD_eq_getElem _ _ hm'
    have hsz' : (recEntryBits P).size hist'[m] ≤ s := by
      have := size_le_listSize_of_mem (recEntryBits P) (List.getElem_mem hm')
      omega
    have hfl' : (hist'.getD m ([], [])).1.length ≤ s := by
      rw [he']
      have h1 := length_le_listSize natBitEncoding hist'[m].1
      simp only [recEntryBits, prodBitEncoding_size] at hsz'
      omega
    have hgam : (listBitEncoding (listBitEncoding P.bitEncoding)).size (hist'.getD m ([], [])).2 ≤ s := by
      rw [he']
      simp only [recEntryBits, prodBitEncoding_size] at hsz'
      omega
    have hfl : (hist.getD m ([], [])).1.length ≤ s := by
      by_cases hmh : m < hist.length
      · rw [List.getD_eq_getElem _ _ hmh]
        have h1 : (recEntryBits P).size hist[m] ≤ s := by
          have := size_le_listSize_of_mem (recEntryBits P) (List.getElem_mem hmh)
          omega
        have h2 := length_le_listSize natBitEncoding hist[m].1
        simp only [recEntryBits, prodBitEncoding_size] at h1
        omega
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le _
    -- one bound for the coordinates of the level
    obtain ⟨DΓ, BΓ, hΓ, hDΓ, hBΓ⟩ := exists_lbd (P := P) (hist'.getD m ([], [])).2.flatten
    have htΓ := (tsz_flatten_le P (hist'.getD m ([], [])).2).trans
      (Nat.mul_le_mul_left (2 * P.dimension + 8) hgam)
    have hDΓ' : Nat.size DΓ ≤ convG P s := by unfold convG; omega
    have hBΓ' : Nat.size BΓ ≤ convG P s := by unfold convG; omega
    have hrowΓ : ∀ row ∈ (hist'.getD m ([], [])).2, LBd P DΓ BΓ row :=
      fun row hrow => ⟨hΓ.1, fun x hx => hΓ.2 x (List.mem_flatten.2 ⟨row, hrow, hx⟩)⟩
    have hZD : convZD P s (m + 1) = convZD P s m + (convG P s + Nat.size C) := by
      unfold convZD
      ring
    have hZB : convZB P s (m + 1) =
        convZB P s m + (convG P s + (s + 1) + Nat.size (P.dimension * P.dimension * S)) := by
      unfold convZB
      ring
    refine ⟨?_, fun row hrow => ?_⟩
    · simp only [convStep, List.length_map, List.length_range]
      omega
    · simp only [convStep, List.mem_map, List.mem_range] at hrow
      obtain ⟨c, -, rfl⟩ := hrow
      split_ifs with hc
      · refine ⟨by rw [length_lcomb]; omega, DΓ, BΓ, ?_, by omega, by omega⟩
        rw [lcomb_one]
        refine ⟨hΓ.1, fun x hx => ?_⟩
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨c', -, rfl⟩ := hx
        exact (rowBd_getD hrowΓ hΓ.1 0).getD c'
      · refine ⟨by rw [length_lcomb]; omega, ?_⟩
        set v := M.getD (((hist.getD m ([], [])).1.getD c 0 - 1) / d) [] with hv
        obtain ⟨Dv, Bv, hlv, hvl, hDv, hBv⟩ : ∃ Dv Bv : ℕ, LBd P Dv Bv v ∧ v.length ≤ s + 1 ∧
            Nat.size Dv ≤ convZD P s m ∧ Nat.size Bv ≤ convZB P s m := by
          by_cases hi : ((hist.getD m ([], [])).1.getD c 0 - 1) / d < M.length
          · have hmem : v ∈ M := by rw [hv, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
            obtain ⟨hlen, Dv, Bv, hl, hD, hB⟩ := hrowsM v hmem
            exact ⟨Dv, Bv, hl, hlen, hD, hB⟩
          · have hv0 : v = [] := by rw [hv, List.getD_eq_default _ _ (by omega)]
            refine ⟨1, 0, ⟨Nat.one_pos, fun x hx => by simp [hv0] at hx⟩, by simp [hv0], ?_, by simp⟩
            unfold convZD
            rw [Nat.size_one]
            omega
        have hb := lcomb_bd (hist'.getD m ([], [])).1.length v
          (fun e' => (hist'.getD m ([], [])).2.getD
            (candIdx d e' (((hist.getD m ([], [])).1.getD c 0 - 1) % d)) []) hlv hvl
          (fun e' => rowBd_getD hrowΓ hΓ.1 _) hΓ.1
        refine ⟨_, _, hb, ?_, ?_⟩
        · have h1 := size_mul_le' (Dv * DΓ) C
          have h2 := size_mul_le' Dv DΓ
          omega
        · have e1 : (s + 1) * (P.dimension * P.dimension * Bv * BΓ * S) =
              (s + 1) * ((P.dimension * P.dimension * S) * (Bv * BΓ)) := by ring
          rw [e1]
          have h1 := size_mul_le' (s + 1) ((P.dimension * P.dimension * S) * (Bv * BΓ))
          have h2 := size_mul_le' (P.dimension * P.dimension * S) (Bv * BΓ)
          have h3 := size_mul_le' Bv BΓ
          have h4 := size_le_self (s + 1)
          omega

/-! ## The cap -/

/-- The cap of the fold of the levels, for an input of encoded size `s`. -/
def convCap (s : ℕ) : ℕ :=
  2 * ((s + 1) * (2 * ((s + 1) * (2 * (P.dimension * (3 * (convZB P s s + convZD P s s + 1) + 4) + 1) + 1) + 1) +
    1) + 1)

/-- **Every state of the fold of the levels fits the cap.** -/
theorem convCap_le (hist hist' : List (Entry P.K)) (ζ : List P.K) {s : ℕ}
    (hs : (convInBits P).size ((hist, hist'), ζ) ≤ s) :
    ∀ m ≤ (convLevels hist hist' hist'.length).length,
      (listBitEncoding (listBitEncoding P.bitEncoding)).size
        (((convLevels hist hist' hist'.length).take m).foldl (convStep d) [[1]]) ≤ convCap P s := by
  intro m hm
  rw [length_convLevels] at hm
  obtain ⟨hlen, hrows⟩ := convSteps_bd P d hist hist' ζ hs m hm
  have hms : m ≤ s := by
    have h1 := length_le_listSize (recEntryBits P) hist'
    simp only [convInBits, recPairBits, prodBitEncoding_size] at hs
    omega
  have hZD : convZD P s m ≤ convZD P s s := by
    unfold convZD
    have := Nat.mul_le_mul_right (convG P s + Nat.size C) hms
    omega
  have hZB : convZB P s m ≤ convZB P s s := by
    unfold convZB
    have := Nat.mul_le_mul_right (convG P s + (s + 1) + Nat.size (P.dimension * P.dimension * S)) hms
    omega
  set F := 2 * (P.dimension * (3 * (convZB P s s + convZD P s s + 1) + 4) + 1) with hF
  refine (listBitEncoding_size_le _ _ (2 * ((s + 1) * (F + 1) + 1)) fun row hrow => ?_).trans ?_
  · obtain ⟨hrl, D, B, hl, hD, hB⟩ := hrows row hrow
    refine (listBitEncoding_size_le _ _ F fun x hx => ?_).trans ?_
    · refine (P.fieldSize_le_of_coordinateBound (hl.2 x hx)).trans ?_
      have h2 : 3 * (Nat.size B + Nat.size D + 1) + 4 ≤ 3 * (convZB P s s + convZD P s s + 1) + 4 := by omega
      have h3 := Nat.mul_le_mul_left P.dimension h2
      omega
    · have := Nat.mul_le_mul_right (F + 1) hrl
      omega
  · unfold convCap
    rw [← hF]
    have := Nat.mul_le_mul_right (2 * ((s + 1) * (F + 1) + 1) + 1) hlen
    omega

/-- **The polynomial of the cap of the fold of the levels** in the encoded size of the input. -/
def convCapPoly : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let c := fun n : ℕ => (Polynomial.C n : Polynomial ℕ)
  let g := c (2 * P.dimension + 8) * X + c 1
  let zD := c (tsz (P := P) [1] + 1) + X * (g + c (Nat.size C))
  let zB := c (tsz (P := P) [1] + 1) + X * (g + (X + c 1) + c (Nat.size (P.dimension * P.dimension * S)))
  c 2 * ((X + c 1) * (c 2 * ((X + c 1) * (c 2 * (c P.dimension * (c 3 * (zB + zD + c 1) + c 4) + c 1) + c 1) +
    c 1) + c 1) + c 1)

/-- The conversion cap polynomial takes the value `convCap P s` at `s`. -/
theorem convCapPoly_eval (s : ℕ) : (convCapPoly P).eval s = convCap P s := by
  simp only [convCapPoly, convCap, convZD, convZB, convG, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-! ## The change of coordinates -/

/-- The input of the capped fold: the cap from the encoded size, the rows `[[1]]` of level `0`, the levels. -/
def convInProgram : Program ((List (Entry P.K) × List (Entry P.K)) × List P.K)
    ((ℕ × List (List P.K)) × List (Entry P.K × Entry P.K)) (convInBits P)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding KLL) (convEvBits P)) :=
  (((fixedNaturalPolynomialEval (convCapPoly P)).comp (convSizeProgram P)).fanout
    (constant (convInBits P) KLL [[1]])).fanout (convLevelsProgram P)

/-- The conversion input program computes the input. -/
theorem convInProgram_run (hist hist' : List (Entry P.K)) (ζ : List P.K) :
    (convInProgram P).run ((hist, hist'), ζ) =
      (((convCapPoly P).eval ((convInBits P).size ((hist, hist'), ζ)), [[1]]), convLevels hist hist' hist'.length) := by
  simp only [convInProgram, Program.fanout_run, Program.comp_run, fixedNaturalPolynomialEval_run, convSizeProgram_run,
    constant_run, convLevelsProgram_run]

/-- The capped fold of the levels on its input. -/
def convCoreProgram : Program ((List (Entry P.K) × List (Entry P.K)) × List P.K) (ℕ × List (List P.K)) (convInBits P)
    (prodBitEncoding unaryNatBitEncoding KLL) :=
  (convFoldProgram P d).comp (convInProgram P)

/-- The conversion core program computes the conversion. -/
theorem convCoreProgram_run (hist hist' : List (Entry P.K)) (ζ : List P.K) :
    (convCoreProgram P d).run ((hist, hist'), ζ) =
      ((convCapPoly P).eval ((convInBits P).size ((hist, hist'), ζ)), convert d hist hist' hist'.length) := by
  rw [convCoreProgram, Program.comp_run, convInProgram_run, convert_eq_foldl]
  refine convFoldProgram_run P d _ _ _ fun m hm => ?_
  rw [convCapPoly_eval]
  exact convCap_le P d hist hist' ζ le_rfl m hm

/-- **The change of coordinates as a program** (Section 15): the combination of the rows of the last level with
the coordinates. -/
def convertP : Program ((List (Entry P.K) × List (Entry P.K)) × List P.K) (List P.K) (convInBits P) KL :=
  let RL := listBitEncoding (recEntryBits P)
  (lcombProgram P).comp (((lastFlagsProgram P).comp ((projectSecond RL RL).comp (projectFirst (recPairBits P) KL))).fanout
    ((projectSecond (recPairBits P) KL).fanout ((projectSecond unaryNatBitEncoding KLL).comp (convCoreProgram P d))))

/-- **The program returns the change of coordinates** for every input. -/
theorem convertProgram_run (hist hist' : List (Entry P.K)) (ζ : List P.K) :
    (convertP P d).run ((hist, hist'), ζ) = convertCoords d hist hist' hist'.length ζ := by
  simp only [convertP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, lastFlagsProgram_run,
    convCoreProgram_run, lcombProgram_run]
  rw [convertCoords, ← nAt_length_eq]

end Program

end CChain

end SymPlGH.Evaluation.Odd.Record
