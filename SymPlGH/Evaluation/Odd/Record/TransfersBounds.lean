module

public import SymPlGH.Evaluation.Odd.Record.TransferProgram

/-!
# The bounds of the coordinates along a list of exchanges

See Theorem 15.20.

An exchange combines the coordinates with rows that depend only on the event: every row is a combination, with entries
of the exchange table or `1` as coefficients, of chains of the new record, and the chains are coordinates of one-letter
copies, of encoded size at most the cap of the copies (`size_chainOf_le`). So all rows of an event have one coordinate
bound whose binary sizes are polynomial in the encoded size of the event (`row_bd`), and along the exchanges the
coordinates keep one bound whose binary sizes grow additively (`trSteps_bd`): every state of the fold of the exchanges
fits a cap polynomial in the encoded size of the input (`trCap_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open scoped BigOperators

namespace CChain

/-! ## Lengths -/

section Lengths

variable (d : ℕ)

/-- Every row of the monomial table has length at most `N`. -/
theorem length_mem_monoTab {K : Type} (hist : List (Entry K)) : ∀ N, ∀ l ∈ monoTab d hist N, l.length ≤ N
  | 0, l, hl => by
    simp only [monoTab, List.mem_singleton] at hl
    simp [hl]
  | N + 1, l, hl => by
    simp only [monoTab, List.mem_map, List.mem_range] at hl
    obtain ⟨c, -, rfl⟩ := hl
    split_ifs
    · simp
    · have h : ((monoTab d hist N).getD (((sigAt hist N).getD c 0 - 1) / d) []).length ≤ N := by
        by_cases hi : ((sigAt hist N).getD c 0 - 1) / d < (monoTab d hist N).length
        · rw [List.getD_eq_getElem _ _ hi]
          exact length_mem_monoTab hist N _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]
          simp
      simp only [List.length_append, List.length_singleton]
      omega

/-- There are at most `d² + 1` exchange codes. -/
theorem length_exchCodes_le {K : Type} [CommRing K] (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (cd : List ℕ) :
    (exchCodes d E j cd).length ≤ d * d + 1 := by
  unfold exchCodes
  split_ifs
  · simp
  · rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    omega

/-- Every exchange code has one entry per code. -/
theorem length_mem_exchCodes {K : Type} [CommRing K] (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (cd : List ℕ) :
    ∀ t ∈ exchCodes d E j cd, t.2.length = cd.length := by
  intro t ht
  unfold exchCodes at ht
  split_ifs at ht
  · rw [List.mem_singleton] at ht
    subst ht
    simp
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at ht
    obtain ⟨h', -, g', -, rfl⟩ := ht
    simp

/-- Every default read of `l` lies in `0 :: l`. -/
theorem getD_mem_cons_zero {K : Type} [Zero K] (l : List K) (i : ℕ) : l.getD i 0 ∈ 0 :: l := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_cons_of_mem _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.mem_cons_self

/-- Every coefficient of an exchange code is `1`, `0` or a table entry. -/
theorem coeff_mem_exchCodes {K : Type} [Field K] (Et : List K) (j : ℕ) (cd : List ℕ) :
    ∀ t ∈ exchCodes d (fun g h h' g' => tabEC d Et (g + 1) (h + 1) h' g') j cd, t.1 ∈ 1 :: 0 :: Et := by
  intro t ht
  unfold exchCodes at ht
  split_ifs at ht
  · rw [List.mem_singleton] at ht
    subst ht
    exact List.mem_cons_self
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at ht
    obtain ⟨h', -, g', -, rfl⟩ := ht
    exact List.mem_cons_of_mem _ (getD_mem_cons_zero Et _)

end Lengths

/-! ## Sizes -/

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

local notation "C" => commonDenominator P.structureValues
local notation "S" => commonNumeratorBound P.structureValues
local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-- The size budget of an indicator list of weights. -/
def indSize : ℕ := 2 * (d * (P.bitEncoding.size 1 + P.bitEncoding.size 0 + 1) + 1)

/-- The size of the letter vector is bounded by the size of the word plus the indicator size. -/
theorem size_letterW_le (u : List P.K) (y : ℕ) :
    (listBitEncoding P.bitEncoding).size (letterW d u y) ≤ (listBitEncoding P.bitEncoding).size u + indSize P d := by
  unfold letterW
  split_ifs
  · omega
  · have h : (listBitEncoding P.bitEncoding).size (ind d (y - 1) : List P.K) ≤ indSize P d := by
      refine (listBitEncoding_size_le _ _ (P.bitEncoding.size 1 + P.bitEncoding.size 0) fun x hx => ?_).trans ?_
      · simp only [ind, List.mem_map, List.mem_range] at hx
        obtain ⟨g', -, rfl⟩ := hx
        split_ifs <;> omega
      · simp [ind, indSize]
    omega

/-- The size of the word `[0]` of a one-letter copy. -/
abbrev zeroWordSize : ℕ := (listBitEncoding natBitEncoding).size [0]

/-- The size of the chain copies is bounded linearly in the input size. -/
theorem size_chainCopies_le (ues : List (List P.K)) (cd : List ℕ) {s : ℕ}
    (hues : (listBitEncoding (listBitEncoding P.bitEncoding)).size ues ≤ s) :
    (listBitEncoding (copyBits P)).size (chainCopies d ues cd) ≤
      2 * (cd.length * (s + indSize P d + 2 * zeroWordSize + 2) + 1) := by
  have h2 := two_le_listSize (listBitEncoding P.bitEncoding) ues
  refine (listBitEncoding_size_le _ _ (s + indSize P d + 2 * zeroWordSize + 1) fun x hx => ?_).trans ?_
  · simp only [chainCopies, List.mem_map, List.mem_range] at hx
    obtain ⟨k, -, rfl⟩ := hx
    have hu : (listBitEncoding P.bitEncoding).size (ues.getD k []) ≤ s := by
      by_cases hk : k < ues.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact (size_le_listSize_of_mem _ (List.getElem_mem hk)).trans hues
      · rw [List.getD_eq_default _ _ (by omega)]
        have : (listBitEncoding P.bitEncoding).size ([] : List P.K) = 2 := by
          simp [listBitEncoding_size, listEncodingTokenCount]
        omega
    have hw := size_letterW_le P d (ues.getD k []) (cd.getD k 0)
    have hz : zeroWordSize = (listBitEncoding natBitEncoding).size [0] := rfl
    simp only [copyBits, prodBitEncoding_size]
    omega
  · simp only [length_chainCopies]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)

/-- The size of the chain is bounded by the size of the copies input. -/
theorem size_chainOf_le (hist : List (Entry P.K)) (ues : List (List P.K)) (cd : List ℕ) :
    (listBitEncoding P.bitEncoding).size (chainOf d hist ues cd) ≤
      (copiesCapPoly P d).eval ((copiesInBits P).size (hist, chainCopies d ues cd)) := by
  have hst := copiesCap_le P d hist (chainCopies d ues cd) le_rfl _ le_rfl
  rw [List.take_length] at hst
  have hfold := foldl_copyEvents d hist (fun i => ((chainCopies d ues cd).getD i ([], [])).1.length)
    (fun i => ((chainCopies d ues cd).getD i ([], [])).2) [1] (chainCopies d ues cd).length
  rw [chainOf, ← hfold]
  set Y := (copyEvents hist (fun i => ((chainCopies d ues cd).getD i ([], [])).1.length)
    (fun i => ((chainCopies d ues cd).getD i ([], [])).2) (chainCopies d ues cd).length).foldl
      (fun Y e => evStep d e Y) [[1]] with hY
  have h2 := two_le_listSize (listBitEncoding P.bitEncoding) Y
  by_cases h0 : 0 < Y.length
  · rw [List.getD_eq_getElem _ _ h0]
    exact (size_le_listSize_of_mem _ (List.getElem_mem h0)).trans hst
  · rw [List.getD_eq_default _ _ (by omega)]
    have : (listBitEncoding P.bitEncoding).size ([] : List P.K) = 2 := by
      simp [listBitEncoding_size, listEncodingTokenCount]
    omega

/-- The copies cap polynomial is monotone. -/
theorem copiesCapPoly_mono {s s' : ℕ} (h : s ≤ s') : (copiesCapPoly P d).eval s ≤ (copiesCapPoly P d).eval s' := by
  rw [copiesCapPoly_eval, copiesCapPoly_eval]
  unfold copyCap copyZ copySD copySB
  gcongr

/-- The monomial table is bounded by the size of the history. -/
theorem length_monoTab_le (hist : List (Entry P.K)) :
    ∀ N, (monoTab d hist N).length ≤ (listBitEncoding (recEntryBits P)).size hist + 1
  | 0 => by simp [monoTab]
  | N + 1 => by
    simp only [monoTab, List.length_map, List.length_range]
    show (hist.getD N ([], [])).1.length ≤ _
    rcases Nat.lt_or_ge N hist.length with hk | hk
    · have hmem : hist.getD N ([], []) ∈ hist := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem hk
      have h1 := size_le_listSize_of_mem (recEntryBits P) hmem
      have h2 := length_le_listSize natBitEncoding (hist.getD N ([], [])).1
      simp only [prodBitEncoding_size] at h1
      omega
    · rw [List.getD_eq_default _ _ hk]
      simp

/-- The last flags are bounded by the size of the history. -/
theorem length_lastFlags_le (hist : List (Entry P.K)) :
    (lastFlags hist).length ≤ (listBitEncoding (recEntryBits P)).size hist + 1 := by
  rw [← nAt_length_eq]
  rcases Nat.eq_zero_or_pos hist.length with h0 | h0
  · rw [h0]
    simp [nAt]
  · obtain ⟨N, hN⟩ : ∃ N, hist.length = N + 1 := ⟨hist.length - 1, by omega⟩
    rw [hN]
    show (hist.getD N ([], [])).1.length ≤ _
    have hk : N < hist.length := by omega
    have hmem : hist.getD N ([], []) ∈ hist := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    have h1 := size_le_listSize_of_mem (recEntryBits P) hmem
    have h2 := length_le_listSize natBitEncoding (hist.getD N ([], [])).1
    simp only [prodBitEncoding_size] at h1
    omega

/-! ## The bound of the rows of an exchange -/

/-- The polynomial of the encoded size of the input of a chain of an event of encoded size `s`. -/
def qchPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + Polynomial.C 2 *
    (Polynomial.X * (Polynomial.X + Polynomial.C (indSize P d + 2 * zeroWordSize + 2)) + Polynomial.C 1)

/-- The polynomial `qchPoly` evaluates to the stated bound. -/
theorem qchPoly_eval (s : ℕ) :
    (qchPoly P d).eval s = 2 * s + 1 + 2 * (s * (s + (indSize P d + 2 * zeroWordSize + 2)) + 1) := by
  simp only [qchPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- The polynomial of the encoded size of a chain of an event of encoded size `s`. -/
def chainSizePoly : Polynomial ℕ := (copiesCapPoly P d).comp (qchPoly P d)

/-- The encoded size budget of all chains of an event of encoded size `s`. -/
def allChainsSize (s : ℕ) : ℕ := 2 * ((s + 2) * (d * d + 1) * ((chainSizePoly P d).eval s + 1) + 1)

/-- The extra encoded size of the coefficients `1` and `0` before an exchange table. -/
def coeffExtra : ℕ := 2 * (P.bitEncoding.size 1 + P.bitEncoding.size 0 + 2)

/-- The binary size budget of the denominator of the rows of an event of encoded size `s`. -/
def rowD (s : ℕ) : ℕ :=
  (2 * P.dimension + 8) * (s + coeffExtra P) + 1 + ((2 * P.dimension + 8) * allChainsSize P d s + 1) + Nat.size C

/-- The binary size budget of the numerator bound of the rows of an event of encoded size `s`. -/
def rowB (s : ℕ) : ℕ :=
  Nat.size (d * d + 1) + Nat.size (P.dimension * P.dimension * S) + ((2 * P.dimension + 8) * (s + coeffExtra P) + 1) +
    ((2 * P.dimension + 8) * allChainsSize P d s + 1)

/-- The rows of an exchange. -/
def trRow (hist' hist'' : List (Entry P.K)) (ues : List (List P.K)) (Et : List P.K) (j c : ℕ) : List P.K :=
  vsum (nAt hist'' hist''.length) ((exchCodes d (fun g h h' g' => tabEC d Et (g + 1) (h + 1) h' g') j
    ((monoTab d hist' hist''.length).getD c [])).map fun t => (t.1, chainOf d hist'' ues t.2))

/-- The transfer step is the transfer of its event data. -/
theorem trStep_eq (ζ : List P.K) (ev : TrEv P.K) :
    trStep d ζ ev = lcomb (nAt ev.1.2 ev.1.2.length) ζ (trRow P d ev.1.1 ev.1.2 ev.2.1 ev.2.2.1 ev.2.2.2) := rfl

/-- **All rows of an exchange have one coordinate bound** with binary sizes polynomial in the encoded size of the
event. -/
theorem row_bd (hist' hist'' : List (Entry P.K)) (ues : List (List P.K)) (Et : List P.K) (j : ℕ) {s : ℕ}
    (h1 : (listBitEncoding (recEntryBits P)).size hist' ≤ s) (h2 : (listBitEncoding (recEntryBits P)).size hist'' ≤ s)
    (h3 : (listBitEncoding (listBitEncoding P.bitEncoding)).size ues ≤ s)
    (h4 : (listBitEncoding P.bitEncoding).size Et ≤ s) :
    ∃ DR BR : ℕ, 0 < DR ∧ (∀ c, LBd P DR BR (trRow P d hist' hist'' ues Et j c)) ∧ Nat.size DR ≤ rowD P d s ∧
      Nat.size BR ≤ rowB P d s := by
  classical
  have hC : 0 < C := commonDenominator_pos _
  set E' : ℕ → ℕ → ℕ → ℕ → P.K := fun g h h' g' => tabEC d Et (g + 1) (h + 1) h' g' with hE'
  set tab := monoTab d hist' hist''.length with htab
  set allCh := (List.range (tab.length + 1)).flatMap fun c =>
    (exchCodes d E' j (tab.getD c [])).map fun t => chainOf d hist'' ues t.2 with hall
  obtain ⟨Dch, Bch, hch, hDch, hBch⟩ := exists_lbd allCh.flatten
  obtain ⟨Dk, Bk, hk, hDk, hBk⟩ := exists_lbd (1 :: 0 :: Et)
  -- every chain of every row is among the chains of the event
  have hmemCh : ∀ c, ∀ t ∈ exchCodes d E' j (tab.getD c []), chainOf d hist'' ues t.2 ∈ allCh := by
    intro c t ht
    have hc : ∃ c' < tab.length + 1, tab.getD c [] = tab.getD c' [] := by
      by_cases hct : c < tab.length
      · exact ⟨c, by omega, rfl⟩
      · exact ⟨tab.length, by omega, by rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ le_rfl]⟩
    obtain ⟨c', hc', hcc⟩ := hc
    rw [hcc] at ht
    exact List.mem_flatMap.mpr ⟨c', List.mem_range.mpr hc', List.mem_map.mpr ⟨t, ht, rfl⟩⟩
  have hKl : (listBitEncoding P.bitEncoding).size (1 :: 0 :: Et) ≤ s + coeffExtra P := by
    simp only [listBitEncoding_size, listEncodingTokenCount, coeffExtra] at h4 ⊢
    omega
  have htk := (tsz_le_size (1 :: 0 :: Et)).trans (Nat.mul_le_mul_left (2 * P.dimension + 8) hKl)
  have hAll : (listBitEncoding (listBitEncoding P.bitEncoding)).size allCh ≤ allChainsSize P d s := by
    refine (listBitEncoding_size_le _ _ ((chainSizePoly P d).eval s) fun ch hch' => ?_).trans ?_
    · obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.mp hch'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc'
      refine (size_chainOf_le P d hist'' ues t.2).trans ?_
      rw [chainSizePoly, Polynomial.eval_comp]
      refine copiesCapPoly_mono P d ?_
      rw [qchPoly_eval]
      have hlt2 : t.2.length ≤ s := by
        rw [length_mem_exchCodes d E' j _ t ht]
        by_cases hct : c < tab.length
        · rw [List.getD_eq_getElem _ _ hct]
          have := length_mem_monoTab d hist' hist''.length _ (List.getElem_mem hct)
          have := length_le_listSize (recEntryBits P) hist''
          omega
        · rw [List.getD_eq_default _ _ (by omega)]
          simp
      have hcc := size_chainCopies_le P d ues t.2 h3
      have hin : (copiesInBits P).size (hist'', chainCopies d ues t.2) =
          2 * (listBitEncoding (recEntryBits P)).size hist'' + 1 +
            (listBitEncoding (copyBits P)).size (chainCopies d ues t.2) := by
        simp only [copiesInBits, prodBitEncoding_size]
      have hm := Nat.mul_le_mul_right (s + (indSize P d + 2 * zeroWordSize + 2)) hlt2
      rw [hin]
      nlinarith
    · have hlen : allCh.length ≤ (s + 2) * (d * d + 1) := by
        rw [hall, List.length_flatMap]
        have hb : ∀ c ∈ List.range (tab.length + 1),
            ((exchCodes d E' j (tab.getD c [])).map fun t => chainOf d hist'' ues t.2).length ≤ d * d + 1 := by
          intro c _
          rw [List.length_map]
          exact length_exchCodes_le d E' j _
        have hsum := List.sum_le_sum (l := List.range (tab.length + 1))
          (f := fun c => ((exchCodes d E' j (tab.getD c [])).map fun t => chainOf d hist'' ues t.2).length)
          (g := fun _ => d * d + 1) hb
        simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul] at hsum
        have htl := length_monoTab_le P d hist' hist''.length
        rw [← htab] at htl
        calc _ ≤ (tab.length + 1) * (d * d + 1) := by simpa [Function.comp] using hsum
          _ ≤ (s + 2) * (d * d + 1) := Nat.mul_le_mul_right _ (by omega)
      unfold allChainsSize
      have := Nat.mul_le_mul_right ((chainSizePoly P d).eval s + 1) hlen
      omega
  have htc := (tsz_flatten_le P allCh).trans (Nat.mul_le_mul_left (2 * P.dimension + 8) hAll)
  refine ⟨Dk * Dch * C, (d * d + 1) * (P.dimension * P.dimension * Bk * Bch * S),
    Nat.mul_pos (Nat.mul_pos hk.1 hch.1) hC, fun c => ⟨Nat.mul_pos (Nat.mul_pos hk.1 hch.1) hC, fun x hx => ?_⟩, ?_, ?_⟩
  · -- the entries of a row
    simp only [trRow, vsum, List.mem_map, List.mem_range] at hx
    obtain ⟨c'', -, rfl⟩ := hx
    rw [← hE', ← htab]
    have hterm : ∀ y ∈ ((exchCodes d E' j (tab.getD c [])).map fun t => (t.1, chainOf d hist'' ues t.2)).map
        (fun t => t.1 * t.2.getD c'' 0),
        P.CoordinateBound (Dk * Dch * C) (P.dimension * P.dimension * Bk * Bch * S) y := by
      intro y hy
      simp only [List.map_map, List.mem_map] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      have hcoef := hk.2 t.1 (coeff_mem_exchCodes d Et j _ t ht)
      have hent : P.CoordinateBound Dch Bch ((chainOf d hist'' ues t.2).getD c'' 0) := by
        by_cases hi : c'' < (chainOf d hist'' ues t.2).length
        · rw [List.getD_eq_getElem _ _ hi]
          exact hch.2 _ (List.mem_flatten.mpr ⟨_, hmemCh c t ht, List.getElem_mem hi⟩)
        · rw [List.getD_eq_default _ _ (by omega)]
          exact P.coordinateBound_zero _ _ hch.1
      exact hcoef.mul P hent
    have hsum := coordinateBound_listSum (Nat.mul_pos (Nat.mul_pos hk.1 hch.1) hC) _ hterm
    refine hsum.mono_numerator P (Nat.mul_le_mul_right _ ?_)
    simp only [List.length_map]
    exact length_exchCodes_le d E' j _
  · -- the denominator
    have hs1 := size_mul_le' (Dk * Dch) C
    have hs2 := size_mul_le' Dk Dch
    unfold rowD
    omega
  · -- the numerator bound
    have e1 : (d * d + 1) * (P.dimension * P.dimension * Bk * Bch * S) =
        (d * d + 1) * ((P.dimension * P.dimension * S) * (Bk * Bch)) := by ring
    rw [e1]
    have hs1 := size_mul_le' (d * d + 1) ((P.dimension * P.dimension * S) * (Bk * Bch))
    have hs2 := size_mul_le' (P.dimension * P.dimension * S) (Bk * Bch)
    have hs3 := size_mul_le' Bk Bch
    unfold rowB
    omega

end CChain

end SymPlGH.Evaluation.Odd.Record
