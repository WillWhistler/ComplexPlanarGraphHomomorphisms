module

public import SymPlGH.Evaluation.Odd.Record.CopiesProgram

/-!
# The coordinates after a bounded exchange, from codes and chains of copies

See Section 12.

The coordinates after a bounded exchange (`transfer`) read every flagged member of the old word as a monomial, exchange
two of its letters and read the terms in the chain of the new word. Here the monomials are their letter codes, read
from the flags (`monoTab`), the exchange acts on the codes (`exchCodes`, `exch_codes`),
and the coordinates of a monomial in the chain of the new word are the coordinates of a list of one-letter copies,
one for each position, with the unit expansion or the indicator of the member as expansion (`chainOf`, `chainOf_eq`,
through `copyCoords_one`). So the transfer is `transferL` (`transferL_eq`), and a list of exchanges is the fold of
`trStep` over its events (`foldl_trStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

namespace CChain

/-! ## The codes of monomials -/

section Codes

variable {K : Type} [CommRing K] (d : ℕ)

/-- The code of a letter of a monomial: `0` for the unit, `g + 1` for the member `g`. -/
def optCode : Option ℕ → ℕ
  | none => 0
  | some g => g + 1

/-- The codes of the first `k` options are their option codes. -/
theorem codes_eq (μ : List (Option ℕ)) (k : ℕ) :
    codes μ k = (List.range k).map fun i => optCode (μ.getD i none) := by
  unfold codes
  refine List.map_congr_left fun i _ => ?_
  cases μ.getD i none <;> rfl

/-- There are `k` codes. -/
theorem length_codes (μ : List (Option ℕ)) (k : ℕ) : (codes μ k).length = k := by
  simp [codes]

/-- The `i`-th code is the option code of the `i`-th option. -/
theorem codes_getD (μ : List (Option ℕ)) {k i : ℕ} (hi : i < k) : (codes μ k).getD i 0 = optCode (μ.getD i none) := by
  rw [codes_eq, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- Setting an option sets its code. -/
theorem codes_set (μ : List (Option ℕ)) {k i : ℕ} (y : Option ℕ) (hiμ : i < μ.length) :
    codes (μ.set i y) k = (codes μ k).set i (optCode y) := by
  rw [codes_eq, codes_eq]
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  split_ifs with hn
  · subst hn
    rw [List.getD_eq_getElem _ _ (by simpa using hiμ), List.getElem_set_self]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hn]

/-- **The bounded exchange on codes**: the exchange table at the members of the positions `j`, `j + 1` when both
letters are members, the plain exchange when one of them is a unit. -/
def exchCodes (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (cd : List ℕ) : List (K × List ℕ) :=
  if cd.getD j 0 * cd.getD (j + 1) 0 = 0 then
    [(1, (cd.set j (cd.getD (j + 1) 0)).set (j + 1) (cd.getD j 0))]
  else (List.range d).flatMap fun h' => (List.range d).map fun g' =>
    (E (cd.getD j 0 - 1) (cd.getD (j + 1) 0 - 1) h' g', (cd.set j (h' + 1)).set (j + 1) (g' + 1))

/-- **The exchange of a monomial read on codes.** -/
theorem exch_codes (E : ℕ → ℕ → ℕ → ℕ → K) (j N : ℕ) (μ : List (Option ℕ)) (hμ : μ.length = N)
    (hj : j + 1 < N) :
    (exch d E j μ).map (fun t => (t.1, codes t.2 N)) = exchCodes d E j (codes μ N) := by
  have hj0 : j < μ.length := by omega
  have hj1 : j + 1 < μ.length := by omega
  have hc0 := codes_getD μ (k := N) (i := j) (by omega)
  have hc1 := codes_getD μ (k := N) (i := j + 1) hj
  have hset : ∀ y y' : Option ℕ, codes ((μ.set j y).set (j + 1) y') N =
      ((codes μ N).set j (optCode y)).set (j + 1) (optCode y') := by
    intro y y'
    rw [codes_set _ y' (by rw [List.length_set]; exact hj1), codes_set _ y hj0]
  unfold exch exchCodes
  rw [hc0, hc1]
  rcases hg : μ.getD j none with _ | g <;> rcases hh : μ.getD (j + 1) none with _ | h
  · simp only [List.map_cons, List.map_nil, optCode, Nat.zero_mul, ↓reduceIte, hset]
  · simp only [List.map_cons, List.map_nil, optCode, Nat.zero_mul, ↓reduceIte, hset]
  · simp only [List.map_cons, List.map_nil, optCode, Nat.mul_zero, ↓reduceIte, hset]
  · simp only [optCode, Nat.mul_eq_zero, Nat.add_one_ne_zero, or_self, ↓reduceIte, Nat.add_sub_cancel,
      List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun h' _ => List.map_congr_left fun g' _ => ?_
    simp only [Function.comp, hset, optCode]

end Codes

/-! ## Chains as copies of one letter -/

section Chains

variable {K : Type} [Field K] (d : ℕ) (hist : List (Entry K))

/-- With unit step sizes, the level of `n` is `n`. -/
theorem lvl_one : ∀ n, lvl (fun _ => 1) 0 n = n
  | 0 => rfl
  | n + 1 => by rw [lvl, lvl_one n]

/-- The level depends only on the step sizes below `n`. -/
theorem lvl_congr {r r' : ℕ → ℕ} (p₀ : ℕ) : ∀ n, (∀ i < n, r i = r' i) → lvl r p₀ n = lvl r' p₀ n
  | 0, _ => rfl
  | n + 1, h => by
    rw [lvl, lvl, lvl_congr p₀ n fun i hi => h i (by omega), h n (by omega)]

/-- The copy coordinates depend only on the data below `n`. -/
theorem copiesCoords_congr {r r' : ℕ → ℕ} {β β' : ℕ → List K} (p₀ : ℕ) (ζ₀ : List K) :
    ∀ n, (∀ i < n, r i = r' i) → (∀ i < n, β i = β' i) →
      copiesCoords d hist r β p₀ ζ₀ n = copiesCoords d hist r' β' p₀ ζ₀ n
  | 0, _, _ => rfl
  | n + 1, hr, hβ => by
    rw [copiesCoords, copiesCoords, copiesCoords_congr p₀ ζ₀ n (fun i hi => hr i (by omega))
      (fun i hi => hβ i (by omega)), lvl_congr p₀ n (fun i hi => hr i (by omega)), hr n (by omega), hβ n (by omega)]

/-- **A copy of one letter is one step with letter weights**: its expansion is the list of weights. -/
theorem copyCoords_one (k : ℕ) (β ζ : List K) (hβ : β.length = d) (hd : 0 < d) :
    copyCoords d hist k 1 β ζ = wStep d β (sigAt hist k) (gamAt hist k) ζ := by
  have hY : (copyInit β ζ).length / d = 1 := by
    simp [copyInit, hβ, Nat.div_self hd]
  show (copyStep d hist (k + 0) (copyInit β ζ)).getD 0 [] = _
  rw [copyStep, hY]
  simp only [List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
  unfold vadd wStep
  have hn : nAt hist (k + 0 + 1) = (sigAt hist k).length := rfl
  rw [hn]
  refine List.map_congr_left fun c hc => ?_
  have hc' : c < nAt hist (k + 0 + 1) := List.mem_range.mp hc
  rw [List.map_map, list_sum_range, list_sum_range, hβ]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg' : g < β.length := by rw [hβ]; exact Finset.mem_range.mp hg
  simp only [Function.comp]
  rw [stepV, getD_lcomb _ _ hc', list_sum_range, Finset.mul_sum]
  have hget : (copyInit β ζ).getD g [] = ζ.map (β.getD g 0 * ·) := by
    rw [copyInit, List.getD_eq_getElem _ _ (by simpa using hg'), List.getElem_map, List.getD_eq_getElem _ _ hg']
  rw [hget, List.length_map]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : e < ζ.length := Finset.mem_range.mp he
  rw [List.getD_eq_getElem _ _ (by simpa using he'), List.getElem_map, List.getD_eq_getElem _ _ he']
  ring

/-- The indicator vector has length `d`. -/
theorem length_ind (g : ℕ) : (ind d g : List K).length = d := by simp [ind]

/-- **A chain along codes is a list of copies of one letter.** -/
theorem chainFrom_eq_copies (ue : ℕ → List K) (cd : List ℕ) (hd : 0 < d)
    (hw : ∀ k < cd.length, (letterW d (ue (k + 1)) (cd.getD k 0)).length = d) :
    ∀ n ≤ cd.length, chainFrom d hist ue 0 (cd.take n) [1] =
      copiesCoords d hist (fun _ => 1) (fun k => letterW d (ue (k + 1)) (cd.getD k 0)) 0 [1] n
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < cd.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, chainFrom_append,
      chainFrom_eq_copies ue cd hd hw n (by omega)]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), Nat.zero_add]
    rw [copiesCoords, lvl_one, copyCoords_one d hist n _ _ (hw n hlt) hd, List.getD_eq_getElem _ _ hlt]

/-- The one-letter copies of a chain along the codes `cd`, with the unit expansions `ues`. -/
def chainCopies (ues : List (List K)) (cd : List ℕ) : List (List ℕ × List K) :=
  (List.range cd.length).map fun k => ([0], letterW d (ues.getD k []) (cd.getD k 0))

/-- There is one chain copy per code. -/
theorem length_chainCopies (ues : List (List K)) (cd : List ℕ) : (chainCopies d ues cd).length = cd.length := by
  simp [chainCopies]

/-- **The chain along the codes `cd`**, as the coordinates of its one-letter copies. -/
def chainOf (ues : List (List K)) (cd : List ℕ) : List K :=
  copiesCoords d hist (fun i => ((chainCopies d ues cd).getD i ([], [])).1.length)
    (fun i => ((chainCopies d ues cd).getD i ([], [])).2) 0 [1] (chainCopies d ues cd).length

/-- The chain is the copy coordinates of the unit lists. -/
theorem chainOf_eq (ues : List (List K)) (cd : List ℕ) (hd : 0 < d)
    (hw : ∀ k < cd.length, (letterW d (ues.getD k []) (cd.getD k 0)).length = d) :
    chainOf d hist ues cd = chainFrom d hist (fun k => ues.getD (k - 1) []) 0 cd [1] := by
  have hc := chainFrom_eq_copies d hist (fun k => ues.getD (k - 1) []) cd hd
    (fun k hk => by simpa using hw k hk) cd.length le_rfl
  rw [List.take_length] at hc
  rw [hc, chainOf, length_chainCopies]
  refine copiesCoords_congr d hist 0 [1] cd.length (fun i hi => ?_) (fun i hi => ?_)
  · rw [chainCopies, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    rfl
  · rw [chainCopies, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    simp

end Chains

/-! ## The transfer -/

section Transfer

variable {K : Type} [Field K] (d : ℕ)

/-- **The coordinates after a bounded exchange**, from the codes of the flagged members of the old word and the chains
of the terms in the new word. -/
def transferL (hist' hist'' : List (Entry K)) (ues : List (List K)) (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ)
    (ζ : List K) : List K :=
  lcomb (nAt hist'' hist''.length) ζ fun c =>
    vsum (nAt hist'' hist''.length) ((exchCodes d E j ((monoTab d hist' hist''.length).getD c [])).map fun t =>
      (t.1, chainOf d hist'' ues t.2))

/-- The letter vector of a word of length `d` has length `d`. -/
theorem length_letterW {u : List K} (hu : u.length = d) (y : ℕ) : (letterW d u y).length = d := by
  unfold letterW
  split_ifs
  · exact hu
  · exact length_ind d _

/-- **`transferL` is the transfer** (Section 15), when the flags are within range, the coordinates are those of
flagged members, the exchange is inside the word and the unit expansions have one entry for each member. -/
theorem transferL_eq (hist' hist'' : List (Entry K)) (ues : List (List K)) (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ)
    (ζ : List K) (hd : 0 < d) (hf : ∀ k, ∀ c < nAt hist' (k + 1), (sigAt hist' k).getD c 0 < 1 + nAt hist' k * d)
    (hζ : ζ.length ≤ nAt hist' hist''.length) (hj : j + 1 < hist''.length)
    (hue : ∀ k < hist''.length, (ues.getD k []).length = d) :
    transferL d hist' hist'' ues E j ζ =
      transfer d hist' hist'' (fun k => ues.getD (k - 1) []) E j hist''.length ζ := by
  unfold transferL transfer lcomb
  refine List.map_congr_left fun c'' _ => congrArg List.sum (List.map_congr_left fun e he => ?_)
  have he' : e < nAt hist' hist''.length := lt_of_lt_of_le (List.mem_range.mp he) hζ
  dsimp only
  rw [monoTab_getD d hist' hd hf hist''.length e he', ← exch_codes d E j hist''.length _
    (length_decN d hist' _ e) hj, List.map_map]
  congr 3
  refine List.map_congr_left fun t ht => ?_
  have hval := validMono_exch d E j (decN d hist' hist''.length e) (validMono_decN d hist' hd _ e) t ht
  simp only [Function.comp]
  rw [chainOf_eq d hist'' ues _ hd (fun k hk => length_letterW d (hue k (by rwa [length_codes] at hk)) _),
    ← coordsN_eq_chainFrom d hist'' _ t.2 hval.1]

/-- The exchange table of a pair of letters, read from a list at the codes `c₁ = g + 1`, `c₂ = h + 1` of the two
members and the new members `h'`, `g'`. -/
def tabEC (Et : List K) (c₁ c₂ h' g' : ℕ) : K := Et.getD (((c₁ * (d + 1) + c₂) * d + h') * d + g') 0

/-- An event of a list of exchanges: the records of the old and of the new word, the unit expansions of the letters
of the new word, the exchange table and the position of the exchange. -/
abbrev TrEv (K : Type) := (List (Entry K) × List (Entry K)) × (List (List K) × (List K × ℕ))

/-- **One exchange.** -/
def trStep (ζ : List K) (ev : TrEv K) : List K :=
  transferL d ev.1.1 ev.1.2 ev.2.1 (fun g h h' g' => tabEC d ev.2.2.1 (g + 1) (h + 1) h' g') ev.2.2.2 ζ

/-- The coordinates depend only on the unit lists used. -/
theorem coordsN_congr_ue (hist : List (Entry K)) (ue ue' : ℕ → List K) (μ : List (Option ℕ)) :
    ∀ k, (∀ i < k, ue (i + 1) = ue' (i + 1)) → coordsN d hist ue μ k = coordsN d hist ue' μ k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := coordsN_congr_ue hist ue ue' μ k fun i hi => h i (by omega)
    unfold coordsN
    rw [ih, h k (by omega)]

/-- The exchange depends only on the table entries used. -/
theorem exch_congr_E (E E' : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (μ : List (Option ℕ)) (hμ : ValidMono d μ)
    (hE : ∀ g h h' g', g < d → h < d → h' < d → g' < d → E g h h' g' = E' g h h' g') :
    exch d E j μ = exch d E' j μ := by
  unfold exch
  rcases hg : μ.getD j none with _ | g <;> rcases hh : μ.getD (j + 1) none with _ | h
  · rfl
  · rfl
  · rfl
  · have hg' : g < d := hμ g (mem_of_getD_eq_some hg)
    have hh' : h < d := hμ h (mem_of_getD_eq_some hh)
    simp only
    refine List.flatMap_congr fun h' hh'' => List.map_congr_left fun g' hg'' => ?_
    rw [hE g h h' g' hg' hh' (List.mem_range.mp hh'') (List.mem_range.mp hg'')]

/-- The transfer depends on the unit expansions only at the levels of the word and on the exchange table only at
members. -/
theorem transfer_congr (hist' hist'' : List (Entry K)) (ue₁ ue₂ : ℕ → List K) (E₁ E₂ : ℕ → ℕ → ℕ → ℕ → K) (j N : ℕ)
    (ζ : List K) (hd : 0 < d) (hue : ∀ k < N, ue₁ (k + 1) = ue₂ (k + 1))
    (hE : ∀ g h h' g', g < d → h < d → h' < d → g' < d → E₁ g h h' g' = E₂ g h h' g') :
    transfer d hist' hist'' ue₁ E₁ j N ζ = transfer d hist' hist'' ue₂ E₂ j N ζ := by
  unfold transfer
  congr 1
  funext c
  rw [exch_congr_E d E₁ E₂ j _ (validMono_decN d hist' hd N c) hE]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [coordsN_congr_ue d hist'' ue₁ ue₂ t.2 N hue]

/-- **The fold of the exchanges is the list of transfers** (Section 15), for records of words of one length `N` whose
flags are within range, exchanges inside the words, unit expansions and exchange tables read from the events. -/
theorem foldl_trStep (hist : ℕ → List (Entry K)) (ues : ℕ → List (List K)) (Et : ℕ → List K) (j : ℕ → ℕ)
    (ue : ℕ → ℕ → List K) (E : ℕ → ℕ → ℕ → ℕ → ℕ → K) (N : ℕ) (ζ₀ : List K) (n : ℕ) (hd : 0 < d)
    (hN : ∀ t < n, (hist (t + 1)).length = N)
    (hue : ∀ t < n, ∀ k < N, ue (t + 1) (k + 1) = (ues t).getD k [] ∧ ((ues t).getD k []).length = d)
    (hE : ∀ t < n, ∀ g h h' g', g < d → h < d → h' < d → g' < d →
      E t g h h' g' = tabEC d (Et t) (g + 1) (h + 1) h' g')
    (hf : ∀ t < n, ∀ k, ∀ c < nAt (hist t) (k + 1), (sigAt (hist t) k).getD c 0 < 1 + nAt (hist t) k * d)
    (hj : ∀ t < n, j t + 1 < N) (hζ₀ : ζ₀.length ≤ nAt (hist 0) N) :
    ∀ m ≤ n, ((List.range m).map fun t => (((hist t, hist (t + 1)), (ues t, (Et t, j t))) : TrEv K)).foldl
      (trStep d) ζ₀ = transfers d ue hist E j N ζ₀ m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.foldl_append,
      foldl_trStep hist ues Et j ue E N ζ₀ n hd hN hue hE hf hj hζ₀ m (by omega)]
    have hmn : m < n := by omega
    have hlen : (transfers d ue hist E j N ζ₀ m).length ≤ nAt (hist m) N := by
      cases m with
      | zero => exact hζ₀
      | succ m' => exact (length_transfer d _ _ _ _ _ _ _).le
    show trStep d (transfers d ue hist E j N ζ₀ m) ((hist m, hist (m + 1)), (ues m, (Et m, j m))) =
      transfer d (hist m) (hist (m + 1)) (ue (m + 1)) (E m) (j m) N (transfers d ue hist E j N ζ₀ m)
    unfold trStep
    dsimp only
    rw [transferL_eq d (hist m) (hist (m + 1)) (ues m) _ (j m) _ hd (hf m hmn) (by rw [hN m hmn]; exact hlen)
      (by rw [hN m hmn]; exact hj m hmn) (fun k hk => (hue m hmn k (by rw [hN m hmn] at hk; exact hk)).2), hN m hmn]
    exact transfer_congr d _ _ _ _ _ _ (j m) N _ hd (fun k hk => (hue m hmn k hk).1.symm)
      (fun g h h' g' hg hh hh' hg' => (hE m hmn g h h' g' hg hh hh' hg').symm)

end Transfer

end CChain

end SymPlGH.Evaluation.Odd.Record
