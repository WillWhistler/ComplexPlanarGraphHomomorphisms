module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CycleTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The overlap of a canonical cycle as the trace of a word in a fixed table

See Lemma 10.8.

The padded matrices of a path are indexed by the steps of the path (`padPath_eq_map`). For a
canonical cycle, the matrix at step `i` depends only on a letter from a fixed finite alphabet
(`PairLetter`): whether the step is of the first list, the sign exponent of the first step, the
reversed-spinor index of the block and the two site types of the step. So the overlap of the cycle
is the trace of the product of the letter word of the cycle in the fixed table `pairLetterTable`
(`overlapValue_cycleRaw_eq_trace`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The padded path is the list of padded matrices of the edges. -/
theorem padPath_eq_map {K : Type} [CommRing K] (n : ℕ) : ∀ (t : Fin S.types) (ts : List (Fin S.types))
    (fs : List (ℕ → ℕ → K)) (last : ℕ), fs.length = ts.length + 1 →
    padPath (S := S) n (S.spin t) fs ts last =
      (List.range fs.length).map fun i =>
        padMatrix n (S.spin ((t :: ts).getD i t))
          (if h : i < ts.length then S.spin ts[i] else last) (fs.getD i fun _ _ => 0)
  | t, [], [f], last, _ => by simp [padPath]
  | t, [], [], _, h => by simp at h
  | t, [], _ :: _ :: _, _, h => by simp at h
  | t, _ :: _, [], _, h => by simp at h
  | t, t' :: ts, f :: fs, last, h => by
    have ih := padPath_eq_map n t' ts fs last (by simpa using h)
    rw [padPath, ih]
    show _ = List.map _ (List.range (fs.length + 1))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hfs : fs.length = ts.length + 1 := by simpa using h
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < (t' :: ts).length := by simp at hi ⊢; omega
    simp only [Function.comp_apply, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi']
    congr 1
    by_cases hts : i < ts.length
    · simp [hts]
    · simp [hts]

/-- The letters of the canonical cycles: first-list step, sign exponent of the first step, the
reversed-spinor index and the two site types of the step. -/
abbrev PairLetter (m T : ℕ) := Bool × Bool × Fin (m + m) × Fin T × Fin T

/-- **The fixed table of the letters**: the padded matrix of the spinor coordinates of the step,
conjugated on the second list, with the sign `(-1)^{p(a) e}` on the first list. -/
def pairLetterTable (spinors : SpinorList L S) (conj : L.K →+* L.K) (n : ℕ)
    (ℓ : PairLetter spinors.size S.types) : Matrix (Fin n) (Fin n) L.K :=
  padMatrix n (S.spin ℓ.2.2.2.1) (S.spin ℓ.2.2.2.2)
    (if ℓ.1 then fun a b => signOf L (S.parity ℓ.2.2.2.1 a * (if ℓ.2.1 then 1 else 0)) *
        (reversedSpinors spinors).coeff ℓ.2.2.1 [a, b]
      else fun a b => conj ((reversedSpinors spinors).coeff ℓ.2.2.1 [a, b]))

/-- The parities of the reversed spinor list. -/
def parR {m : ℕ} (par : Fin m → ZMod 2) : Fin (m + m) → ZMod 2 := Fin.addCases par par

/-- The bit of the sign of the first step of a cycle: `Π + 1 = 1`. -/
def cycleSignBit {m : ℕ} (A : List (Block m)) (order : List ℕ) (d : Fin (m + m))
    (par : Fin m → ZMod 2) (cyc : List ℕ) : Bool :=
  decide (((List.range (cyc.length / 2)).map fun j =>
    parR par (cycleIdx A order 1 d (cyc.getD (2 * j) 0))).sum + 1 = 1)

/-- **The letter word of a cycle.** -/
def cycleWord {m : ℕ} (A B : List (Block m)) (order : List ℕ) (d : Fin (m + m))
    (par : Fin m → ZMod 2) (u : List (Fin S.types)) (t₀ : Fin S.types) (cyc : List ℕ) :
    List (PairLetter m S.types) :=
  (List.range cyc.length).map fun i =>
    (decide (i % 2 = 0), decide (i = 0) && cycleSignBit A order d par cyc,
      (if i % 2 = 0 then cycleIdx A order 1 d (cyc.getD i 0) else cycleIdx B order 0 d (cyc.getD i 0)),
      u.getD (cyc.getD i 0) t₀, u.getD (cyc.getD ((i + 1) % cyc.length) 0) t₀)

/-- The sign of `z · 0` is one. -/
theorem signOf_zero_mul (z : ZMod 2) : signOf L (z * 0) = 1 := by simp [signOf]

/-- **The overlap of a canonical cycle is the trace of its letter word.** -/
theorem overlapValue_cycleRaw_eq_trace (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    {A B : List (Block spinors.size)} (order : List ℕ) (d : Fin (spinors.size + spinors.size))
    {u : List (Fin S.types)} (t₀ : Fin S.types) {cyc : List ℕ} (hc : 0 < cyc.length)
    (hev : cyc.length % 2 = 0) (hlt : ∀ p ∈ cyc, p < u.length)
    (hv : OverlapValid (reversedSpinors spinors) (cycleRaw A B order d u cyc))
    (n : ℕ) (hn : ∀ t, S.spin t ≤ n) :
    overlapValue (reversedSpinors spinors) conj (cycleRaw A B order d u cyc) =
      Matrix.trace (((cycleWord A B order d par u t₀ cyc).map (pairLetterTable spinors conj n)).prod) := by
  set k := cyc.length / 2 with hk
  have hk0 : 0 < k := by omega
  have hlen2 : cyc.length = 2 * k := by omega
  set cw := cyc.filterMap fun p => u[p]?
  have hcw : cw.length = cyc.length := length_filterMap_getElem? cyc hlt
  obtain ⟨t₁, ts, hts⟩ : ∃ t ts, cw = t :: ts := by
    rcases h : cw with _ | ⟨t, ts⟩
    · rw [h] at hcw; simp at hcw; omega
    · exact ⟨t, ts, rfl⟩
  have htslen : ts.length + 1 = 2 * k := by
    have := hcw; rw [hts] at this; simp at this; omega
  have hpar' : ParityTable (reversedSpinors spinors) (parR par) := parityTable_reversed spinors hpar
  have h1 := overlapValue_cycle (reversedSpinors spinors) conj hpar' hk0
    (fun j => cycleIdx A order 1 d (cyc.getD (2 * j) 0)) (fun j => cycleIdx B order 0 d (cyc.getD (2 * j + 1) 0))
    (cw := cw) hv
  change overlapValue (reversedSpinors spinors) conj (cw, _, _) = _
  rw [h1, hts]
  rw [sum_cycleTerm_eq_trace (reversedSpinors spinors) conj t₁ ts _ hk0 htslen _ _ n (fun t _ => hn t)]
  congr 2
  rw [padPath_eq_map n t₁ ts _ _ (by simp [cycleFuns]; omega)]
  have hlenF : (cycleFuns (reversedSpinors spinors) conj t₁
      (∑ j : Fin k, parR par (cycleIdx A order 1 d (cyc.getD (2 * j) 0)))
      (fun j : Fin k => cycleIdx A order 1 d (cyc.getD (2 * j) 0))
      (fun j : Fin k => cycleIdx B order 0 d (cyc.getD (2 * j + 1) 0))).length = cyc.length := by
    simp [cycleFuns, hlen2]
  rw [hlenF]
  unfold cycleWord
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < cyc.length := List.mem_range.mp hi
  have hget : ∀ j, j < cyc.length → (t₁ :: ts).getD j t₁ = u.getD (cyc.getD j 0) t₀ := by
    intro j h
    have hp : cyc[j] < u.length := hlt _ (List.getElem_mem h)
    rw [← hts, List.getD_eq_getElem?_getD, filterMap_getElem? cyc hlt j, List.getElem?_eq_getElem h,
      Option.bind_some, List.getElem?_eq_getElem hp, Option.getD_some,
      List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ hp]
  have hcwi := hget i hi'
  have ht₁ : t₁ = u.getD (cyc.getD 0 0) t₀ := by simpa using hget 0 hc
  have hcol : (if h : i < ts.length then S.spin ts[i] else S.spin t₁) =
      S.spin (u.getD (cyc.getD ((i + 1) % cyc.length) 0) t₀) := by
    split_ifs with h
    · have h2 := hget (i + 1) (by omega)
      rw [Nat.mod_eq_of_lt (by omega : i + 1 < cyc.length), ← h2]
      simp [h]
    · have : i + 1 = cyc.length := by omega
      rw [this, Nat.mod_self, ← ht₁]
  have hrow : S.spin ((t₁ :: ts).getD i t₁) = S.spin (u.getD (cyc.getD i 0) t₀) := by rw [hcwi]
  rw [getD_cycleFuns _ _ _ _ _ _ (by omega)]
  unfold pairLetterTable
  simp only
  rw [hrow, hcol]
  congr 1
  unfold cycleFun
  have hik : i / 2 < k := by omega
  simp only [hik, ↓reduceDIte]
  by_cases he : i % 2 = 0
  · simp only [he, ↓reduceIte, decide_true]
    have hidx : (⟨i / 2, hik⟩ : Fin k) = ⟨i / 2, hik⟩ := rfl
    have h2i : 2 * (i / 2) = i := by omega
    funext a b
    simp only [h2i]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, decide_true, Bool.true_and, cycleSignBit]
      congr 1
      rw [← ht₁]
      congr 1
      have hs : (∑ j : Fin k, parR par (cycleIdx A order 1 d (cyc.getD (2 * ↑j) 0))) =
          ((List.range k).map fun j => parR par (cycleIdx A order 1 d (cyc.getD (2 * j) 0))).sum := by
        rw [list_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => parR par
          (cycleIdx A order 1 d (cyc.getD (2 * j) 0))) k]
      rw [hs]
      generalize ((List.range k).map fun j => parR par (cycleIdx A order 1 d (cyc.getD (2 * j) 0))).sum = z
      congr 1
      fin_cases z <;> rfl
    · simp only [h0, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
      rw [signOf_zero_mul, one_mul]
  · simp only [he, ↓reduceIte, decide_false, Bool.false_eq_true]
    have h2i : 2 * (i / 2) + 1 = i := by omega
    funext a b
    simp only [h2i]

end SymPlGH.Evaluation.Odd.Overlap
