module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ProductDensity
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WordAlgebra
public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinWords

/-!
# Coordinates of pins and of the graded identification on a word

Theorem 15.22 (`f(z) conj f(z') = Tr(b b^* r_z a a^* r_{z'})`, with the unnormalized
trace; pin convention).

* `pinsOf_ofFn`: the coordinate of the pins of a word, one slot per position, is the product of the
  entries of the pins.
* `pinsOf_mem`: the pins of a word are actual when the points are.
* `asg_bijective`: index tuples of a word are its assignments.
* `TR_range_eq_tauI`: the exponent of the graded identification read over the positions of the word
  is `tauI`.
* `tauI_eq_zero_of_even`: on a matrix unit that is even at every site the exponent vanishes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace RecordPins

open Moves Koszul GradedDensity Doubling WordDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The matrix unit at the site `j` of a coordinate of a word. -/
def getIdx : (ts : List (Fin S.types)) → WordSiteIdx S ts → (j : Fin ts.length) → SiteIdx S ts[j]
  | _ :: _, y, ⟨0, _⟩ => y.1
  | _ :: ts, y, ⟨j + 1, h⟩ => getIdx ts y.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The pair of coordinates of the density index of `(a, b)` at site `j` is `(asg a j, asg b j)`. -/
theorem getIdx_unitOf : ∀ {ts : List (Fin S.types)} (a b : SpinIdx S ts) (j : Fin ts.length),
    getIdx ts (unitOf a b) j = (asg a j, asg b j)
  | _ :: _, a, b, ⟨0, _⟩ => by
    simp [getIdx, unitOf, asg, idxList]; rfl
  | _ :: ts, a, b, ⟨j + 1, h⟩ => by
    have ih := getIdx_unitOf a.2 b.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩
    change getIdx ts (unitOf a.2 b.2) ⟨j, _⟩ = _
    rw [ih]
    rfl

variable {conj : L.K →+* L.K} {m : Fin S.types → ℕ}

/-- **The coordinate of the pins of a word**: the product of the entries of the pins. -/
theorem pinsOf_ofFn (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) {n : ℕ}
    (z : Fin n → Fin (Resolved.labelCount m)) :
    ∀ (ts : List (Fin S.types)) (σ : Fin ts.length → Fin n) (y : WordSiteIdx S ts),
    (Resolved.pinsOf q z ts (List.ofFn σ) : SiteTensor L S [] ts) y () =
      ∏ j : Fin ts.length, Resolved.pinVal q ts[j] (z (σ j)) (getIdx ts y j, ()) ()
  | [], _, _ => by simp [Resolved.pinsOf]
  | t :: ts, σ, y => by
    rw [List.ofFn_succ]
    have ih := pinsOf_ofFn q z ts (fun j => σ j.succ) y.2
    change Resolved.pinVal q t (z (σ 0)) (y.1, ()) () *
      (Resolved.pinsOf q z ts (List.ofFn fun j => σ j.succ) : SiteTensor L S [] ts) y.2 () =
        ∏ j : Fin (ts.length + 1), Resolved.pinVal q (t :: ts)[j] (z (σ j)) (getIdx (t :: ts) y j, ()) ()
    rw [ih, Fin.prod_univ_succ]
    rfl

/-- **The pins of a word are actual.** -/
theorem pinsOf_mem (P : ActualCollection L S conj) (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])
    (hq : ∀ t d, q t d ∈ P.actual [] [t]) {n : ℕ} (z : Fin n → Fin (Resolved.labelCount m)) :
    ∀ (ts : List (Fin S.types)) (pos : List (Fin n)),
    (Resolved.pinsOf q z ts pos : SiteTensor L S [] ts) ∈ P.actual [] ts
  | [], _ => P.id_mem []
  | t :: ts, [] => P.tensor_mem _ _ (P.unit_mem t) (pinsOf_mem P q hq z ts [])
  | t :: ts, i :: pos => by
    have h1 : (Resolved.pinVal q t (z i) : SiteTensor L S [] [t]) ∈ P.actual [] [t] := by
      unfold Resolved.pinVal
      split_ifs
      · exact hq _ _
      · exact P.unit_mem t
    exact P.tensor_mem (X := []) (Y := [t]) (X' := []) (Y' := ts) _ _ h1 (pinsOf_mem P q hq z ts pos)

/-! ### Index tuples are assignments -/

/-- The index list map is injective. -/
theorem idxList_injective : ∀ {w : List (Fin S.types)} (a a' : SpinIdx S w),
    idxList a = idxList a' → a = a'
  | [], _, _, _ => rfl
  | _ :: _, a, a', h => by
    simp only [idxList, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (idxList_injective a.2 a'.2 h.2)

/-- The number of spin indices of a word is the product of the spins of its sites. -/
theorem card_spinIdx : ∀ w : List (Fin S.types),
    Fintype.card (SpinIdx S w) = ∏ i : Fin w.length, S.spin w[i]
  | [] => rfl
  | t :: w => by
    change Fintype.card (Fin (S.spin t) × SpinIdx S w) = _
    rw [Fintype.card_prod, card_spinIdx w, Fintype.card_fin]
    exact (Fin.prod_univ_succ (fun i : Fin (w.length + 1) => S.spin (t :: w)[i])).symm

/-- The assignment map of a word is a bijection. -/
theorem asg_bijective (w : List (Fin S.types)) : Function.Bijective (asg (S := S) (w := w)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a a' h => idxList_injective a a' ?_, ?_⟩
  · apply List.ext_getElem (by rw [length_idxList, length_idxList])
    intro i h1 h2
    have hi : i < w.length := by rw [length_idxList] at h1; exact h1
    have := congrArg (fun x : Assignment w => (x ⟨i, hi⟩).val) h
    simpa [asg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this
  · rw [card_spinIdx, Fintype.card_pi]
    simp

/-! ### The exponent of the graded identification -/

/-- The sign exponent `τ` depends only on the parities at the listed positions. -/
theorem tauR_congr (q₁ q₂ r₁ r₂ : ℕ → ZMod 2) : ∀ l : List ℕ,
    (∀ p ∈ l, q₁ p = q₂ p) → (∀ p ∈ l, r₁ p = r₂ p) → tauR q₁ r₁ l = tauR q₂ r₂ l
  | [], _, _ => rfl
  | x :: l, hq, hr => by
    simp only [tauR]
    rw [tauR_congr q₁ q₂ r₁ r₂ l (fun p hp => hq p (List.mem_cons_of_mem _ hp))
      (fun p hp => hr p (List.mem_cons_of_mem _ hp))]
    congr 1
    congr 1
    refine List.map_congr_left fun y hy => ?_
    unfold gPair
    rw [hr x List.mem_cons_self, hq y (List.mem_cons_of_mem _ hy), hr y (List.mem_cons_of_mem _ hy)]

/-- On an increasing list the two forms of the sign exponent agree. -/
theorem TR_eq_tauR (q q' : ℕ → ZMod 2) : ∀ l : List ℕ, l.Pairwise (· < ·) → TR q q' l = tauR q q' l
  | [], _ => rfl
  | x :: l, h => by
    simp only [TR, tauR]
    rw [TR_eq_tauR q q' l (List.pairwise_cons.mp h).2]
    congr 1
    congr 1
    refine List.map_congr_left fun y hy => ?_
    unfold hPair
    have := Nat.lt_asymm ((List.pairwise_cons.mp h).1 y hy)
    simp [this]

/-- The sum of the shifted parities over a shifted range is the total parity. -/
theorem sum_parL_range' : ∀ (w : List (Fin S.types)) (s : ℕ) (a : SpinIdx S w),
    ((List.range' s w.length).map fun p => if s ≤ p then parL w (idxList a) (p - s) else 0).sum = tot a
  | [], _, _ => rfl
  | t :: w, s, a => by
    rw [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]
    have ih := sum_parL_range' w (s + 1) a.2
    have e : ((List.range' (s + 1) w.length).map fun p =>
        if s ≤ p then parL (t :: w) (idxList a) (p - s) else 0) =
        (List.range' (s + 1) w.length).map fun p =>
          if s + 1 ≤ p then parL w (idxList a.2) (p - (s + 1)) else 0 := by
      refine List.map_congr_left fun p hp => ?_
      have hp' : s + 1 ≤ p := (List.mem_range'_1.mp hp).1
      have hsp : s ≤ p := by omega
      obtain ⟨k, hk⟩ : ∃ k, p - s = k + 1 := ⟨p - (s + 1), by omega⟩
      have hk' : p - (s + 1) = k := by omega
      simp only [hsp, hp', ↓reduceIte, hk, hk', idxList, parL_cons_succ]
    rw [e, ih]
    simp [parL, idxList, tot]

/-- The sign exponent over a shifted range is the exponent of the pair of spin indices. -/
theorem tauR_range'_eq : ∀ (w : List (Fin S.types)) (s : ℕ) (a b : SpinIdx S w),
    tauR (fun p => if s ≤ p then parL w (idxList a) (p - s) else 0)
      (fun p => if s ≤ p then parL w (idxList b) (p - s) else 0) (List.range' s w.length) = tauI a b
  | [], _, _, _ => rfl
  | t :: w, s, a, b => by
    rw [List.length_cons, List.range'_succ]
    simp only [tauR]
    have shift : ∀ (c : SpinIdx S (t :: w)), ∀ p ∈ List.range' (s + 1) w.length,
        (if s ≤ p then parL (t :: w) (idxList c) (p - s) else 0) =
          (if s + 1 ≤ p then parL w (idxList c.2) (p - (s + 1)) else 0) := by
      intro c p hp
      have hp' : s + 1 ≤ p := (List.mem_range'_1.mp hp).1
      have hsp : s ≤ p := by omega
      obtain ⟨k, hk⟩ : ∃ k, p - s = k + 1 := ⟨p - (s + 1), by omega⟩
      have hk' : p - (s + 1) = k := by omega
      simp only [hsp, hp', ↓reduceIte, hk, hk', idxList, parL_cons_succ]
    rw [tauR_congr _ _ _ _ _ (shift a) (shift b), tauR_range'_eq w (s + 1) a.2 b.2]
    change _ = S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2
    congr 1
    have e1 : (if s ≤ s then parL (t :: w) (idxList b) (s - s) else 0) = S.parity t b.1.val := by
      simp [parL, idxList]
    unfold gPair
    beta_reduce
    rw [List.sum_map_mul_left, e1]
    congr 1
    rw [List.map_congr_left fun p hp => by rw [shift a p hp, shift b p hp], List.sum_map_add,
      sum_parL_range', sum_parL_range']

/-- **The exponent of the graded identification over the positions of the word.** -/
theorem TR_range_eq_tauI {w : List (Fin S.types)} (a b : SpinIdx S w) :
    TR (parityAt (asg a)) (parityAt (asg b)) (List.range w.length) = tauI a b := by
  rw [TR_eq_tauR _ _ _ List.pairwise_lt_range, List.range_eq_range', ← tauR_range'_eq w 0 a b]
  have h1 : ∀ c : SpinIdx S w,
      parityAt (asg c) = fun p => if 0 ≤ p then parL w (idxList c) (p - 0) else 0 := by
    intro c; funext p; simp [parityAt_asg]
  rw [h1 a, h1 b]

/-- If every site entry of a pair of spin indices is even, the two indices have the same total
    parity. -/
theorem tot_eq_of_even : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w),
    (∀ j, siteParity S (getIdx w (unitOf a b) j) = 0) → tot a = tot b
  | [], _, _, _ => rfl
  | t :: w, a, b, h => by
    have h0 := h ⟨0, by simp⟩
    change siteParity S ((a.1, b.1) : SiteIdx S t) = 0 at h0
    have ih := tot_eq_of_even a.2 b.2 fun j => h ⟨j.val + 1, by simp⟩
    change S.parity t a.1.val + tot a.2 = S.parity t b.1.val + tot b.2
    rw [ih]
    unfold siteParity at h0
    have : S.parity t a.1.val = S.parity t b.1.val := by
      have := congrArg (· + S.parity t b.1.val) h0
      simp only [zero_add] at this
      rw [← this, add_assoc]
      have two : ∀ x : ZMod 2, x + x = 0 := by decide
      rw [two, add_zero]
    rw [this]

/-- **The exponent vanishes on matrix units even at every site.** -/
theorem tauI_eq_zero_of_even : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w),
    (∀ j, siteParity S (getIdx w (unitOf a b) j) = 0) → tauI a b = 0
  | [], _, _, _ => rfl
  | t :: w, a, b, h => by
    have ht := tot_eq_of_even a.2 b.2 fun j => h ⟨j.val + 1, by simp⟩
    have ih := tauI_eq_zero_of_even a.2 b.2 fun j => h ⟨j.val + 1, by simp⟩
    change S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2 = 0
    rw [ih, ht]
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [two]; ring

end RecordPins

end SymPlGH.Evaluation.Odd.Overlap
