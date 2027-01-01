module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.PlacedValue

/-!
# The norm test is the squared norm of the partial overlap

See Section 15.

**Theorem** (`overlapValue_normRaw`). For homogeneous spinors and a valid input with product states
`a`, `b` on a word `w`, and `j ≤ |w|`,
`overlap(normRaw x j) = Σ_{X,Y} u_j(X,Y) conj u_j(X,Y)`, `u_j(X,Y) = Σ_x conj b(x Y) a(x X)` over the
lists of letters `x` of the first `j` sites and `X, Y` of the others.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The crossing pairs of two placed lists. -/
theorem crossR_map (q : ℕ → ZMod 2) (f₁ f₂ : ℕ → ℕ) (l₁ l₂ : List ℕ) :
    crossR q (l₁.map f₁) (l₂.map f₂) =
      (l₁.map fun p => (l₂.map fun p' => if f₂ p' < f₁ p then q (f₁ p) * q (f₂ p') else 0).sum).sum := by
  simp only [crossR, List.map_map]
  rfl

/-- The sum of the parities of a list of letters over the positions satisfying `P`. -/
def parSum (w : List (Fin S.types)) (s : List ℕ) (P : ℕ → Prop) [DecidablePred P] : ZMod 2 :=
  ((List.range w.length).map fun p => if P p then parL w s p else 0).sum

/-- The letters of a block of a valid assignment have the parities of the assignment and are valid. -/
theorem blockLetters (w : List (Fin S.types)) (s : List ℕ) (hs : s ∈ Factor.validLists w) :
    ∀ (ps : List ℕ) (ts : List (Fin S.types)), ps.map (fun p => w[p]?) = ts.map some →
      letterParities S ts (ps.map fun p => s.getD p 0) = ps.map (parL w s) ∧
        Doubling.ValidLetters ts (ps.map fun p => s.getD p 0)
  | [], [], _ => ⟨rfl, List.Forall₂.nil⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨ih1, ih2⟩ := blockLetters w s hs ps ts hps
    obtain ⟨lt, rfl⟩ : ∃ lt : p < w.length, w[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp; exact ⟨hp.1, hp.2⟩
    have m := (Factor.mem_validLists w s).mp hs
    have hsl : p < s.length := by rw [m.1]; exact lt
    refine ⟨?_, List.Forall₂.cons ?_ ih2⟩
    · simp only [List.map_cons, letterParities, List.zipWith_cons_cons, List.cons.injEq]
      exact ⟨by simp [parL, lt], ih1⟩
    · show s.getD p 0 < S.spin w[p]
      rw [List.getD_eq_getElem _ _ hsl]
      exact m.2 p hsl lt

/-- **Homogeneity of a product state**: two nonzero coordinates have the same total parity. -/
theorem parity_eq_of_ne_zero (spinors : SpinorList L S) (homog : Doubling.Homogeneous spinors)
    {w : List (Fin S.types)} {bl : List (Block spinors.size)} (cover : BlocksCover spinors w bl)
    {s s' : List ℕ} (hs : s ∈ Factor.validLists w) (hs' : s' ∈ Factor.validLists w)
    (h : productValueL spinors w bl s ≠ 0) (h' : productValueL spinors w bl s' ≠ 0) :
    parSum w s (fun _ => True) = parSum w s' (fun _ => True) := by
  have hperm := Doubling.positions_perm_range spinors cover
  have key : ∀ t : List ℕ, parSum w t (fun _ => True) = (bl.map fun β => (β.2.map (parL w t)).sum).sum := by
    intro t
    unfold parSum
    simp only [ite_true]
    rw [← (hperm.map _).sum_eq, sum_positions]
  rw [key, key]
  congr 1
  refine List.map_congr_left fun β hβ => ?_
  have fitβ := cover.1.2 β hβ
  obtain ⟨e1, v1⟩ := blockLetters w s hs β.2 _ fitβ
  obtain ⟨e2, v2⟩ := blockLetters w s' hs' β.2 _ fitβ
  have c1 : spinors.coeff β.1 (β.2.map fun p => s.getD p 0) ≠ 0 := by
    intro h0; apply h; unfold productValueL
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, h0⟩), mul_zero]
  have c2 : spinors.coeff β.1 (β.2.map fun p => s'.getD p 0) ≠ 0 := by
    intro h0; apply h'; unfold productValueL
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, h0⟩), mul_zero]
  have := homog β.1 _ _ v1 v2 c1 c2
  rwa [e1, e2] at this

/-! ### Letters of the word `A A B B` -/

/-- Reading a concatenation before the length of the first part reads the first part. -/
theorem getD_append_lt (x X : List ℕ) {p : ℕ} (h : p < x.length) : (x ++ X).getD p 0 = x.getD p 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

/-- Reading a concatenation after the first part reads the second part. -/
theorem getD_append_ge (x X : List ℕ) {p : ℕ} (h : x.length ≤ p) :
    (x ++ X).getD p 0 = X.getD (p - x.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

/-- Reading a concatenation reads the first list inside its length and the second list after it. -/
theorem get_d2 (x X : List ℕ) (q : ℕ) :
    (x ++ X).getD q 0 = if q < x.length then x.getD q 0 else X.getD (q - x.length) 0 := by
  split_ifs with h
  · exact getD_append_lt x X h
  · exact getD_append_ge x X (by omega)

/-- Pulling back along a placement recovers the corresponding prefix and suffix. -/
theorem pull_placeN {j n : ℕ} (hj : j ≤ n) (x₁ x₂ X Y : List ℕ) (h₁ : x₁.length = j) (h₂ : x₂.length = j)
    (hX : X.length = n - j) (hY : Y.length = n - j) (cA cB : ℕ) (hA : cA < 2) (hB : cB < 2) :
    pull n (placeN j n cA cB) (x₁ ++ x₂ ++ X ++ Y) =
      (if cA = 0 then x₁ else x₂) ++ (if cB = 0 then X else Y) := by
  have hlen : (pull n (placeN j n cA cB) (x₁ ++ x₂ ++ X ++ Y)).length = n := by simp [pull]
  apply List.ext_getElem
  · rw [hlen]; split_ifs <;> simp [h₁, h₂, hX, hY] <;> omega
  intro p hp1 hp2
  have hp : p < n := by rw [hlen] at hp1; exact hp1
  rw [← List.getD_eq_getElem _ 0 hp1, ← List.getD_eq_getElem _ 0 hp2, getD_pull _ _ _ hp]
  clear hp1 hp2 hlen
  simp only [get_d2, List.length_append, h₁, h₂, hX]
  unfold placeN
  interval_cases cA <;> interval_cases cB <;> (try simp only [↓reduceIte, h₁]) <;>
    split_ifs <;> first | contradiction | omega | (congr 1; omega)

/-! ### Parities of the regions -/

/-- The parity sum over all positions splits into the positions before `j` and from `j` on. -/
theorem parSum_split (w : List (Fin S.types)) (s : List ℕ) (j : ℕ) :
    parSum w s (fun _ => True) = parSum w s (· < j) + parSum w s (j ≤ ·) := by
  unfold parSum
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : p < j
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

/-- The parity sum before `j` depends only on the prefix. -/
theorem parSum_A (w : List (Fin S.types)) {j : ℕ} (x X X' : List ℕ) (hx : x.length = j) :
    parSum w (x ++ X) (· < j) = parSum w (x ++ X') (· < j) := by
  unfold parSum
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : p < j
  · simp only [h, ↓reduceIte, parL, getD_append_lt _ _ (by omega : p < x.length)]
  · simp [h]

/-- The parity sum from `j` on depends only on the suffix. -/
theorem parSum_B (w : List (Fin S.types)) {j : ℕ} (x x' X : List ℕ) (hx : x.length = j) (hx' : x'.length = j) :
    parSum w (x ++ X) (j ≤ ·) = parSum w (x' ++ X) (j ≤ ·) := by
  unfold parSum
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : j ≤ p
  · simp only [h, ↓reduceIte, parL, getD_append_ge _ _ (by omega : x.length ≤ p),
      getD_append_ge _ _ (by omega : x'.length ≤ p), hx, hx']
  · simp [h]

/-- The parity at a placed position is the parity read through the placement. -/
theorem parL_placed {w W : List (Fin S.types)} {f : ℕ → ℕ} (hW : ∀ p, p < w.length → W[f p]? = w[p]?)
    (y : List ℕ) {p : ℕ} (hp : p < w.length) : parL W y (f p) = parL w (pull w.length f y) p := by
  have e := hW p hp
  have hfW : f p < W.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at e
    rw [List.getElem?_eq_getElem hp] at e; simp at e
  have e' : W[f p] = w[p] := by
    rw [List.getElem?_eq_getElem hfW, List.getElem?_eq_getElem hp] at e; exact Option.some.inj e
  have gp := getD_pull w.length f y hp
  simp only [List.getD_eq_getElem?_getD] at gp
  simp [parL, hfW, hp, e', gp]

/-- **Crossing pairs of two placed covering lists** as a sum over the positions. -/
theorem crossR_placed (q : ℕ → ZMod 2) (f₁ f₂ : ℕ → ℕ) {n : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : l₁.Perm (List.range n)) (h₂ : l₂.Perm (List.range n)) :
    crossR q (l₁.map f₁) (l₂.map f₂) =
      ((List.range n).map fun p => ((List.range n).map fun p' =>
        if f₂ p' < f₁ p then q (f₁ p) * q (f₂ p') else 0).sum).sum := by
  rw [crossR_map, (h₁.map _).sum_eq]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  exact (h₂.map _).sum_eq

/-- A double sum of a product with independent conditions factors into the product of the two
    conditional sums. -/
theorem sum_sum_cond (n : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (A B : ℕ → ZMod 2) :
    ((List.range n).map fun p => ((List.range n).map fun p' =>
      if P p ∧ Q p' then A p * B p' else 0).sum).sum =
    ((List.range n).map fun p => if P p then A p else 0).sum *
      ((List.range n).map fun p' => if Q p' then B p' else 0).sum := by
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p' _ => ?_
  by_cases hp : P p <;> by_cases hq : Q p' <;> simp [hp, hq]

/-- Each placement is strictly increasing. -/
theorem placeN_strictMono {j n cA cB : ℕ} (hA : cA < 2) : StrictMono (placeN j n cA cB) := by
  intro p q hpq
  unfold placeN
  interval_cases cA <;> split_ifs <;> omega

/-- The crossing pairs of two placed covering lists, when the crossing condition is a product. -/
theorem cross_eval (spinors : SpinorList L S) {w W : List (Fin S.types)} {bl₁ bl₂ : List (Block spinors.size)}
    (c₁ : BlocksCover spinors w bl₁) (c₂ : BlocksCover spinors w bl₂) {f₁ f₂ : ℕ → ℕ}
    (hW₁ : ∀ p, p < w.length → W[f₁ p]? = w[p]?) (hW₂ : ∀ p, p < w.length → W[f₂ p]? = w[p]?)
    (y : List ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hcond : ∀ p p', p < w.length → p' < w.length → (f₂ p' < f₁ p ↔ P p ∧ Q p')) :
    crossR (parL W y) ((positions bl₁).map f₁) ((positions bl₂).map f₂) =
      parSum w (pull w.length f₁ y) P * parSum w (pull w.length f₂ y) Q := by
  rw [crossR_placed _ _ _ (Doubling.positions_perm_range spinors c₁)
    (Doubling.positions_perm_range spinors c₂)]
  unfold parSum
  rw [← sum_sum_cond]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  congr 1
  refine List.map_congr_left fun p' hp' => ?_
  have h1 := List.mem_range.mp hp
  have h2 := List.mem_range.mp hp'
  rw [parL_placed hW₁ y h1, parL_placed hW₂ y h2]
  simp only [hcond p p' h1 h2]

/-- Valid assignments of a word have its length. -/
theorem length_of_mem {u : List (Fin S.types)} {s : List ℕ} (h : s ∈ Factor.validLists u) :
    s.length = u.length := ((Factor.mem_validLists u s).mp h).1

/-- **One term of the norm test**: the Koszul signs and the twist cancel by homogeneity. -/
theorem norm_term (spinors : SpinorList L S) (conj : L.K →+* L.K) (homog : Doubling.Homogeneous spinors)
    {raw : RawProductPair S spinors.size} (valid : OverlapValid spinors raw) {j : ℕ} (hj : j ≤ raw.1.length)
    {x₁ x₂ X Y : List ℕ} (h₁ : x₁ ∈ Factor.validLists (raw.1.take j)) (h₂ : x₂ ∈ Factor.validLists (raw.1.take j))
    (hX : X ∈ Factor.validLists (raw.1.drop j)) (hY : Y ∈ Factor.validLists (raw.1.drop j)) :
    conj (productValueL (twistSpinors spinors) (normRaw spinors raw j).1 (normRaw spinors raw j).2.2
        (x₁ ++ x₂ ++ X ++ Y)) *
      productValueL (twistSpinors spinors) (normRaw spinors raw j).1 (normRaw spinors raw j).2.1
        (x₁ ++ x₂ ++ X ++ Y) =
    conj (productValueL spinors raw.1 raw.2.1 (x₂ ++ X)) * conj (productValueL spinors raw.1 raw.2.2 (x₁ ++ Y)) *
      (productValueL spinors raw.1 raw.2.1 (x₁ ++ X) * productValueL spinors raw.1 raw.2.2 (x₂ ++ Y)) := by
  set n := raw.1.length
  have l₁ : x₁.length = j := by rw [length_of_mem h₁]; simp; omega
  have l₂ : x₂.length = j := by rw [length_of_mem h₂]; simp; omega
  have lX : X.length = n - j := by rw [length_of_mem hX]; simp [n]
  have lY : Y.length = n - j := by rw [length_of_mem hY]; simp [n]
  have hW : ∀ cA cB, cA < 2 → cB < 2 → ∀ p, p < n → (normRaw spinors raw j).1[placeN j n cA cB p]? = raw.1[p]? :=
    fun cA cB hA hB p hp => normWord_get raw.1 hj cA cB hA hB p hp
  have pl : ∀ cA cB, cA < 2 → cB < 2 → pull n (placeN j n cA cB) (x₁ ++ x₂ ++ X ++ Y) =
      (if cA = 0 then x₁ else x₂) ++ (if cB = 0 then X else Y) :=
    fun cA cB hA hB => pull_placeN hj x₁ x₂ X Y l₁ l₂ lX lY cA cB hA hB
  set y := x₁ ++ x₂ ++ X ++ Y
  set a := productValueL spinors raw.1 raw.2.1
  set b := productValueL spinors raw.1 raw.2.2
  -- the kets
  have ket : productValueL (twistSpinors spinors) (normRaw spinors raw j).1 (normRaw spinors raw j).2.1 y =
      signOf L (parSum raw.1 (x₁ ++ X) (j ≤ ·) * parSum raw.1 (x₂ ++ Y) (· < j)) * a (x₁ ++ X) *
        (signOf L (parSum raw.1 (x₂ ++ Y) (· < j)) * b (x₂ ++ Y)) := by
    change productValueL _ _ (raw.2.1.map (placeBlock spinors (fun _ => false) (placeN j n 0 0)) ++
      raw.2.2.map (placeBlock spinors (fun p => decide (p < j)) (placeN j n 1 1))) y = _
    rw [productValueL_append', positions_placed, positions_placed,
      cross_eval spinors valid.1 valid.2 (hW 0 0 (by omega) (by omega)) (hW 1 1 (by omega) (by omega)) y
        (j ≤ ·) (· < j) (fun p p' hp hp' => by unfold placeN; split_ifs <;> omega),
      productValueL_placed spinors _ (placeN_strictMono (by omega)) valid.1.1 (hW 0 0 (by omega) (by omega)),
      productValueL_placed spinors _ (placeN_strictMono (by omega)) valid.2.1 (hW 1 1 (by omega) (by omega)),
      pl 0 0 (by omega) (by omega), pl 1 1 (by omega) (by omega)]
    simp only [↓reduceIte, one_ne_zero, Bool.false_eq_true]
    have z0 : ((positions raw.2.1).map fun p => (0 : ZMod 2)).sum = 0 := by simp
    have twist : ((positions raw.2.2).map fun p => if decide (p < j) = true then
        parL raw.1 (x₂ ++ Y) p else 0).sum = parSum raw.1 (x₂ ++ Y) (· < j) := by
      unfold parSum
      rw [(List.Perm.map _ (Doubling.positions_perm_range spinors valid.2)).sum_eq]
      simp
    rw [z0, twist]
    simp only [signOf, ↓reduceIte, one_mul]
    rfl
  have bra : productValueL (twistSpinors spinors) (normRaw spinors raw j).1 (normRaw spinors raw j).2.2 y =
      signOf L (parSum raw.1 (x₂ ++ X) (fun _ => True) * parSum raw.1 (x₁ ++ Y) (· < j)) * a (x₂ ++ X) *
        b (x₁ ++ Y) := by
    change productValueL _ _ (raw.2.1.map (placeBlock spinors (fun _ => false) (placeN j n 1 0)) ++
      raw.2.2.map (placeBlock spinors (fun _ => false) (placeN j n 0 1))) y = _
    rw [productValueL_append', positions_placed, positions_placed,
      cross_eval spinors valid.1 valid.2 (hW 1 0 (by omega) (by omega)) (hW 0 1 (by omega) (by omega)) y
        (fun _ => True) (· < j) (fun p p' hp hp' => by unfold placeN; split_ifs <;> simp <;> omega),
      productValueL_placed spinors _ (placeN_strictMono (by omega)) valid.1.1 (hW 1 0 (by omega) (by omega)),
      productValueL_placed spinors _ (placeN_strictMono (by omega)) valid.2.1 (hW 0 1 (by omega) (by omega)),
      pl 1 0 (by omega) (by omega), pl 0 1 (by omega) (by omega)]
    simp only [↓reduceIte, one_ne_zero, Bool.false_eq_true, List.map_const', List.sum_replicate,
      smul_zero, signOf, one_mul]
    rfl
  rw [ket, bra]
  have memw : ∀ x Z, x ∈ Factor.validLists (raw.1.take j) → Z ∈ Factor.validLists (raw.1.drop j) →
      x ++ Z ∈ Factor.validLists raw.1 := by
    intro x Z hx hZ
    have := validLists_append_mem hx hZ
    rwa [List.take_append_drop] at this
  by_cases hz : a (x₁ ++ X) = 0 ∨ a (x₂ ++ X) = 0
  · rcases hz with hz | hz <;> simp [hz]
  push Not at hz
  have hpar := parity_eq_of_ne_zero spinors homog valid.1 (memw _ _ h₁ hX) (memw _ _ h₂ hX) hz.1 hz.2
  rw [parSum_split _ _ j, parSum_split _ _ j, parSum_B raw.1 x₁ x₂ X l₁ l₂] at hpar
  have hA : parSum raw.1 (x₁ ++ X) (· < j) = parSum raw.1 (x₂ ++ X) (· < j) := add_right_cancel hpar
  have e1 : parSum raw.1 (x₂ ++ Y) (· < j) = parSum raw.1 (x₂ ++ X) (· < j) := parSum_A raw.1 x₂ Y X l₂
  have e2 : parSum raw.1 (x₁ ++ Y) (· < j) = parSum raw.1 (x₁ ++ X) (· < j) := parSum_A raw.1 x₁ Y X l₁
  rw [parSum_split _ _ j, parSum_B raw.1 x₂ x₁ X l₂ l₁, e1, e2, ← hA]
  have key : ∀ π B : ZMod 2, (π + B) * π + B * π + π = 0 := by decide
  have hs : ∀ e₁ e₂ e₃ : ZMod 2, e₁ + e₂ + e₃ = 0 →
      conj (signOf L e₁) * signOf L e₂ * signOf L e₃ = 1 := by
    intro e₁ e₂ e₃ h
    rw [Doubling.conj_signOf, ← Doubling.signOf_add, ← Doubling.signOf_add, h]
    rfl
  have := hs ((parSum raw.1 (x₁ ++ X) (· < j) + parSum raw.1 (x₁ ++ X) (j ≤ ·)) *
      parSum raw.1 (x₁ ++ X) (· < j)) (parSum raw.1 (x₁ ++ X) (j ≤ ·) * parSum raw.1 (x₁ ++ X) (· < j))
    (parSum raw.1 (x₁ ++ X) (· < j)) (key _ _)
  rw [map_mul, map_mul]
  linear_combination (conj (a (x₂ ++ X)) * conj (b (x₁ ++ Y)) * a (x₁ ++ X) * b (x₂ ++ Y)) * this

/-- The partial overlap over the first `j` positions: `u_j(X, Y) = Σ_x conj b(x Y) a(x X)`. -/
def normU (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size) (j : ℕ)
    (X Y : List ℕ) : L.K :=
  ∑ x ∈ Factor.validLists (raw.1.take j),
    conj (productValueL spinors raw.1 raw.2.2 (x ++ Y)) * productValueL spinors raw.1 raw.2.1 (x ++ X)

/-- **The norm test is the squared norm of the partial overlap** (Theorem 15.22). -/
theorem overlapValue_normRaw (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (hinv : ∀ z, conj (conj z) = z) (homog : Doubling.Homogeneous spinors)
    {raw : RawProductPair S spinors.size} (valid : OverlapValid spinors raw) {j : ℕ} (hj : j ≤ raw.1.length) :
    overlapValue (twistSpinors spinors) conj (normRaw spinors raw j) =
      ∑ X ∈ Factor.validLists (raw.1.drop j), ∑ Y ∈ Factor.validLists (raw.1.drop j),
        normU spinors conj raw j X Y * conj (normU spinors conj raw j X Y) := by
  rw [overlapValue_eq_sum_lists]
  rw [show (normRaw spinors raw j).1 = raw.1.take j ++ raw.1.take j ++ raw.1.drop j ++ raw.1.drop j from rfl]
  simp only [sum_validLists_append]
  rw [show (raw.1.take j ++ raw.1.take j ++ raw.1.drop j ++ raw.1.drop j) = (normRaw spinors raw j).1 from rfl]
  have lhs : ∀ x₁ ∈ Factor.validLists (raw.1.take j), ∀ x₂ ∈ Factor.validLists (raw.1.take j),
      ∀ X ∈ Factor.validLists (raw.1.drop j), ∀ Y ∈ Factor.validLists (raw.1.drop j),
      conj (productValueL (twistSpinors spinors) (normRaw spinors raw j).1 (normRaw spinors raw j).2.2
        (x₁ ++ x₂ ++ X ++ Y)) *
      productValueL (twistSpinors spinors) (normRaw spinors raw j).1 (normRaw spinors raw j).2.1
        (x₁ ++ x₂ ++ X ++ Y) =
      (conj (productValueL spinors raw.1 raw.2.2 (x₁ ++ Y)) * productValueL spinors raw.1 raw.2.1 (x₁ ++ X)) *
        conj (conj (productValueL spinors raw.1 raw.2.2 (x₂ ++ Y)) * productValueL spinors raw.1 raw.2.1 (x₂ ++ X)) := by
    intro x₁ h₁ x₂ h₂ X hX Y hY
    rw [norm_term spinors conj homog valid hj h₁ h₂ hX hY, map_mul, hinv]
    ring
  rw [Finset.sum_congr rfl fun x₁ h₁ => Finset.sum_congr rfl fun x₂ h₂ => Finset.sum_congr rfl
    fun X hX => Finset.sum_congr rfl fun Y hY => lhs x₁ h₁ x₂ h₂ X hX Y hY]
  unfold normU
  simp only [map_sum, Finset.sum_mul_sum]
  symm
  conv_lhs => enter [2, X]; rw [Finset.sum_comm]
  conv_lhs => enter [2, X, 2, x₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x₁]; rw [Finset.sum_comm]

end Tests

end SymPlGH.Evaluation.Odd.Overlap
