module

public import SymPlGH.Evaluation.Odd.Record.Perimeter

/-!
# States as sums over colourings of the vertices met so far

Theorem 15.1 (the expanded diagram sums over the colours of the vertices; each split sends `e_x`
to `e_x ⊗ e_x`, so the tree value is zero unless all colours agree, and then it is `g_v` at their
common colour).

`sumForm labels W cs = ∑_c [cs = labels.map (extend c)] W c`: the sum over colourings `c` of
`N` vertices of a weight, restricted to the colourings that read the colours `cs` on the legs,
the leg at position `j` carrying the vertex `labels[j]`. `insertValue_sumForm` evaluates a layer
on such a state: a coupon at the legs `M` between `A` and `B` multiplies the weight by its entry
at the colours of `M`, and the remaining legs keep their vertices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

variable {q : ℕ} [NeZero q] {K : Type} [CommRing K]

/-- The colour of the vertex `i` under a colouring of `N` vertices (`0` beyond them). -/
def extend {N : ℕ} (c : Fin N → Fin q) (i : ℕ) : Fin q := if h : i < N then c ⟨i, h⟩ else 0

/-- **The sum over colourings** reading the colours `cs` on legs carrying `labels`. -/
def sumForm {N : ℕ} (labels : List ℕ) (W : (Fin N → Fin q) → K) (cs : List (Fin q)) : K :=
  ∑ c : Fin N → Fin q, if cs = labels.map (extend c) then W c else 0

/-- The sum form is unchanged by casting the variables along `N = N'`. -/
theorem sumForm_cast {N N' : ℕ} (h : N = N') (labels : List ℕ) (W : (Fin N → Fin q) → K) :
    sumForm (N := N) labels W =
      sumForm (N := N') labels (fun c => W (fun j => c (Fin.cast h j))) := by
  subst h
  rfl

/-- Extending a cast function is extending the function. -/
theorem extend_cast {N N' : ℕ} (h : N = N') (c : Fin N' → Fin q) (j : ℕ) :
    extend (fun i : Fin N => c (Fin.cast h i)) j = extend c j := by
  subst h
  rfl

omit [NeZero q] in
/-- Summing over functions of length `u` picks the value at `l`. -/
theorem sum_ofFn_ite {u : ℕ} (l : List (Fin q)) (hl : l.length = u) (X : List (Fin q) → K) :
    ∑ f : Fin u → Fin q, (if List.ofFn f = l then X (List.ofFn f) else 0) = X l := by
  subst hl
  rw [Fintype.sum_eq_single (fun i => l.get i)]
  · simp
  · intro f hf
    rw [ite_of_neg]
    intro h
    apply hf
    apply List.ofFn_injective
    rw [h, List.ofFn_get]

omit [NeZero q] in
/-- A three-part concatenation of parts of equal lengths determines the parts. -/
theorem append_three_iff {α : Type} {X Y Z X' Y' Z' : List α} (hX : X.length = X'.length)
    (hY : Y.length = Y'.length) :
    X ++ Y ++ Z = X' ++ Y' ++ Z' ↔ X = X' ∧ Y = Y' ∧ Z = Z' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hX, hY])
    obtain ⟨h3, h4⟩ := List.append_inj h1 hX
    exact ⟨h3, h4, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **A layer on a sum over colourings.** -/
theorem insertValue_sumForm {N : ℕ} (p u v : ℕ) (A M B : List ℕ) (hA : A.length = p)
    (hM : M.length = u) (G : List (Fin q) → List (Fin q) → K) (W : (Fin N → Fin q) → K)
    (cs : List (Fin q)) (hcs : cs.length = p + v + B.length) :
    insertValue p u v G (sumForm (A ++ M ++ B) W) cs =
      ∑ c : Fin N → Fin q, if cs.take p = A.map (extend c) ∧
          cs.drop (p + v) = B.map (extend c) then
        G ((cs.drop p).take v) (M.map (extend c)) * W c else 0 := by
  unfold insertValue sumForm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have key : ∀ f : Fin u → Fin q,
      (cs.take p ++ List.ofFn f ++ cs.drop (p + v) = (A ++ M ++ B).map (extend c)) ↔
        (cs.take p = A.map (extend c) ∧ cs.drop (p + v) = B.map (extend c)) ∧
          List.ofFn f = M.map (extend c) := by
    intro f
    rw [List.map_append, List.map_append, append_three_iff (by simp [hA]; omega)
      (by simp [hM])]
    tauto
  simp only [mul_ite, mul_zero, key, ite_and]
  by_cases h1 : cs.take p = A.map (extend c)
  · by_cases h2 : cs.drop (p + v) = B.map (extend c)
    · simp only [h1, h2, ↓reduceIte]
      exact sum_ofFn_ite _ (by simp [hM]) (fun l => G (List.take v (List.drop p cs)) l * W c)
    · simp [h1, h2]
  · simp [h1]

omit [NeZero q] in
/-- A list is `X ++ Y ++ Z` exactly when its slices at the lengths are `X`, `Y`, `Z`. -/
theorem eq_append_three_iff {α : Type} (cs X Y Z : List α) {p v : ℕ} (hX : X.length = p)
    (hY : Y.length = v) :
    cs = X ++ Y ++ Z ↔ cs.take p = X ∧ (cs.drop p).take v = Y ∧ cs.drop (p + v) = Z := by
  constructor
  · rintro rfl
    subst hX hY
    simp [List.drop_append]
  · rintro ⟨h1, h2, h3⟩
    have e : List.drop (p + v) cs = List.drop v (List.drop p cs) := by simp [List.drop_drop]
    rw [← h1, ← h2, ← h3, e, List.append_assoc, List.take_append_drop, List.take_append_drop]

omit [NeZero q] in
/-- A list is `X ++ [y] ++ Z` exactly when its slices at the lengths are `X`, `[y]`, `Z`. -/
theorem eq_append_one_iff {α : Type} (cs X : List α) (y : α) (Z : List α) {p : ℕ}
    (hX : X.length = p) :
    cs = X ++ [y] ++ Z ↔ cs.take p = X ∧ (cs.drop p).take 1 = [y] ∧ cs.drop (p + 1) = Z :=
  eq_append_three_iff cs X [y] Z hX rfl

/-- The product node on a sum over colourings: both new legs carry the vertex. -/
theorem insertValue_node (p : ℕ) (A B : List ℕ) (i : ℕ) (hA : A.length = p)
    (G : List (Fin q) → List (Fin q) → K) (hG : ∀ out x, G out [x] = if out = [x, x] then 1 else 0)
    {N : ℕ} (W : (Fin N → Fin q) → K) (cs : List (Fin q)) (hcs : cs.length = p + 2 + B.length) :
    insertValue p 1 2 G (sumForm (A ++ [i] ++ B) W) cs = sumForm (A ++ [i, i] ++ B) W cs := by
  rw [insertValue_sumForm p 1 2 A [i] B hA rfl G W cs hcs]
  unfold sumForm
  apply Finset.sum_congr rfl
  intro c _
  rw [List.map_append, List.map_append]
  simp only [eq_append_three_iff cs _ _ _ (by simp [hA] : (A.map (extend c)).length = p)
    (by simp : ([i, i].map (extend c)).length = 2)]
  simp only [List.map_cons, List.map_nil, hG]
  by_cases h1 : cs.take p = A.map (extend c) <;>
    by_cases h2 : (cs.drop p).take 2 = [extend c i, extend c i] <;>
    by_cases h3 : cs.drop (p + 2) = B.map (extend c) <;> simp [h1, h2, h3]

/-- A one-leg effect (a field, or the counit) on a sum over colourings: the leg is removed and
the weight multiplied by the effect at the colour of its vertex. -/
theorem insertValue_effect (p : ℕ) (A B : List ℕ) (i : ℕ) (hA : A.length = p)
    (G : List (Fin q) → List (Fin q) → K) (h : Fin q → K) (hG : ∀ x, G [] [x] = h x)
    {N : ℕ} (W : (Fin N → Fin q) → K) (cs : List (Fin q)) (hcs : cs.length = p + 0 + B.length) :
    insertValue p 1 0 G (sumForm (A ++ [i] ++ B) W) cs =
      sumForm (A ++ B) (fun c => h (extend c i) * W c) cs := by
  rw [insertValue_sumForm p 1 0 A [i] B hA rfl G W cs hcs]
  unfold sumForm
  apply Finset.sum_congr rfl
  intro c _
  have e : A ++ B = A ++ [] ++ B := by simp
  rw [e, List.map_append, List.map_append]
  simp only [eq_append_three_iff cs _ _ _ (by simp [hA] : (A.map (extend c)).length = p)
    (by simp : (([] : List ℕ).map (extend c)).length = 0)]
  simp only [List.map_cons, List.map_nil, List.take_zero, hG, true_and]

/-- Extending a snoc keeps the values below `N`. -/
theorem extend_snoc {N : ℕ} (c : Fin N → Fin q) (x : Fin q) {j : ℕ} (hj : j < N) :
    extend (Fin.snoc c x : Fin (N + 1) → Fin q) j = extend c j := by
  have hj' : j < N + 1 := by omega
  simp only [extend, hj, hj', ↓reduceDIte]
  have : (⟨j, hj'⟩ : Fin (N + 1)) = Fin.castSucc ⟨j, hj⟩ := rfl
  rw [this, Fin.snoc_castSucc]

/-- Extending a snoc at `N` gives the new value. -/
theorem extend_snoc_last {N : ℕ} (c : Fin N → Fin q) (x : Fin q) :
    extend (Fin.snoc c x : Fin (N + 1) → Fin q) N = x := by
  simp only [extend, Nat.lt_succ_self, ↓reduceDIte]
  have : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [this, Fin.snoc_last]

/-- Extending a snoc agrees with extending the function on labels below `N`. -/
theorem map_extend_snoc {N : ℕ} (c : Fin N → Fin q) (x : Fin q) (l : List ℕ)
    (hl : ∀ j ∈ l, j < N) :
    l.map (extend (Fin.snoc c x : Fin (N + 1) → Fin q)) = l.map (extend c) :=
  List.map_congr_left fun j hj => extend_snoc c x (hl j hj)

/-- An edge map on a sum over colourings: the leg passes to a new vertex `N`, summed with the
edge weight. -/
theorem insertValue_edge (p : ℕ) (A B : List ℕ) (i : ℕ) (hA : A.length = p) {N : ℕ}
    (hAN : ∀ j ∈ A, j < N) (hBN : ∀ j ∈ B, j < N) (hi : i < N)
    (G : List (Fin q) → List (Fin q) → K) (h : Fin q → Fin q → K) (hG : ∀ y x, G [y] [x] = h x y)
    (W : (Fin N → Fin q) → K) (cs : List (Fin q)) (hcs : cs.length = p + 1 + B.length) :
    insertValue p 1 1 G (sumForm (A ++ [i] ++ B) W) cs =
      sumForm (N := N + 1) (A ++ [N] ++ B)
        (fun c => h (extend c i) (c (Fin.last N)) * W (fun j => c j.castSucc)) cs := by
  rw [insertValue_sumForm p 1 1 A [i] B hA rfl G W cs hcs]
  unfold sumForm
  rw [← (Fin.snocEquiv fun _ : Fin (N + 1) => Fin q).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have hp : p < cs.length := by omega
  have hs : ∀ x : Fin q, (Fin.snocEquiv fun _ : Fin (N + 1) => Fin q) (x, c) = Fin.snoc c x :=
    fun x => rfl
  simp only [hs, extend_snoc _ _ hi, List.map_append, map_extend_snoc _ _ A hAN,
    map_extend_snoc _ _ B hBN, List.map_cons, List.map_nil, extend_snoc_last]
  simp only [eq_append_one_iff cs _ _ _ (by simp [hA] : (A.map (extend c)).length = p),
    List.take_one_drop_eq_of_lt_length hp, List.cons.injEq, and_true, hG]
  by_cases hT : cs.take p = A.map (extend c)
  · by_cases hD : cs.drop (p + 1) = B.map (extend c)
    · simp [hT, hD]
    · simp [hD]
  · simp [hT]

end SymPlGH.Evaluation.Odd.Record
