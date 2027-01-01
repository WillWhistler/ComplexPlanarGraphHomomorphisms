module

public import SymPlGH.Paper.GadgetsUnitDiagonal

/-!
# Loops at the terminals of a gadget (Lemma 6.7(ii))

For a twinned Hadamard matrix `M x y = c θ_x θ_y H(a_x, a_y)` of the nonbipartite kind and a
gadget `G` with `n` terminals, add `j_i` loops at the `i`th terminal for each `i`
(`loopsGraph G j`). Then:

* the result is again a gadget: it has a drawing if `G` has one;
* its value at the colours `(x_1, …, x_n)` is the value of `G` times `∏_i M(x_i, x_i)^{j_i}`
  (`gadgetValue_loopsGraph`);
* the degree of the `i`th terminal grows by `2 j_i`, and the other degrees do not change;
* its value on twin classes is that of `G` times `∏_i H(α_i, α_i)^{j_i}`; in a choice with unit
  diagonal `M(x, x) = c θ_x²` and the loops do not change the value on twin classes.

`lemma_6_7_ii` collects these.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

/-! ### One loop: the value at colours -/

open scoped Classical in
/-- **A loop at a terminal** multiplies the value at the colours `x` by `M(x_i, x_i)`. -/
theorem gadgetValue_withLoop {K C : Type} [CommRing K] [Fintype C] {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (M : Matrix C C K) (G : MultiGraph (Fin n ⊕ V) E) (i : Fin n)
    (x : Fin n → C) :
    gadgetValue M (TwinnedHadamard.withLoop G i) x = gadgetValue M G x * M (x i) (x i) := by
  unfold gadgetValue
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  simp only [TwinnedHadamard.withLoop, ofLibGraph, toLibGraph, PlanarHom.MultiGraph.withEdge,
    Sum.elim_inl, Sum.elim_inr]

/-! ### Loops along a list of terminals -/

/-- The edges of a gadget after adding one loop for each entry of a list of terminals. -/
def loopEdges {n : ℕ} (E : Type) : List (Fin n) → Type
  | [] => E
  | _ :: L => loopEdges E L ⊕ Unit

/-- The edge type with loops is finite. -/
@[instance_reducible]
def loopEdgesFintype {n : ℕ} (E : Type) [Fintype E] : (L : List (Fin n)) → Fintype (loopEdges E L)
  | [] => ‹Fintype E›
  | _ :: L => @instFintypeSum _ _ (loopEdgesFintype E L) _

instance {n : ℕ} (E : Type) [Fintype E] (L : List (Fin n)) : Fintype (loopEdges E L) :=
  loopEdgesFintype E L

/-- The gadget `G` with one more loop at the terminal `i` for each entry `i` of the list `L`. -/
def loopsAlong {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) :
    (L : List (Fin n)) → MultiGraph (Fin n ⊕ V) (loopEdges E L)
  | [] => G
  | i :: L => TwinnedHadamard.withLoop (loopsAlong G L) i

/-- The list with `j_i` copies of each terminal `i`. -/
def loopList {n : ℕ} (j : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (j i) i

theorem count_loopList {n : ℕ} (j : Fin n → ℕ) (i : Fin n) : (loopList j).count i = j i := by
  unfold loopList
  rw [List.count_flatMap]
  have : (fun k : Fin n => (List.replicate (j k) k).count i) = fun k => if k = i then j k else 0 := by
    funext k
    rw [List.count_replicate]
    by_cases h : k = i
    · simp [h]
    · simp [h]
  rw [show List.count i ∘ (fun k => List.replicate (j k) k) =
      fun k => (List.replicate (j k) k).count i from rfl, this]
  rw [← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ i j]
  simp

/-- **The gadget with `j_i` loops at the `i`th terminal.** -/
def loopsGraph {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) (j : Fin n → ℕ) :
    MultiGraph (Fin n ⊕ V) (loopEdges E (loopList j)) :=
  loopsAlong G (loopList j)

/-- The product over the terminals with one more entry `i` in the list. -/
theorem prod_pow_count_cons {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n → R) (i : Fin n)
    (L : List (Fin n)) : ∏ k, f k ^ (i :: L).count k = (∏ k, f k ^ L.count k) * f i := by
  have h : ∀ k, f k ^ (i :: L).count k = f k ^ L.count k * (if i = k then f k else 1) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [pow_succ]
    · simp [Ne.symm hk]
  rw [Finset.prod_congr rfl (fun k _ => h k), Finset.prod_mul_distrib, Finset.prod_ite_eq]
  simp

section Along

variable {n : ℕ} {V E : Type} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem loopsAlong_drawing (G : MultiGraph (Fin n ⊕ V) E) (hG : Nonempty (TerminalDrawing G)) :
    ∀ L : List (Fin n), Nonempty (TerminalDrawing (loopsAlong G L))
  | [] => hG
  | i :: L => TwinnedHadamard.withLoop_drawing _ (loopsAlong_drawing G hG L) i

theorem gadgetValue_loopsAlong {K C : Type} [CommRing K] [Fintype C] (M : Matrix C C K)
    (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → C) :
    ∀ L : List (Fin n), gadgetValue M (loopsAlong G L) x =
      gadgetValue M G x * ∏ i, M (x i) (x i) ^ L.count i
  | [] => by simp only [List.count_nil, pow_zero, Finset.prod_const_one, mul_one]; rfl
  | i :: L => by
    refine (gadgetValue_withLoop M (loopsAlong G L) i x).trans ?_
    rw [gadgetValue_loopsAlong M G x L, mul_assoc, prod_pow_count_cons]

omit [Fintype V] in
open scoped Classical in
theorem vertexDegree_loopsAlong (G : MultiGraph (Fin n ⊕ V) E) :
    ∀ (L : List (Fin n)) (w : Fin n ⊕ V), vertexDegree (loopsAlong G L) w =
      vertexDegree G w + Sum.elim (fun i => 2 * L.count i) (fun _ => 0) w
  | [], w => by
    rcases w with k | v <;>
      simp only [List.count_nil, mul_zero, Sum.elim_inl, Sum.elim_inr, add_zero] <;> rfl
  | i :: L, w => by
    refine (TwinnedHadamard.vertexDegree_withLoop (loopsAlong G L) i w).trans ?_
    rw [vertexDegree_loopsAlong G L w]
    rcases w with k | v
    · by_cases h : k = i
      · subst h; simp [List.count_cons_self]; ring
      · simp [List.count_cons, h, Ne.symm h]
    · simp

end Along

/-! ### Lemma 6.7(ii) -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

theorem classValue_loopsAlong (T : TwinnedHadamard M) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (α : Fin n → Fin T.order) :
    ∀ L : List (Fin n), T.classValue (loopsAlong G L) α =
      T.classValue G α * ∏ i, T.core (α i) (α i) ^ L.count i
  | [] => by simp only [List.count_nil, pow_zero, Finset.prod_const_one, mul_one]; rfl
  | i :: L => by
    refine (T.classValue_withLoop (loopsAlong G L) i α).trans ?_
    rw [classValue_loopsAlong T G α L, mul_assoc, prod_pow_count_cons]

/-- **Lemma 6.7(ii)** (loops at the terminals). Let `M` be a twinned Hadamard matrix of the
nonbipartite kind and `G` a gadget with `n` terminals. Adding `j_i` loops at the `i`th terminal,
for each `i`, gives a gadget (it has a drawing if `G` has one) whose value at `(x_1, …, x_n)` is
the value of `G` times `∏_i M(x_i, x_i)^{j_i}`, in which the degree of the `i`th terminal grows
by `2 j_i` and the other degrees do not change, and whose value on twin classes is that of `G`
times `∏_i H(α_i, α_i)^{j_i}`. In a choice with unit diagonal, `M(x, x) = c θ_x²` and the loops
do not change the value on twin classes. -/
theorem lemma_6_7_ii (T : TwinnedHadamard M) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (j : Fin n → ℕ) :
    (Nonempty (TerminalDrawing G) → Nonempty (TerminalDrawing (loopsGraph G j))) ∧
    (∀ x : Fin n → Fin q, gadgetValue (Matrix.of M) (loopsGraph G j) x =
      gadgetValue (Matrix.of M) G x * ∏ i, M (x i) (x i) ^ j i) ∧
    (∀ i, vertexDegree (loopsGraph G j) (.inl i) = vertexDegree G (.inl i) + 2 * j i) ∧
    (∀ v, vertexDegree (loopsGraph G j) (.inr v) = vertexDegree G (.inr v)) ∧
    (∀ α, T.classValue (loopsGraph G j) α = T.classValue G α * ∏ i, T.core (α i) (α i) ^ j i) ∧
    ((∀ a, T.core a a = 1) →
      (∀ x, M x x = T.scale * T.phase x ^ 2) ∧
      ∀ α, T.classValue (loopsGraph G j) α = T.classValue G α) := by
  refine ⟨fun hG => loopsAlong_drawing G hG _, fun x => ?_, fun i => ?_, fun v => ?_,
    fun α => ?_, fun unit => ⟨fun x => ?_, fun α => ?_⟩⟩
  · rw [loopsGraph, gadgetValue_loopsAlong]
    simp only [count_loopList, Matrix.of_apply]
  · rw [loopsGraph, vertexDegree_loopsAlong]
    simp [count_loopList]
  · rw [loopsGraph, vertexDegree_loopsAlong]
    simp
  · rw [loopsGraph, classValue_loopsAlong]
    simp only [count_loopList]
  · rw [T.entry, unit]
    ring
  · rw [loopsGraph, classValue_loopsAlong]
    simp [unit]

end TwinnedHadamard

end SymPlGH.Paper
