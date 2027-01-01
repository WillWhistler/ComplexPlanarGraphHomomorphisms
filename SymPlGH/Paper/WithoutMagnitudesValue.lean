module

public import SymPlGH.Paper.WithoutMagnitudes
public import SymPlGH.Statement.PlanarCountingCore

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of the block without magnitudes

Lemma 20.4, on every multigraph. Let `B` be a complex table
without zero entry, read with two sides, that satisfies the profile law on both sides, and fix
admissible multiplicities `n` on the rows and `n'` on the columns.

* For every bipartite multigraph with named sides, given by its edges with their endpoints
  `left e` on the left and `right e` on the right,
  `Z_B(G) = ∏_v λ(deg v) · ∏_w λ'(deg w) · Z_B̂(G)`, with the local factors of the rows at the
  left vertices and those of the columns at the right vertices
  (`bipartiteValue_eq_prod_localFactor`).
* For a symmetric table with one list of admissible multiplicities, for every multigraph,
  loops counting twice in the degree, `Z_B(G) = ∏_v λ(deg v) · Z_B̂(G)`
  (`graphValue_eq_prod_localFactor`).

No drawing is used: the colourings are sorted by the twin classes of the colours, and the sum
over the colours inside the classes is a product over the vertices of class sums, which the
profile law makes proportional (`twinSum_localFactor`).
-/

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure PlanarCounting.Statement
open scoped BigOperators

section Graphs

variable {V W E X Y R S : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- The number of edges with the endpoint `v` under an endpoint map. -/
def degree (f : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => f e = v).card

/-- The degree of a vertex of a multigraph; a loop counts twice. -/
def graphDegree (G : MultiGraph V E) (v : V) : ℕ :=
  degree G.src v + degree G.dst v

/-- The value of a table `A` on a bipartite multigraph with named sides: the edges `e` join
the left vertex `left e` to the right vertex `right e`; the left vertices take the colours of
the rows and the right vertices those of the columns. -/
def bipartiteValue (A : X → Y → ℂ) (left : E → V) (right : E → W) : ℂ :=
  ∑ σ : V → X, ∑ τ : W → Y, ∏ e, A (σ (left e)) (τ (right e))

/-- The value of a square table on a multigraph: every edge contributes one entry. -/
def graphValue (A : X → X → ℂ) (G : MultiGraph V E) : ℂ :=
  ∑ σ : V → X, ∏ e, A (σ (G.src e)) (σ (G.dst e))

/-- A product over the edges of a function of one endpoint is a product over the vertices of
powers with the degrees as exponents. -/
theorem prod_comp_eq_prod_pow (f : E → V) (g : V → ℂ) :
    ∏ e, g (f e) = ∏ v, g v ^ degree f v := by
  rw [← Finset.prod_fiberwise Finset.univ f (fun e => g (f e))]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h : ∀ e ∈ Finset.univ.filter (fun e => f e = v), g (f e) = g v := fun e he => by
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.prod_congr rfl h, Finset.prod_const]
  rfl

/-- Sorting the colourings by the classes `p x` of the colours: a sum over colourings of a
function of the classes times a product over the vertices is a sum over assignments of classes
of products of class sums. -/
theorem sum_regroup (p : X → R) (F : (V → R) → ℂ) (g : V → X → ℂ) :
    ∑ σ : V → X, F (fun v => p (σ v)) * ∏ v, g v (σ v) =
      ∑ γ : V → R, F γ * ∏ v, ∑ x, if p x = γ v then g v x else 0 := by
  have h : ∀ γ : V → R, (∏ v, ∑ x, if p x = γ v then g v x else 0) =
      ∑ σ : V → X, if (fun v => p (σ v)) = γ then ∏ v, g v (σ v) else 0 := by
    intro γ
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.prod_ite_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (funext h1) h2
    · exact absurd (fun v => congrFun h2 v) h1
    · rfl
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The value of a table whose entries are `a x b y K(p x, q y)`, sorted by the classes. -/
theorem bipartiteValue_eq_classes (A : X → Y → ℂ) (a : X → ℂ) (b : Y → ℂ) (p : X → R)
    (q : Y → S) (K : R → S → ℂ) (hA : ∀ x y, A x y = a x * b y * K (p x) (q y))
    (left : E → V) (right : E → W) :
    bipartiteValue A left right =
      ∑ γ : V → R, ∑ δ : W → S, (∏ e, K (γ (left e)) (δ (right e))) *
        ((∏ v, ∑ x, if p x = γ v then a x ^ degree left v else 0) *
          ∏ w, ∑ y, if q y = δ w then b y ^ degree right w else 0) := by
  unfold bipartiteValue
  have step : ∀ (σ : V → X) (τ : W → Y), ∏ e, A (σ (left e)) (τ (right e)) =
      ((∏ e, K (p (σ (left e))) (q (τ (right e)))) * ∏ v, a (σ v) ^ degree left v) *
        ∏ w, b (τ w) ^ degree right w := by
    intro σ τ
    have ha : ∏ e, a (σ (left e)) = ∏ v, a (σ v) ^ degree left v :=
      prod_comp_eq_prod_pow left (fun v => a (σ v))
    have hb : ∏ e, b (τ (right e)) = ∏ w, b (τ w) ^ degree right w :=
      prod_comp_eq_prod_pow right (fun w => b (τ w))
    simp only [hA, Finset.prod_mul_distrib]
    rw [ha, hb]
    ring
  set T : (W → S) → ℂ := fun δ => ∏ w, ∑ y, if q y = δ w then b y ^ degree right w else 0
  set U : (V → R) → ℂ := fun γ => ∏ v, ∑ x, if p x = γ v then a x ^ degree left v else 0
  calc ∑ σ : V → X, ∑ τ : W → Y, ∏ e, A (σ (left e)) (τ (right e))
      = ∑ σ : V → X, ∑ δ : W → S,
          ((∏ e, K (p (σ (left e))) (δ (right e))) * ∏ v, a (σ v) ^ degree left v) * T δ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_congr rfl fun τ _ => step σ τ]
        exact sum_regroup q
          (fun δ => (∏ e, K (p (σ (left e))) (δ (right e))) * ∏ v, a (σ v) ^ degree left v)
          (fun w y => b y ^ degree right w)
    _ = ∑ δ : W → S, ∑ σ : V → X,
          ((∏ e, K (p (σ (left e))) (δ (right e))) * T δ) * ∏ v, a (σ v) ^ degree left v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun σ _ => by ring
    _ = ∑ δ : W → S, ∑ γ : V → R, ((∏ e, K (γ (left e)) (δ (right e))) * T δ) * U γ := by
        refine Finset.sum_congr rfl fun δ _ => ?_
        exact sum_regroup p (fun γ => (∏ e, K (γ (left e)) (δ (right e))) * T δ)
          (fun v x => a x ^ degree left v)
    _ = ∑ γ : V → R, ∑ δ : W → S, (∏ e, K (γ (left e)) (δ (right e))) * (U γ * T δ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring

/-- The value of a square table whose entries are `a x a y K(p x, p y)`, sorted by the
classes. -/
theorem graphValue_eq_classes (A : X → X → ℂ) (a : X → ℂ) (p : X → R) (K : R → R → ℂ)
    (hA : ∀ x y, A x y = a x * a y * K (p x) (p y)) (G : MultiGraph V E) :
    graphValue A G =
      ∑ γ : V → R, (∏ e, K (γ (G.src e)) (γ (G.dst e))) *
        ∏ v, ∑ x, if p x = γ v then a x ^ graphDegree G v else 0 := by
  unfold graphValue
  have step : ∀ σ : V → X, ∏ e, A (σ (G.src e)) (σ (G.dst e)) =
      (∏ e, K (p (σ (G.src e))) (p (σ (G.dst e)))) * ∏ v, a (σ v) ^ graphDegree G v := by
    intro σ
    have ha : ∏ e, a (σ (G.src e)) = ∏ v, a (σ v) ^ degree G.src v :=
      prod_comp_eq_prod_pow G.src (fun v => a (σ v))
    have hb : ∏ e, a (σ (G.dst e)) = ∏ v, a (σ v) ^ degree G.dst v :=
      prod_comp_eq_prod_pow G.dst (fun v => a (σ v))
    have hd : ∏ v, a (σ v) ^ graphDegree G v =
        (∏ v, a (σ v) ^ degree G.src v) * ∏ v, a (σ v) ^ degree G.dst v := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => pow_add _ _ _
    simp only [hA, Finset.prod_mul_distrib]
    rw [hd, ha, hb]
    ring
  rw [Finset.sum_congr rfl fun σ _ => step σ]
  exact sum_regroup p (fun γ => ∏ e, K (γ (G.src e)) (γ (G.dst e)))
    (fun v x => a x ^ graphDegree G v)

end Graphs

section Identity

variable {l r : ℕ} {B : Fin l → Fin r → ℂ}
variable {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E]

/-- The class sums of a table against the class sums of its block without magnitudes. -/
theorem twinSum_copies (law : RowProfileLaw B) {n : ℝ → ℕ} (adm : Admissible B n) (c : Fin l)
    (d : ℕ) :
    (∑ x, if rowRep B x = c then ((magnitude B x : ℂ) * rowPhase B x) ^ d else 0) =
      localFactor B n d *
        ∑ i, if rowRep B (copyRow B n i) = c then rowPhase B (copyRow B n i) ^ d else 0 := by
  rw [twinSum_localFactor law adm c d,
    sum_copyRow B n (fun x => if rowRep B x = c then rowPhase B x ^ d else 0)]
  simp only [nsmul_eq_mul]

/-- **The value of the block without magnitudes, with two sides.** For a table without zero
entry that satisfies the profile law on both sides, and admissible multiplicities `n` on the
rows and `n'` on the columns, on every bipartite multigraph with named sides
`Z_B(G) = ∏_v λ(deg v) · ∏_w λ'(deg w) · Z_B̂(G)`: the local factor of the rows at each left
vertex and that of the columns at each right vertex. -/
theorem bipartiteValue_eq_prod_localFactor (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (lawL : RowProfileLaw B) (lawR : RowProfileLaw (transposeTable B)) {n n' : ℝ → ℕ}
    (adm : Admissible B n) (adm' : Admissible (transposeTable B) n') (left : E → V)
    (right : E → W) :
    bipartiteValue B left right =
      (∏ v, localFactor B n (degree left v)) *
        (∏ w, localFactor (transposeTable B) n' (degree right w)) *
          bipartiteValue (withoutMagnitudes B n n') left right := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  rw [bipartiteValue_eq_classes B (fun x => (magnitude B x : ℂ) * rowPhase B x)
      (fun y => (magnitude (transposeTable B) y : ℂ) * rowPhase (transposeTable B) y)
      (rowRep B) (rowRep (transposeTable B)) (core B) (entry_eq_core hl hr live) left right,
    bipartiteValue_eq_classes (withoutMagnitudes B n n') (fun i => rowPhase B (copyRow B n i))
      (fun j => rowPhase (transposeTable B) (copyRow (transposeTable B) n' j))
      (fun i => rowRep B (copyRow B n i))
      (fun j => rowRep (transposeTable B) (copyRow (transposeTable B) n' j)) (core B)
      (withoutMagnitudes_apply hl hr live n n') left right]
  simp only [twinSum_copies lawL adm, twinSum_copies lawR adm', Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  ring

/-- The entries of the block without magnitudes of a symmetric table: `u_x u_x' B̲(C, C')`. -/
theorem symmetricWithoutMagnitudes_apply {B : Fin l → Fin l → ℂ} (hl : 0 < l)
    (live : ∀ x y, B x y ≠ 0) (symm : ∀ x y, B x y = B y x) (n : ℝ → ℕ)
    (i j : Fin (Fintype.card (Copies B n))) :
    symmetricWithoutMagnitudes B n i j =
      rowPhase B (copyRow B n i) * rowPhase B (copyRow B n j) *
        core B (rowRep B (copyRow B n i)) (rowRep B (copyRow B n j)) := by
  have hT : transposeTable B = B := funext fun y => funext fun x => symm x y
  have h := entry_eq_core hl hl live (copyRow B n i) (copyRow B n j)
  rw [hT] at h
  have hm : ∀ x, (magnitude B x : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (magnitude_pos hl hl live x).ne'
  unfold symmetricWithoutMagnitudes copyTable
  rw [h]
  field_simp [hm (copyRow B n i), hm (copyRow B n j)]

/-- **The value of the block without magnitudes of a nonbipartite block.** For a symmetric
table without zero entry that satisfies the profile law, and admissible multiplicities `n`
taken on both sides, on every multigraph `Z_B(G) = ∏_v λ(deg v) · Z_B̂(G)`, a loop counting
twice in the degree. -/
theorem graphValue_eq_prod_localFactor {B : Fin l → Fin l → ℂ} (hl : 0 < l)
    (live : ∀ x y, B x y ≠ 0) (symm : ∀ x y, B x y = B y x) (law : RowProfileLaw B)
    {n : ℝ → ℕ} (adm : Admissible B n) (G : MultiGraph V E) :
    graphValue B G =
      (∏ v, localFactor B n (graphDegree G v)) *
        graphValue (symmetricWithoutMagnitudes B n) G := by
  have hT : transposeTable B = B := funext fun y => funext fun x => symm x y
  have decomp : ∀ x y, B x y = (magnitude B x : ℂ) * rowPhase B x *
      ((magnitude B y : ℂ) * rowPhase B y) * core B (rowRep B x) (rowRep B y) := by
    intro x y
    have h := entry_eq_core hl hl live x y
    rw [hT] at h
    exact h
  rw [graphValue_eq_classes B (fun x => (magnitude B x : ℂ) * rowPhase B x) (rowRep B) (core B)
      decomp G,
    graphValue_eq_classes (symmetricWithoutMagnitudes B n) (fun i => rowPhase B (copyRow B n i))
      (fun i => rowRep B (copyRow B n i)) (core B)
      (symmetricWithoutMagnitudes_apply hl live symm n) G]
  simp only [twinSum_copies law adm, Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

end Identity

end SymPlGH.Paper.Magnitudes

end
