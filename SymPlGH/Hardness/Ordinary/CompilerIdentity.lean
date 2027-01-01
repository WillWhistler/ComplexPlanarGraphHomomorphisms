module

public import SymPlGH.Hardness.Ordinary.CompilerCurrents
public import SymPlGH.Hardness.Ordinary.CompilerSplit

/-!
# The residual and active factors of the class value (Lemma 38.3)

Lemma 38.1.

With the moments in the supported form (Theorem 37.6) and the gauged core in
the separated form, the class value of a graph with marks `(i_0,p_0,x_0)`
and `(i_1,p_1,x_1)`, averaged over the hidden labels of the marks, is a
sum over outer labels `ω` and weight currents `k` of all vertices of a
residual factor (in the residual labels) times an active factor (in the
cube labels), the hidden sums giving `h [g_w = ω_w]` at every vertex
(`hidden_vertex_sum`, `classValue_split`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The hidden sums at all vertices.** -/
theorem hidden_vertex_sum {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] (G : PlanarHom.MultiGraph W E)
    (ω k : W → Fin C.h) :
    ∑ A : W → Fin C.h, ∏ w, ∏ t ∈ endsAt G w, C.U (ω w) (A w) (endCurrent G ω k w t) =
      ∏ w, if outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w then (C.h : ℂ) else 0 := by
  rw [← Fintype.prod_sum (fun w a => ∏ t ∈ endsAt G w, C.U (ω w) a (endCurrent G ω k w t))]
  exact Finset.prod_congr rfl fun w _ => hidden_sum C (ω w) (endsAt G w) (endCurrent G ω k w)

/-! ### Factors on labels -/

/-- The labels `(i, p, x, a)` of a class. -/
abbrev Lab := Fin C.h × Fin C.s × Cube C.e × Fin C.h

/-- The separated form on labels. -/
def sepLab (u v : Lab C) : ℂ :=
  C.A u.1 v.1 u.2.1 v.2.1 * C.α u.1 v.1 u.2.2.1 * C.α v.1 u.1 v.2.2.1 *
    (-1) ^ (permPairing (C.perm u.1 v.1) u.2.2.1 v.2.2.1).val * C.U u.1 u.2.2.2 v.1 * C.U v.1 v.2.2.2 u.1

/-- The separated value of two colours is the separated value of their labels. -/
theorem sepValue_eq (u v : Fin L.order) : sepValue C u v = sepLab C (C.label u) (C.label v) := rfl

variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (lam : ℕ → ℝ) (ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ)

/-- The residual part of the weight at a vertex (a mark carries the
identity current). -/
def resW : Fin 2 ⊕ V → Fin C.h → Fin C.s → Fin C.h → ℂ
  | .inl _, i, _, k => if k = i then 1 else 0
  | .inr v, i, p, k => (Real.sqrt (lam (G.degree (.inr v))) : ℂ) * ρn (G.degree (.inr v)) i p k

/-- The active part of the weight at a vertex. -/
def actW : Fin 2 ⊕ V → Fin C.h → Cube C.e → Fin C.h → ℂ
  | .inl _, _, _, _ => 1
  | .inr v, i, x, k => C.α i k x * qn (G.degree (.inr v)) i k x

/-- The weight at a vertex with labels `u` and current `k`. -/
def wt (w : Fin 2 ⊕ V) (u : Lab C) (k : Fin C.h) : ℂ :=
  resW C G lam ρn w u.1 u.2.1 k * actW C G qn w u.1 u.2.2.1 k * C.U u.1 u.2.2.2 k

/-- The residual product. -/
def resProd (ω k : Fin 2 ⊕ V → Fin C.h) (p : Fin 2 ⊕ V → Fin C.s) : ℂ :=
  (∏ w, resW C G lam ρn w (ω w) (p w) (k w)) *
    ∏ e, C.A (ω (G.src e)) (ω (G.dst e)) (p (G.src e)) (p (G.dst e))

/-- The active product. -/
def actProd (ω k : Fin 2 ⊕ V → Fin C.h) (x : Fin 2 ⊕ V → Cube C.e) : ℂ :=
  (∏ w, actW C G qn w (ω w) (x w) (k w)) *
    ∏ e, C.α (ω (G.src e)) (ω (G.dst e)) (x (G.src e)) * C.α (ω (G.dst e)) (ω (G.src e)) (x (G.dst e)) *
      (-1) ^ (permPairing (C.perm (ω (G.src e)) (ω (G.dst e))) (x (G.src e)) (x (G.dst e))).val

/-- The hidden product. -/
def hidProd (ω k : Fin 2 ⊕ V → Fin C.h) (a : Fin 2 ⊕ V → Fin C.h) : ℂ :=
  (∏ w, C.U (ω w) (a w) (k w)) *
    ∏ e, C.U (ω (G.src e)) (a (G.src e)) (ω (G.dst e)) * C.U (ω (G.dst e)) (a (G.dst e)) (ω (G.src e))

/-- The weighted product over a labelling splits into its residual, active and hidden factors. -/
theorem weight_split (Λ : Fin 2 ⊕ V → Lab C) (k : Fin 2 ⊕ V → Fin C.h) :
    (∏ w, wt C G lam ρn qn w (Λ w) (k w)) * ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e)) =
      resProd C G lam ρn (fun w => (Λ w).1) k (fun w => (Λ w).2.1) *
        actProd C G qn (fun w => (Λ w).1) k (fun w => (Λ w).2.2.1) *
        hidProd C G (fun w => (Λ w).1) k (fun w => (Λ w).2.2.2) := by
  simp only [wt, sepLab, resProd, actProd, hidProd, Finset.prod_mul_distrib]
  ring

/-- The hidden product summed over hidden labels. -/
theorem sum_hidProd (ω k : Fin 2 ⊕ V → Fin C.h) :
    ∑ a, hidProd C G ω k a =
      ∏ w, if outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w then (C.h : ℂ) else 0 := by
  have h : ∀ a, hidProd C G ω k a =
      ∏ w, ∏ t ∈ endsAt G w, C.U (ω w) (a w) (endCurrent G ω k w t) := fun a => by
    rw [hidProd, prod_edges_regroup G ω k (fun w c => C.U (ω w) (a w) c)]
  simp only [h]
  exact hidden_vertex_sum C G ω k

/-! ### Marks -/

omit [Fintype V] [Fintype E] in
/-- Fixing the outer, residual and active labels of a class leaves the sum
over its hidden label. -/
theorem sum_lab_ind (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (f : Lab C → ℂ) :
    ∑ u : Lab C, (if u.1 = i ∧ u.2.1 = p ∧ u.2.2.1 = x then (1 : ℂ) else 0) * f u =
      ∑ a, f (i, p, x, a) := by
  simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and]
  simp [Finset.sum_ite_eq']
  rw [Finset.sum_comm]
  simp

/-- The indicator that a labelling has the given labels at the marks. -/
def markInd (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (Λ : Fin 2 ⊕ V → Lab C) : ℂ :=
  ∏ j, if (Λ (.inl j)).1 = (m j).1 ∧ (Λ (.inl j)).2.1 = (m j).2.1 ∧
    (Λ (.inl j)).2.2.1 = (m j).2.2 then 1 else 0

omit [Fintype E] in
/-- **Averaging over the hidden labels of the marks.** -/
theorem sum_markInd (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (H : (Fin 2 ⊕ V → Lab C) → ℂ) :
    ∑ Λ, markInd C m Λ * H Λ =
      ∑ a0, ∑ a1, ∑ ℓ : V → Lab C,
        H (Sum.elim ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] ℓ) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) V (Lab C)).symm.sum_comp, Fintype.sum_prod_type]
  rw [← (piFinTwoEquiv fun _ => Lab C).symm.sum_comp, Fintype.sum_prod_type]
  simp only [markInd, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Fin.prod_univ_two,
    piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_lab_ind C (m 0).1 (m 0).2.1 (m 0).2.2]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [sum_lab_ind C (m 1).1 (m 1).2.1 (m 1).2.2]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun ℓ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1

/-! ### The class value as a sum over labellings -/

omit [Fintype V] in
/-- At a terminal, the vertex weights sum to one over the hidden label. -/
theorem sum_wt_inl (j : Fin 2) (u : Lab C) : ∑ k, wt C G lam ρn qn (.inl j) u k = 1 := by
  simp only [wt, resW, actW, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, C.U_one]

omit [Fintype V] in
/-- At an inner vertex of degree `d`, the sum of the vertex weights over the hidden label is `√λ_d`
    times the sum over `k` of the products of the moment `ρ`, the endpoint phase `α`, the phase `q`
    and the character-table entry `U`. -/
theorem sum_wt_inr (v : V) (u : Lab C) :
    ∑ k, wt C G lam ρn qn (.inr v) u k = (Real.sqrt (lam (G.degree (.inr v))) : ℂ) *
      ∑ k, ρn (G.degree (.inr v)) u.1 u.2.1 k * C.α u.1 k u.2.2.1 * qn (G.degree (.inr v)) u.1 k u.2.2.1 *
        C.U u.1 u.2.2.2 k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [wt, resW, actW]
  ring

/-- **The class value over labellings**: with the supported form of the
gauged moments at every degree, the class value is the sum over labellings
`ℓ` of the inner vertices and currents `k` of all vertices of the weights
times the separated form on every edge. -/
theorem classValue_eq_sum_wt (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (a : Fin 2 → Fin L.order) :
    ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a =
      ∑ ℓ : V → Lab C, (∑ k : Fin 2 ⊕ V → Fin C.h,
          ∏ w, wt C G lam ρn qn w (Sum.elim (fun j => C.label (a j)) ℓ w) (k w)) *
        ∏ e, sepLab C (Sum.elim (fun j => C.label (a j)) ℓ (G.src e))
          (Sum.elim (fun j => C.label (a j)) ℓ (G.dst e)) := by
  rw [classValue_eq_gauged C G hdeg a]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => C.label) _ _ fun κ => ?_
  set Λ := Sum.elim (fun j => C.label (a j)) (Equiv.piCongrRight (fun _ => C.label) κ) with hΛ
  have hl : ∀ w, C.label (Sum.elim a κ w) = Λ w := fun w => by cases w <;> rfl
  have hw : (∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) =
      ∏ v, C.gauge (κ v) ^ G.degree (.inr v) * classMoment L (G.degree (.inr v)) (κ v) := by
    rw [← Fintype.prod_sum (fun w k => wt C G lam ρn qn w (Λ w) k), Fintype.prod_sum_type]
    simp only [sum_wt_inl, Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [sum_wt_inr, hmom]
    rfl
  rw [hw]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [sepValue_eq, hl, hl]

/-- The mark indicator of the outer labels. -/
def markO (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (ω : Fin 2 ⊕ V → Fin C.h) : ℂ :=
  ∏ j, if ω (.inl j) = (m j).1 then 1 else 0

/-- The mark indicator of the residual labels. -/
def markP (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (p : Fin 2 ⊕ V → Fin C.s) : ℂ :=
  ∏ j, if p (.inl j) = (m j).2.1 then 1 else 0

/-- The mark indicator of the active labels. -/
def markX (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (x : Fin 2 ⊕ V → Cube C.e) : ℂ :=
  ∏ j, if x (.inl j) = (m j).2.2 then 1 else 0

omit [Fintype V] in
/-- The mark indicator splits into its outer, residual and cube factors. -/
theorem markInd_eq (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (Λ : Fin 2 ⊕ V → Lab C) :
    markInd C m Λ = markO C m (fun w => (Λ w).1) * markP C m (fun w => (Λ w).2.1) *
      markX C m (fun w => (Λ w).2.2.1) := by
  simp only [markInd, markO, markP, markX, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h1 : (Λ (.inl j)).1 = (m j).1 <;> by_cases h2 : (Λ (.inl j)).2.1 = (m j).2.1 <;>
    by_cases h3 : (Λ (.inl j)).2.2.1 = (m j).2.2 <;> simp [h1, h2, h3]

/-- The weighted labelling sum with the mark indicators, split into the
residual, active and hidden factors. -/
theorem sum_markInd_weights (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) :
    ∑ Λ : Fin 2 ⊕ V → Lab C, markInd C m Λ *
        ((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
          ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) =
      ∑ ω, ∑ k, markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
        (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a := by
  have h2 : ∀ Λ : Fin 2 ⊕ V → Lab C, markInd C m Λ *
      ((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
          ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) = ∑ k : Fin 2 ⊕ V → Fin C.h,
      (markO C m (fun w => (Λ w).1) * markP C m (fun w => (Λ w).2.1) *
          resProd C G lam ρn (fun w => (Λ w).1) k (fun w => (Λ w).2.1)) *
        (markX C m (fun w => (Λ w).2.2.1) * actProd C G qn (fun w => (Λ w).1) k (fun w => (Λ w).2.2.1)) *
        hidProd C G (fun w => (Λ w).1) k (fun w => (Λ w).2.2.2) := fun Λ => by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weight_split, markInd_eq]
    ring
  rw [Finset.sum_congr rfl fun Λ _ => h2 Λ, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => sum_split4
    (fun ω p => markO C m ω * markP C m p * resProd C G lam ρn ω k p)
    (fun ω x => markX C m x * actProd C G qn ω k x) (fun ω a => hidProd C G ω k a)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]

/-- **The split of the class value** (Lemma 38.3): averaged over the hidden
labels of the marks `m`, the class value is the sum over outer labels `ω`
and currents `k` of the residual factor, the active factor and the hidden
factor. -/
theorem classValue_split (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) :
    ∑ a0, ∑ a1, ordinaryClassValue P.field.complexEmbedding (M := edge P) L G
        ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0), C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] =
      ∑ ω, ∑ k, markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
        (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a := by
  rw [← sum_markInd_weights, sum_markInd]
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  rw [classValue_eq_sum_wt C G lam ρn qn hdeg hmom]
  have : (fun j => C.label (![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0),
      C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] j)) =
      ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] := by
    funext j; fin_cases j <;> simp
  rw [this]

end SymPlGH.Hardness.Ordinary
