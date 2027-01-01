module

public import SymPlGH.Paper.Section38Tags

/-!
# Expansion by tags at neutral terminals (Lemma 38.3)

Lemma 38.3 is stated for a connected gadget of the pump with two distinct neutral terminals, a
terminal being neutral when its degree is a multiple of the period `ℓ` (Section 30). The class
value, its split over the assignments of two outer labels to the vertices, the network of the
gadget graph and the tagged coupon only use the degree of a terminal modulo `ℓ`; this file states
them at every pair of neutral terminals.

* `NeutralCompilerData`: the compiler data of Lemma 38.3(i) on a gadget whose terminals are
  neutral;
* `compilerData_of_gadget_neutral`: Lemma 38.3(i) on a given connected gadget with neutral
  terminals;
* `exists_taggedCoupon_neutral`: Lemma 38.3(ii), with the encoding `enc` injective on the
  admissible assignments (`IsCurrentTag`).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

attribute [local simp] Function.swap

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix ComplexConjugate Classical

section Gauged

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- Every gauge sign raised to a multiple of the period is one. -/
theorem gauge_pow_of_mod {n : ℕ} (hn : n % L.period = 0) (u : Fin L.order) : C.gauge u ^ n = 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [hk, pow_mul, gauge_pow_period C, one_pow]

/-- **The gauged class value at neutral terminals** (Theorem 35.1 and Lemma 38.1). -/
theorem classValue_eq_gauged_neutral {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
    (a : Fin 2 → Fin L.order) :
    ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a =
      ∑ κ : V → Fin L.order, (∏ v, C.gauge (κ v) ^ G.degree (.inr v) *
        classMoment L (G.degree (.inr v)) (κ v)) *
        ∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) := by
  have h1 := sum_colour_eq_sum_class (L := L) (fun v => G.degree (.inr v))
    (fun κ => ∏ e, L.core (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)))
  have e0 : ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a =
      ∑ col : V → Fin q, (∏ v, L.rowPhase (col v) ^ G.degree (.inr v)) *
        ∏ e, L.core (Sum.elim a (L.rowClass ∘ col) (G.src e))
          (Sum.elim a (L.rowClass ∘ col) (G.dst e)) := rfl
  rw [e0, h1]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hg : ∏ e, L.core (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) =
      (∏ w, C.gauge (Sum.elim a κ w) ^ G.degree w) *
        ∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) := by
    rw [MultiGraph.prod_pow_degree G (fun w => C.gauge (Sum.elim a κ w)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [core_eq_gauge_sep C]
  have hg1 : ∀ i (x : Fin L.order), C.gauge x ^ G.degree (.inl i) = 1 :=
    fun i x => gauge_pow_of_mod C (hdeg i) x
  rw [hg, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hg1, Finset.prod_const_one, one_mul,
    Finset.prod_mul_distrib]
  ring

end Gauged

section Split

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (lam : ℕ → ℝ) (ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ)

/-- **The class value over labellings, at neutral terminals**: with the supported form of the
gauged moments at every degree, the class value is the sum over labellings
`ℓ` of the inner vertices and currents `k` of all vertices of the weights
times the separated form on every edge. -/
theorem classValue_eq_sum_wt_neutral (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (a : Fin 2 → Fin L.order) :
    ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a =
      ∑ ℓ : V → Lab C, (∑ k : Fin 2 ⊕ V → Fin C.h,
          ∏ w, wt C G lam ρn qn w (Sum.elim (fun j => C.label (a j)) ℓ w) (k w)) *
        ∏ e, sepLab C (Sum.elim (fun j => C.label (a j)) ℓ (G.src e))
          (Sum.elim (fun j => C.label (a j)) ℓ (G.dst e)) := by
  rw [classValue_eq_gauged_neutral C G hdeg a]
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
  refine congrArg (HMul.hMul _) ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [sepValue_eq, hl, hl]

/-- **The split of the class value at neutral terminals** (Lemma 38.3): averaged over the hidden
labels of the marks `m`, the class value is the sum over outer labels `ω`
and currents `k` of the residual factor, the active factor and the hidden
factor. -/
theorem classValue_split_neutral (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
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
  rw [classValue_eq_sum_wt_neutral C G lam ρn qn hdeg hmom]
  have : (fun j => C.label (![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0),
      C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] j)) =
      ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] := by
    funext j; fin_cases j <;> simp
  rw [this]

/-- **The reading as a sum over tags, at neutral terminals** (Lemma 38.3): averaging over the
hidden labels of the two colours (the pump depends only on outer, residual
and active labels) and splitting the class value. -/
theorem reading_eq_neutral (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (κ0 : ℂ)
    (hXcv : ∀ i j, (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j])
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ)
    (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom) (u v : Fin L.order) :
    P.field.complexEmbedding (M u v) = (r : ℂ) * κ0 / (C.h : ℂ) ^ 2 *
      ∑ t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h),
        if (C.label u).1 = t.1 (.inl 0) ∧ (C.label v).1 = t.1 (.inl 1) then
          resTag C G lam ρn qn t (C.label u).2.1 (C.label v).2.1 *
            actTag C G qn t (C.label u).2.2.1 (C.label v).2.2.1
        else 0 := by
  let m : Fin 2 → Fin C.h × Fin C.s × Cube C.e :=
    ![((C.label u).1, (C.label u).2.1, (C.label u).2.2.1), ((C.label v).1, (C.label v).2.1, (C.label v).2.2.1)]
  have hinv : ∀ a0 a1, (X (C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0))
      (C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)) : ℂ) = X u v := by
    intro a0 a1
    rw [C.pump_form, C.pump_form u v]
    simp [m]
  have hh : (C.h : ℂ) ≠ 0 := by
    have := C.two_le_h
    exact_mod_cast (by omega : C.h ≠ 0)
  have hsum : (C.h : ℂ) ^ 2 * X u v = κ0 * ∑ a0, ∑ a1, ordinaryClassValue P.field.complexEmbedding
      (M := edge P) L G ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0),
        C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← hXcv, hinv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [classValue_split_neutral C G lam ρn qn hdeg hmom m] at hsum
  have hsplit : ∀ ω k, markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
      (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a =
      if (C.label u).1 = ω (.inl 0) ∧ (C.label v).1 = ω (.inl 1) then
        resTag C G lam ρn qn (ω, k) (C.label u).2.1 (C.label v).2.1 *
          actTag C G qn (ω, k) (C.label u).2.2.1 (C.label v).2.2.1 else 0 :=
    fun ω k => (split_term C G lam ρn qn m ω k).trans (by rw [resTag_mul]; rfl)
  simp only [hsplit] at hsum
  have hMuv : P.field.complexEmbedding (M u v) = r * X u v := by
    have := congrFun (congrFun hM u) v
    simpa using this
  rw [hMuv, Fintype.sum_prod_type]
  dsimp only
  have hX : (X u v : ℂ) = κ0 * (∑ ω, ∑ k, if (C.label u).1 = ω (.inl 0) ∧ (C.label v).1 = ω (.inl 1) then
        resTag C G lam ρn qn (ω, k) (C.label u).2.1 (C.label v).2.1 *
          actTag C G qn (ω, k) (C.label u).2.2.1 (C.label v).2.2.1 else 0) / (C.h : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hh), mul_comm]
    exact hsum
  rw [hX]
  ring

end Split

/-- **The compiler data of a positive reading** (Lemma 38.3), at neutral terminals: the connected
plane gadget graph of the selected pump with neutral marks (degrees multiples of the period), its
class value, the moment data at every degree, and the compiler
factorization with Gauss data whose tags are the outer labels and weight
currents of the vertices, with residual matrices `resTag`, active matrices
`actTag` and constant `r κ₀ / h²` under `φ`, and a conjugation `σ` of
`K'` over complex conjugation. -/
structure NeutralCompilerData {q : ℕ} {P : Presentation q} {L : OrdLift P}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : PlanarHom.MultiGraph (Fin 2 ⊕ V) E
  drawing : Nonempty (OrderedBoundaryDrawing graph)
  connected : GraphConnected graph
  degree_mark : ∀ i, L.period ∣ graph.degree (.inl i)
  κ0 : ℂ
  κ0_ne : κ0 ≠ 0
  classValue : ∀ i j,
    (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L graph ![i, j]
  lam : ℕ → ℝ
  ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ
  qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ
  sqrt_algebraic : ∀ n, IsAlgebraic ℚ (Real.sqrt (lam n) : ℂ)
  ρn_algebraic : ∀ n i p k, IsAlgebraic ℚ (ρn n i p k)
  qn_quad : ∀ n i k, IsQuadPhase (qn n i k)
  moment : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
    ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
      qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k
  F : CompilerFactorization C M
  gauss : GaussData F
  tag : F.Tag ≃ (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)
  outLabel_eq : ∀ t, F.outLabel t = (tag t).1 (.inl 0)
  inLabel_eq : ∀ t, F.inLabel t = (tag t).1 (.inl 1)
  R_eq : ∀ t p p', F.φ (F.R t p p') = resTag C graph lam ρn qn (tag t) p p'
  G_eq : ∀ t x y, F.φ (F.G t x y) = actTag C graph qn (tag t) x y
  c0_eq : F.φ F.c0 = (r : ℂ) * κ0 / (C.h : ℂ) ^ 2
  σ : F.K' →+* F.K'
  σ_conj : ∀ z, F.φ (σ z) = starRingEnd ℂ (F.φ z)

attribute [instance] NeutralCompilerData.fintypeV NeutralCompilerData.fintypeE

section TagMatrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}

/-- The tag matrix `E_{out} (R_t ⊗ G_t) E_{in}ᵀ` of a tag, the matrix `P_z` of the assignment. -/
def neutralTagMatrix (D : NeutralCompilerData C M r) (t : D.F.Tag) :
    Matrix (Fin L.order) (Fin L.order) D.F.K' :=
  fibreInclusion (K := D.F.K') C.label (D.F.outLabel t) *
    Matrix.kroneckerMap (· * ·) (D.F.R t) (D.F.G t) *
    (fibreInclusion (K := D.F.K') C.label (D.F.inLabel t)).transpose

end TagMatrix

end SymPlGH.Hardness.Ordinary

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.Hardness.Ordinary
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows
open scoped BigOperators Matrix List ComplexConjugate

section Weighted

open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (lam : ℕ → ℝ) (ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ)

/-- With neutral terminals, the weighted value is the gauged sum over inner labellings. -/
theorem weightedValue_eq_gauged_neutral (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
    (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (a : Fin 2 → Fin L.order) :
    weightedValue C G f a =
      ∑ κ : V → Fin L.order, (∏ v, C.gauge (κ v) ^ G.degree (.inr v) *
        classMoment L (G.degree (.inr v)) (κ v)) *
        (∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e))) *
          f (fun w => (C.label (Sum.elim a κ w)).1) := by
  unfold weightedValue
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hg : ∏ e, L.core (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) =
      (∏ w, C.gauge (Sum.elim a κ w) ^ G.degree w) *
        ∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) := by
    rw [MultiGraph.prod_pow_degree G (fun w => C.gauge (Sum.elim a κ w)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [core_eq_gauge_sep C]
  have hg1 : ∀ i (x : Fin L.order), C.gauge x ^ G.degree (.inl i) = 1 :=
    fun i x => gauge_pow_of_mod C (hdeg i) x
  rw [hg, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hg1, Finset.prod_const_one, one_mul,
    Finset.prod_mul_distrib]
  ring

/-- With neutral terminals and moments in supported form, the weighted value is the sum of
    vertex weights. -/
theorem weightedValue_eq_sum_wt_neutral (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (a : Fin 2 → Fin L.order) :
    weightedValue C G f a =
      ∑ ℓ : V → Lab C, (∑ k : Fin 2 ⊕ V → Fin C.h,
          ∏ w, wt C G lam ρn qn w (Sum.elim (fun j => C.label (a j)) ℓ w) (k w)) *
        (∏ e, sepLab C (Sum.elim (fun j => C.label (a j)) ℓ (G.src e))
          (Sum.elim (fun j => C.label (a j)) ℓ (G.dst e))) *
        f (fun w => (Sum.elim (fun j => C.label (a j)) ℓ w).1) := by
  rw [weightedValue_eq_gauged_neutral C G hdeg f a]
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
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [sepValue_eq, hl, hl]
  · refine congrArg f ?_
    funext w
    rw [hl]

/-- **The split at fixed outer labels, at neutral terminals.** -/
theorem weighted_split_neutral (hdeg : ∀ i, G.degree (.inl i) % L.period = 0)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) :
    ∑ a0, ∑ a1, weightedValue C G f
        ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0), C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] =
      ∑ ω, f ω * ∑ k, if (m 0).1 = ω (.inl 0) ∧ (m 1).1 = ω (.inl 1) then
        resTag C G lam ρn qn (ω, k) (m 0).2.1 (m 1).2.1 * actTag C G qn (ω, k) (m 0).2.2 (m 1).2.2
        else 0 := by
  -- the weighted sum over labellings, with the mark indicators
  have hstep : ∀ a0 a1, weightedValue C G f
      ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0), C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] =
      ∑ ℓ : V → Lab C, (fun Λ : Fin 2 ⊕ V → Lab C =>
        ((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
          ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) * f (fun w => (Λ w).1))
        (Sum.elim ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] ℓ) := by
    intro a0 a1
    rw [weightedValue_eq_sum_wt_neutral C G lam ρn qn hdeg hmom]
    have : (fun j => C.label (![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0),
        C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] j)) =
        ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] := by
      funext j; fin_cases j <;> simp
    rw [this]
  simp only [hstep]
  have key := sum_markInd C m (fun Λ : Fin 2 ⊕ V → Lab C =>
    ((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
      ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) * f (fun w => (Λ w).1))
  rw [← key]
  have h2 : ∀ Λ : Fin 2 ⊕ V → Lab C, markInd C m Λ *
      (((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
          ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) * f (fun w => (Λ w).1)) =
      ∑ k : Fin 2 ⊕ V → Fin C.h,
      (f (fun w => (Λ w).1) * markO C m (fun w => (Λ w).1) * markP C m (fun w => (Λ w).2.1) *
          resProd C G lam ρn (fun w => (Λ w).1) k (fun w => (Λ w).2.1)) *
        (markX C m (fun w => (Λ w).2.2.1) * actProd C G qn (fun w => (Λ w).1) k (fun w => (Λ w).2.2.1)) *
        hidProd C G (fun w => (Λ w).1) k (fun w => (Λ w).2.2.2) := fun Λ => by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weight_split, markInd_eq]
    ring
  rw [Finset.sum_congr rfl fun Λ _ => h2 Λ, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => sum_split4
    (fun ω p => f ω * markO C m ω * markP C m p * resProd C G lam ρn ω k p)
    (fun ω x => markX C m x * actProd C G qn ω k x) (fun ω a => hidProd C G ω k a)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := split_term C G lam ρn qn m ω k
  have e1 : ∑ p, f ω * markO C m ω * markP C m p * resProd C G lam ρn ω k p =
      f ω * markO C m ω * ∑ p, markP C m p * resProd C G lam ρn ω k p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e1]
  have e2 : f ω * markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
      (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a =
      f ω * (markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
      (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a) := by ring
  rw [e2, hs]
  congr 1
  split_ifs
  · rw [resTag_mul]
  · rfl

end Weighted

section Star

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

/-- **A neutral terminal as a blob**: the star of the terminal with the vertex colour
kept as the terminal mark. -/
theorem terminal_realized_neutral (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (i : Fin 2) (items : List (Slot V E C.h)) (h : ∀ s ∈ items, StarItem C G (.inl i) s)
    (hdeg : (items.map (Slot.centerExp C)).sum = G.degree (.inl i))
    (hper : G.degree (.inl i) % L.period = 0) :
    Realized C G {.inl i} ∅ (Slot.term i :: items) := by
  refine ⟨?_, by simp, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [Slot.Supp]
    · exact items_supp C G h s hs
  have st := starG_mem C hO items (items_noTerm C G h)
  refine ⟨_, GList.congr_exp (GList.cast st (by simp)) fun j hj => ?_, GList.idPathConst L ^ dstCount C items,
    pow_ne_zero _ (idPathConst_ne_zero), fun xs hxs => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hdeg, hper, Slot.exp]
    · simp only [show j ≠ 0 by omega, ↓reduceIte]
      rw [show j = (j - 1) + 1 by omega, List.getD_cons_succ]
      rfl
  · rcases xs with _ | ⟨x, xs⟩
    · simp at hxs
    · simp only [List.length_cons, add_left_inj] at hxs
      simp only [List.getD_cons_zero, List.drop_one, List.tail_cons]
      unfold blobVal
      simp only [Finset.prod_empty, mul_one, slotsVal, Slot.val]
      have hw : ∀ κ : Fin 2 ⊕ V → Fin L.order,
          (∏ u, if u ∈ ({.inl i} : Finset (Fin 2 ⊕ V)) then vtxWeight G u (κ u)
            else if κ u = c0 L then (1 : ℂ) else 0) =
          ∏ u, if u ∈ ({.inl i} : Finset (Fin 2 ⊕ V)) then (fun _ => (1 : ℂ)) (κ u)
            else if κ u = c0 L then (1 : ℂ) else 0 := fun κ =>
        Finset.prod_congr rfl fun u _ => by
          by_cases hu : u = .inl i
          · subst hu; rfl
          · simp [hu]
      simp only [hw]
      have key := sum_single (L := L) (.inl i) (fun _ => (1 : ℂ))
        (fun κ => (if x = κ (.inl i) then (1 : ℂ) else 0) * slotsVal C G κ items xs)
      rw [key, starVal_eq C G (.inl i) items h x xs hxs]
      rw [Finset.sum_eq_single x (fun c _ hc => by simp [single, Ne.symm hc]) (by simp)]
      simp [single]

end Star

section Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The first blob, at neutral terminals**: both terminals, merged along `e*`, with the rows of the contracted map. -/
theorem exists_initial_neutral (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (R : RotationRows (starGraph G))
    (hR : (SymPlGH.Bridge.RotationContour.rotationSystem R).planarEulerMeasure = 0)
    (hper : ∀ i, G.degree (Sum.inl i) % L.period = 0) (e0 : E) :
    ∃ orow : V → List (E × Bool), (∀ w d, d ∈ orow w ↔ hostOf G d = Sum.inr w) ∧
      (∀ w, (orow w).Nodup) ∧ (∀ w, (orow w).length = G.degree (Sum.inr w)) ∧
      ∃ (code : MapCode) (S : Finset (Fin 2 ⊕ V)) (I : Finset E) (body : List (Slot V E C.h)) (rem : List V),
        TreeInv C G orow code S I body rem := by
  -- the rows of the inner vertices
  set orow : V → List (E × Bool) := fun w => (R.row (Sum.inr w)).map (toE e0) with horowdef
  have horow : ∀ w d, d ∈ orow w ↔ hostOf G d = Sum.inr w := by
    intro w d
    constructor
    · intro hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
      have hh := (R.mem _ _).mp ha
      obtain ⟨e, he⟩ := real_of_host_inr G hh
      rcases a with ⟨x, b⟩
      simp only at he
      subst he
      rw [starGraph_host_inl] at hh
      simpa [toE] using hh
    · intro hd
      exact List.mem_map.mpr ⟨(Sum.inl d.1, d.2), (R.mem _ _).mpr (by rw [starGraph_host_inl]; exact hd),
        by simp [toE]⟩
  have hornd : ∀ w, (orow w).Nodup := fun w =>
    List.Nodup.map_on (fun x hx y hy hxy => by
      obtain ⟨e, he⟩ := real_of_host_inr G ((R.mem _ _).mp hx)
      obtain ⟨e', he'⟩ := real_of_host_inr G ((R.mem _ _).mp hy)
      exact toE_inj he he' hxy) (R.nodup _)
  have horlen : ∀ w, (orow w).length = G.degree (Sum.inr w) := fun w =>
    length_eq_degree G (hornd w) (horow w)
  refine ⟨orow, horow, hornd, horlen, ?_⟩
  -- the map of `G*` and its rows
  have plane := starCode_isPlanar G R hR
  set rem0 : List V := (Finset.univ : Finset V).toList with hrem0
  have hvs : (Sum.inl 0 :: Sum.inl 1 :: rem0.map Sum.inr : List (Fin 2 ⊕ V)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, ?_⟩⟩
    exact (Finset.nodup_toList _).map Sum.inr_injective
  have hall : ∀ v, v ∈ (Sum.inl 0 :: Sum.inl 1 :: rem0.map Sum.inr : List (Fin 2 ⊕ V)) := by
    rintro (i | w)
    · fin_cases i <;> simp
    · simp [hrem0]
  have hrows0 := starRows G R _ hvs hall
  simp only [List.map_cons, List.map_map] at hrows0
  set astar : Fin (starCode G R).dartCount := dname ((Sum.inr (), true) : Dart (E ⊕ Unit)) with hastar
  have hpstar : (starCode G R).pairing astar = dname ((Sum.inr (), false) : Dart (E ⊕ Unit)) := by
    rw [hastar, starCode_pairing]; rfl
  have ha0 : astar ∈ (R.row (Sum.inl 0)).map dname :=
    List.mem_map_of_mem ((R.mem _ _).mpr (by rw [starGraph_host_inr]; rfl))
  have ha1 : (starCode G R).pairing astar ∈ (R.row (Sum.inl 1)).map dname := by
    rw [hpstar]
    exact List.mem_map_of_mem ((R.mem _ _).mpr (by rw [starGraph_host_inr]; rfl))
  obtain ⟨left, hleft⟩ := VertexRows.rotate_to_first ha0
  obtain ⟨right, hright⟩ := VertexRows.rotate_to_first ha1
  have hrows2 := (hrows0.rotate_head hleft).rotate_second hright
  obtain ⟨rows', hmap, hvr⟩ := contractEdge_vertexRows (starCode G R) plane.1 astar hrows2
  have hdist : ¬((starCode G R).rotationPermutation plane.1).SameCycle astar ((starCode G R).pairing astar) := by
    intro hc
    have := mem_row_of_sameCycle plane.1 hrows0 List.mem_cons_self ha0 hc
    rw [hpstar] at this
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp this
    have := (R.mem _ _).mp ha
    rw [(dname (E := E)).injective hae, starGraph_host_inr] at this
    exact absurd this (by simp)
  set embed := (starCode G R).contractEdgeDart plane.1 astar with hembed
  set lbl0 : Fin ((starCode G R).contractEdge plane.1 astar).dartCount → E × Bool :=
    fun x => toE e0 (dname.symm (embed x)) with hlbl0
  have hreal : ∀ x, ∃ e, (dname.symm (embed x)).1 = Sum.inl e := by
    intro x
    have hr := ((starCode G R).mem_range_contractEdgeDart plane.1 astar (embed x)).mp ⟨x, rfl⟩
    rcases hd : dname.symm (embed x) with ⟨_ | u, b⟩
    · exact ⟨_, rfl⟩
    · exfalso
      have hx : embed x = dname ((Sum.inr u, b) : Dart (E ⊕ Unit)) := by rw [← hd]; simp
      cases b
      · exact hr.2 (by rw [hx, hpstar])
      · exact hr.1 (by rw [hx, hastar])
  -- the terminal stars
  obtain ⟨hL0nd, hL0⟩ := term_list G R e0 true left hleft
  obtain ⟨hL1nd, hL1⟩ := term_list G R e0 false right (by rw [← hpstar]; exact hright)
  simp only [Bool.false_eq_true, ↓reduceIte] at hL0 hL1
  set L0 := left.map (toE e0 ∘ dname.symm) with hL0def
  set L1 := right.map (toE e0 ∘ dname.symm) with hL1def
  have hT0 := terminal_realized_neutral C G hO 0 (L0.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 0))])
    (star_items G C fun d hd => (hL0 d).mp hd)
    (by rw [starItems_exp]; exact length_eq_degree G hL0nd hL0) (hper 0)
  have hT1 := terminal_realized_neutral C G hO 1 (L1.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 1))])
    (star_items G C fun d hd => (hL1 d).mp hd)
    (by rw [starItems_exp]; exact length_eq_degree G hL1nd hL1) (hper 1)
  set items0 : List (Slot V E C.h) := L0.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 0))] with hi0
  set items1 : List (Slot V E C.h) := L1.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 1))] with hi1
  have hA := Realized.rotate C G hT0 1
  rw [List.rotate_cons_succ, List.rotate_zero] at hA
  have hJ := Realized.juxt C G hA hT1 (by simp)
  have hB := Realized.rotate C G hJ items0.length
  rw [List.append_assoc, List.rotate_append_length_eq] at hB
  have hlay : [Slot.term 0] ++ Slot.term 1 :: items1 ++ items0 =
      (Slot.term 0 :: Slot.term 1 :: (items1 ++ items0) : List (Slot V E C.h)) := by simp
  rw [hlay] at hB
  rcases rows' with _ | ⟨brow', rest'⟩
  · simp at hmap
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hb', hr'⟩ := hmap
  refine ⟨(starCode G R).contractEdge plane.1 astar, _, _, items1 ++ items0, rem0,
    ((starCode G R).contractEdge_isPlanar_iff plane.1 astar hdist).mpr plane,
    Finset.nodup_toList _, fun w => by simp [hrem0], fun i => by fin_cases i <;> simp, hB, ?_, ?_,
    lbl0, ?_, ?_, ?_, fun x => by simp, brow', rest', hvr, ?_, ?_⟩
  · intro ω ω' hω v hv
    simp only [Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hω (fun ω => ω (Sum.inl 0)) (by simp [hi0])
    · exact hω (fun ω => ω (Sum.inl 1)) (by simp [hi1])
  · intro i hi
    simp [hi0, hi1] at hi
  · intro x y hxy
    obtain ⟨e, he⟩ := hreal x
    obtain ⟨e', he'⟩ := hreal y
    exact embed.injective ((dname (E := E)).symm.injective (toE_inj he he' hxy))
  · intro x
    simp only [hlbl0]
    rw [(starCode G R).contractEdge_pairing plane.1 astar x]
    obtain ⟨z, hz⟩ := (dname (E := E)).surjective (embed x)
    rw [← hz, starCode_pairing, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [toE, reversePerm, mateEnd]
  · intro d
    right
    have hr := ((starCode G R).mem_range_contractEdgeDart plane.1 astar
      (dname ((Sum.inl d.1, d.2) : Dart (E ⊕ Unit)))).mpr
      ⟨fun h' => by have := (dname (E := E)).injective h'; simp at this,
       fun h' => by rw [hpstar] at h'; have := (dname (E := E)).injective h'; simp at this⟩
    obtain ⟨x, hx⟩ := hr
    exact ⟨x, by simp only [hlbl0]; rw [hx]; simp [toE]⟩
  · have e1 : brow'.map lbl0 = L0 ++ L1 := by
      have : brow'.map lbl0 = (brow'.map embed).map (toE e0 ∘ dname.symm) := by
        simp [List.map_map, hlbl0, Function.comp_def]
      rw [this, hb', List.map_append]
    have e2 : legs (items1 ++ items0) = L1 ++ L0 := by
      have t0 : legs ([Slot.tag (fun ω => ω (Sum.inl 0))] : List (Slot V E C.h)) = [] := rfl
      have t1 : legs ([Slot.tag (fun ω => ω (Sum.inl 1))] : List (Slot V E C.h)) = [] := rfl
      simp only [hi0, hi1, legs_append, legs_map_leg, t0, t1, List.append_nil]
    rw [e1, e2]
    exact List.isRotated_append
  · have : rest'.map (List.map lbl0) =
        (rest'.map (List.map embed)).map (List.map (toE e0 ∘ dname.symm)) := by
      simp [List.map_map, hlbl0, Function.comp_def]
    rw [this, hr']
    simp [List.map_map, Function.comp_def, horowdef]

/-- Without edges, connected vertices are equal. -/
theorem eq_of_eqvGen_of_isEmpty [IsEmpty E] {u v : Fin 2 ⊕ V}
    (h : Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) u v) : u = v := by
  induction h with
  | rel x y hxy => obtain ⟨e, -, -⟩ := hxy; exact isEmptyElim e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The network of the gadget graph** (C7(a)): a plane gadget graph with an ordered-boundary
drawing, connected, with neutral marks, is realized as a blob of all its vertices
and edges whose layout is the two terminals followed by readers that determine all outer
labels. -/
theorem exists_network_neutral (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (D : OrderedBoundaryDrawing G) (hconn : SymPlGH.FiniteType.GraphConnected G)
    (hper : ∀ i, G.degree (Sum.inl i) % L.period = 0) :
    ∃ φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
      Realized C G Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) ∧
      TagSep (E := E) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) Finset.univ := by
  classical
  obtain ⟨R, hR⟩ := exists_planeRows (starGraph G) (starGraph_planar G D)
  have hne : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h01 := eq_of_eqvGen_of_isEmpty G (hconn (Sum.inl 0) (Sum.inl 1))
    exact absurd h01 (by simp)
  obtain ⟨orow, horow, hornd, horlen, code, S, I, body, rem, h⟩ :=
    exists_initial_neutral G C hO R hR hper (Classical.choice hne)
  exact TreeInv.run C G hdiag hO hconn horow hornd horlen _ code S I body rem rfl h

end Network

section Tagged

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}

/-- A live tag is a current tag. -/
theorem live_current_neutral (D : NeutralCompilerData C M r) (t : D.F.Tag) (ht : D.F.G t ≠ 0) :
    IsCurrentTag C D.graph (D.tag t) := by
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y, D.F.G t x y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ht (Matrix.ext hall)
  have hφ : D.F.φ (D.F.G t x y) ≠ 0 := fun h0 =>
    hxy (D.F.φ.injective (by rw [h0, map_zero]))
  rw [D.G_eq] at hφ
  by_contra hc
  apply hφ
  simp [actTag, hc]

/-- The value of a tag matrix under `φ`: the residual and active matrices of the tag at the
labels of the two classes, when their outer labels are those of the marks. -/
theorem phi_neutralTagMatrix (D : NeutralCompilerData C M r) (t : D.F.Tag) (u v : Fin L.order) :
    D.F.φ (neutralTagMatrix D t u v) =
      if (C.label u).1 = (D.tag t).1 (.inl 0) ∧ (C.label v).1 = (D.tag t).1 (.inl 1) then
        resTag C D.graph D.lam D.ρn D.qn (D.tag t) (C.label u).2.1 (C.label v).2.1 *
          actTag C D.graph D.qn (D.tag t) (C.label u).2.2.1 (C.label v).2.2.1 else 0 := by
  unfold neutralTagMatrix
  rw [fibre_entry, apply_ite D.F.φ, map_zero, map_mul, D.R_eq, D.G_eq, D.outLabel_eq, D.inLabel_eq]

open scoped Classical in
/-- **The tag side of the slice**: the tag matrices of the tags read as `O ∘ z`. -/
theorem slice_tags_neutral (D : NeutralCompilerData C M r) (φs : List ((Fin 2 ⊕ D.V → Fin C.h) → Fin C.h))
    (d : (Fin 2 ⊕ D.V → Fin C.h) → Fin C.h) (u v : Fin L.order) (z : Fin φs.length → Fin L.order) :
    ∑ t ∈ Finset.univ.filter (fun t => (fun j => (φs.get j) (D.tag t).1) = fun j => (C.label (z j)).1),
        D.F.φ (neutralTagMatrix D t u v) =
      ∑ ω, tagInd C (List.ofFn z) (fun i => (φs.getD i d) ω) *
        ∑ k, if (C.label u).1 = ω (.inl 0) ∧ (C.label v).1 = ω (.inl 1) then
          resTag C D.graph D.lam D.ρn D.qn (ω, k) (C.label u).2.1 (C.label v).2.1 *
            actTag C D.graph D.qn (ω, k) (C.label u).2.2.1 (C.label v).2.2.1 else 0 := by
  classical
  rw [Finset.sum_filter]
  simp only [phi_neutralTagMatrix]
  rw [← D.tag.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tagInd_ofFn]
  have hget : (fun j : Fin φs.length => (φs.getD j d) ω) = fun j => (φs.get j) ω := by
    funext j
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  rw [hget]
  simp only [outer, List.get_eq_getElem]
  by_cases hc : (fun j : Fin φs.length => φs[(j : ℕ)] ω) = fun j => (C.label (z j)).1
  · simp [hc]
  · simp [hc]

open scoped Classical in
/-- **The tagged coupon of compiler data at neutral terminals** (Lemma 38.3): an encoding `enc` of the tags by the
outer labels read at `t₀` reader marks, injective on the admissible tags (the current tags), and an approximable coupon
with two marks and the reader marks whose slice at reader labels `z` is the sum of the tag
matrices of the tags with `enc t = O ∘ z`. -/
theorem exists_taggedCoupon_neutral (D : NeutralCompilerData C M r) (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (hE : (fun x : Fin 2 → Fin L.order => eIndF C (x 0) (x 1)) ∈ ApproxEven P L 2) :
    ∃ (t₀ : ℕ) (enc : D.F.Tag → Fin t₀ → Fin C.h) (coupon : (Fin (2 + t₀) → Fin L.order) → ℂ),
      coupon ∈ ApproxEven P L (2 + t₀) ∧
      (∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
        ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
          D.F.φ (neutralTagMatrix D t u v)) ∧
      ∀ t t', IsCurrentTag C D.graph (D.tag t) → IsCurrentTag C D.graph (D.tag t') →
        enc t = enc t' → t = t' := by
  obtain ⟨Dr⟩ := D.drawing
  obtain ⟨φs, hR, hT⟩ := exists_network_neutral D.graph C hdiag hO Dr D.connected
    (fun i => Nat.mod_eq_zero_of_dvd (D.degree_mark i))
  obtain ⟨-, -, g, hg, c, hc, hval⟩ := hR
  have hg0 : g ∈ GList P L (2 + φs.length) (fun _ => 0) := by
    refine glist_zero (GList.cast hg (by simp; omega)) fun j hj => ?_
    have hjl : j < (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag : List (Slot D.V D.E C.h)).length := by
      simp; omega
    rw [List.getD_eq_getElem _ _ hjl]
    have hm := List.getElem_mem hjl
    generalize (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag : List (Slot D.V D.E C.h))[j]'hjl = s at hm ⊢
    simp only [List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨φ, _, rfl⟩ <;> rfl
  obtain ⟨F, hF, hFv⟩ := coupon_network C hE hg0
  have hrs : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  set K : ℂ := (L.rowSize : ℂ) * ((L.rowSize : ℂ) * c) with hK
  have hK0 : K ≠ 0 := mul_ne_zero hrs (mul_ne_zero hrs hc)
  set d : (Fin 2 ⊕ D.V → Fin C.h) → Fin C.h := fun ω => ω (.inl 0) with hd
  refine ⟨φs.length, fun t j => (φs.get j) (D.tag t).1, fun x => K⁻¹ * F (List.ofFn x), ?_, ?_, ?_⟩
  · exact (gradedApprox_zero_iff _).mp (GList.smul hF K⁻¹)
  · intro u v z
    have hl : List.ofFn (Fin.append ![u, v] z) = u :: v :: List.ofFn z := by
      rw [List.ofFn_fin_append]
      simp
    simp only [hl]
    rw [hFv u v _ (by simp), slice_tags_neutral C D φs d u v z]
    have hg' : ∀ c0 c1, g (c0 :: c1 :: List.ofFn z) = c * blobVal C D.graph Finset.univ Finset.univ
        (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) (c0 :: c1 :: List.ofFn z) :=
      fun c0 c1 => hval _ (by simp)
    simp only [hg']
    have hpull : (L.rowSize : ℂ) * ∑ c1, eIndF C v c1 * ((L.rowSize : ℂ) * ∑ c0, eIndF C u c0 *
        (c * blobVal C D.graph Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag)
          (c0 :: c1 :: List.ofFn z))) =
        K * ∑ c1, eIndF C v c1 * ∑ c0, eIndF C u c0 *
          blobVal C D.graph Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag)
            (c0 :: c1 :: List.ofFn z) := by
      simp only [hK, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c0 _ => ?_
      ring
    rw [hpull, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul,
      eSum_blob C D.graph φs d u v (List.ofFn z) (by simp)]
    have hws := weighted_split_neutral C D.graph D.lam D.ρn D.qn
      (fun i => Nat.mod_eq_zero_of_dvd (D.degree_mark i)) D.moment
      (fun ω => tagInd C (List.ofFn z) (fun i => (φs.getD i d) ω))
      ![((C.label u).1, (C.label u).2.1, (C.label u).2.2.1), ((C.label v).1, (C.label v).2.1, (C.label v).2.2.1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hws
    exact hws
  · intro t t' h1 h2 he
    have hω : (D.tag t).1 = (D.tag t').1 := by
      funext w
      refine hT _ _ (fun φ hφ => ?_) w (Finset.mem_univ _)
      simp only [List.mem_cons, reduceCtorEq, List.mem_map, Slot.tag.injEq, false_or] at hφ
      obtain ⟨φ', hφ', rfl⟩ := hφ
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hφ'
      exact congrFun he j
    rw [← Prod.mk.eta (p := D.tag t)] at h1
    rw [← Prod.mk.eta (p := D.tag t'), ← hω] at h2
    exact D.tag.injective (Prod.ext hω (current_unique C D.graph _ _ _ h1 h2))

end Tagged

end SymPlGH.Hardness.Ordinary.Coupon

namespace SymPlGH.Paper.Tags

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **Lemma 38.3(i)** on a given gadget: for every connected gadget `G` of the pump with two
distinct neutral terminals (degrees multiples of the period) and a drawing with the terminals on the
outer face, the reading `M` of the pump has compiler data on `G`: the factorization over the
assignments of two outer labels to the vertices of `G`, over a number field closed under
conjugation, with the active matrices sums of a quadratic phase over the inner vertices. -/
theorem compilerData_of_gadget_neutral (hC : MomentForm C)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) (hr : 0 < r) (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom)
    (hX : IsExtremalPump P L X) (hord : 2 ≤ L.order)
    {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) (hconn : GraphConnected G)
    (hdeg : ∀ i, L.period ∣ G.degree (.inl i)) (κ0 : ℂ) (hκ0 : κ0 ≠ 0)
    (hXcv : ∀ i j,
      (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j]) :
    ∃ D : NeutralCompilerData C M r, ∃ (_ : D.V = V) (_ : D.E = E), HEq D.graph G := by
  obtain ⟨lam, ρn, qn, hsq, hρ, hq, hmom⟩ := exists_momentData C hC
  let T := (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)
  let c0C : ℂ := (r : ℂ) * κ0 / (C.h : ℂ) ^ 2
  let S : Fin L.order → Fin L.order → ℂ := fun u v => ∑ t : T,
    if (C.label u).1 = t.1 (.inl 0) ∧ (C.label v).1 = t.1 (.inl 1) then
      resTag C G lam ρn qn t (C.label u).2.1 (C.label v).2.1 *
        actTag C G qn t (C.label u).2.2.1 (C.label v).2.2.1 else 0
  have hread : ∀ u v, P.field.complexEmbedding (M u v) = c0C * S u v :=
    reading_eq_neutral C G lam ρn qn (fun i => Nat.mod_eq_zero_of_dvd (hdeg i)) hmom κ0 hXcv M r hM
  have hh : (C.h : ℂ) ≠ 0 := by
    have := C.two_le_h
    exact_mod_cast (by omega : C.h ≠ 0)
  have hc0ne : c0C ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hκ0) (pow_ne_zero 2 hh)
  have hc0 : IsAlgebraic ℚ c0C := by
    let u : Fin L.order := ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := hX.2.1 u
    have hMuv : P.field.complexEmbedding (M u v) = r * X u v := by
      have := congrFun (congrFun hM u) v
      simpa using this
    have hne : P.field.complexEmbedding (M u v) ≠ 0 := by
      rw [hMuv]
      exact mul_ne_zero (by exact_mod_cast hr.ne') (by exact_mod_cast hv)
    have hS : IsAlgebraic ℚ (S u v) := by
      rw [← mem_alg_iff]
      refine Subalgebra.sum_mem _ fun t _ => ?_
      split_ifs
      · exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (resTag_alg C G lam ρn qn hsq hρ _ _ _))
          (mem_alg_iff.mpr (actTag_alg C G qn hq _ _ _))
      · exact Subalgebra.zero_mem _
    have hSne : S u v ≠ 0 := fun h => hne (by rw [hread u v, h, mul_zero])
    have e : c0C = P.field.complexEmbedding (M u v) * (S u v)⁻¹ := by
      rw [hread u v, mul_assoc, mul_inv_cancel₀ hSne, mul_one]
    rw [e, ← mem_alg_iff]
    exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (P.field.isAlgebraic_complexEmbedding _))
      (mem_alg_iff.mpr (IsAlgebraic.inv_iff.mpr hS))
  let vals : Unit ⊕ Unit ⊕ (T × Fin C.s × Fin C.s) → ℂ :=
    Sum.elim (fun _ => c0C) (Sum.elim (fun _ => Complex.I) (fun x => resTag C G lam ρn qn x.1 x.2.1 x.2.2))
  have halg : ∀ i, IsAlgebraic ℚ (vals i) := by
    rintro (_ | _ | x)
    · exact hc0
    · exact isAlgebraic_I
    · exact resTag_alg C G lam ρn qn hsq hρ _ _ _
  obtain ⟨F₀, old₀, w₀, hold₀, hw₀⟩ := SymPlGH.Record.Direct.exists_overfieldValues P.field vals halg
  let F₁ := F₀.conjugateExtension
  let ι₁ : F₀.K →+* F₁.K := F₀.conjugateExtensionMap.toRingHom
  let old : P.field.K →+* F₁.K := ι₁.comp old₀.toRingHom
  let w : Unit ⊕ Unit ⊕ (T × Fin C.s × Fin C.s) → F₁.K := fun i => ι₁ (w₀ i)
  have hold : ∀ z, F₁.complexEmbedding (old z) = P.field.complexEmbedding z := hold₀
  have hw : ∀ i, F₁.complexEmbedding (w i) = vals i := hw₀
  let σK : F₁.K →+* F₁.K := conjugateClosedExactFieldConj F₀.extensionConstants
  have hσK : ∀ z, F₁.complexEmbedding (σK z) = starRingEnd ℂ (F₁.complexEmbedding z) :=
    fun z => conjugateClosedExactFieldConj_complex F₀.extensionConstants z
  have : NumberField F₁.K := SymPlGH.FiniteType.ExactFieldPresentation.numberField F₁
  let φ : F₁.K →+* ℂ := F₁.complexEmbedding
  have : CharZero F₁.K := RingHom.charZero φ
  let iK : F₁.K := w (Sum.inr (Sum.inl ()))
  have hiK : φ iK = Complex.I := hw _
  let Qt : T → PhaseForm (Fin C.e ⊕ Fin C.e ⊕ V × Fin C.e) := fun t =>
    if hc : IsCurrentTag C G t then Classical.choose (actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq)
    else ⟨0, 0, 0⟩
  have hQt : ∀ t (hc : IsCurrentTag C G t) x0 x1, actMat C G qn t.1 t.2 x0 x1 =
      ∑ z : V × Fin C.e → ZMod 2, ipow ((Qt t).eval (Sum.elim x0 (Sum.elim x1 z))) := by
    intro t hc
    simp only [Qt, hc, ↓reduceDIte]
    exact Classical.choose_spec (actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq)
  let pureK : T → Matrix (Cube C.e) (Cube C.e) F₁.K := fun t x0 x1 =>
    if IsCurrentTag C G t then ∑ z : V × Fin C.e → ZMod 2, kpow iK ((Qt t).eval (Sum.elim x0 (Sum.elim x1 z)))
    else 0
  let constK : T → F₁.K := fun _ => (C.h : F₁.K) ^ Fintype.card (Fin 2 ⊕ V)
  have hG : ∀ t x0 x1, φ ((constK t • pureK t) x0 x1) = actTag C G qn t x0 x1 := by
    intro t x0 x1
    show φ (constK t * pureK t x0 x1) = actTag C G qn t x0 x1
    simp only [constK, pureK, actTag]
    by_cases hc : IsCurrentTag C G t
    · simp only [hc, ↓reduceIte, map_mul, map_pow, map_natCast, map_sum, map_kpow φ hiK, Matrix.smul_apply,
        smul_eq_mul, hQt t hc]
    · simp [hc]
  have hc0K : w (Sum.inl ()) ≠ 0 := by
    intro h
    have := hw (Sum.inl ())
    rw [h, map_zero] at this
    exact hc0ne this.symm
  let Rk : T → Matrix (Fin C.s) (Fin C.s) F₁.K := fun t p p' => w (Sum.inr (Sum.inr (t, p, p')))
  let Gk : T → Matrix (Cube C.e) (Cube C.e) F₁.K := fun t => constK t • pureK t
  have hfactor : M.map old = w (Sum.inl ()) • ∑ t : T,
      (fibreInclusion (K := F₁.K) C.label (t.1 (.inl 0)) *
        Matrix.kroneckerMap (· * ·) (Rk t) (Gk t)) *
        (fibreInclusion (K := F₁.K) C.label (t.1 (.inl 1))).transpose := by
    ext u v
    apply φ.injective
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, map_mul, map_sum]
    simp only [fibre_entry]
    change φ (old (M u v)) = _
    rw [hold, hread u v, hw (Sum.inl ())]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [map_mul, hG]
      congr 1
      exact (hw (Sum.inr (Sum.inr (t, _, _)))).symm
    · rw [map_zero]
  let F : CompilerFactorization C M :=
    { K' := F₁.K
      j := old
      φ := φ
      compat := RingHom.ext hold
      Tag := T
      c0 := w (Sum.inl ())
      c0_ne_zero := hc0K
      inLabel := fun t => t.1 (.inl 1)
      outLabel := fun t => t.1 (.inl 0)
      R := Rk
      G := Gk
      factor := hfactor }
  have hconst : ∀ t, constK t ≠ 0 := fun _ =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := C.two_le_h; omega))
  have hpure : ∀ t, PureCircuit iK (pureK t) := by
    intro t
    by_cases hc : IsCurrentTag C G t
    · exact ⟨V × Fin C.e, inferInstance, inferInstance, Qt t, fun x y => by simp only [pureK, hc, ↓reduceIte]⟩
    · have : pureK t = 0 := by
        ext x0 x1
        simp [pureK, hc]
      rw [this]
      exact pureCircuit_zero φ hiK
  refine ⟨{
    V := V
    E := E
    graph := G
    drawing := hD
    connected := hconn
    degree_mark := hdeg
    κ0 := κ0
    κ0_ne := hκ0
    classValue := hXcv
    lam := lam
    ρn := ρn
    qn := qn
    sqrt_algebraic := hsq
    ρn_algebraic := hρ
    qn_quad := hq
    moment := hmom
    F := F
    gauss := {
      iK := iK
      iK_map := hiK
      const := constK
      const_ne := hconst
      pure := pureK
      G_eq := fun _ => rfl
      pure_circuit := hpure }
    tag := Equiv.refl T
    outLabel_eq := fun _ => rfl
    inLabel_eq := fun _ => rfl
    R_eq := fun t p p' => hw (Sum.inr (Sum.inr (t, p, p')))
    G_eq := hG
    c0_eq := hw (Sum.inl ())
    σ := σK
    σ_conj := hσK }, rfl, rfl, HEq.rfl⟩

end SymPlGH.Paper.Tags
