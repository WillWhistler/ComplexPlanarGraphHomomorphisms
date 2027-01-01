module

public import SymPlGH.Evaluation.Parity.BTwoNet
public import SymPlGH.Evaluation.Parity.OpenClass

/-!
# The ring of four bowties (Lemma 16.3)

The **ring of four bowties** (`bowtieRing h`, for a period `h`) is the gadget with the two
terminals `u = 0`, `u' = 1` and ten inner vertices, made of eight triangles: a triangle has an
apex joined by an edge to each of two vertices that are joined to each other by a conjugate
edge; in a conjugated triangle the two sides at the apex are conjugate edges and the base is an
edge; a conjugate edge is a bundle of `h - 1` parallel edges. With the inner vertices
`v₁, v₂, v₃, v'₁, v'₂, v'₃, y₁, …, y₄` the triangles are
`(v₁; y₁, u)`, `(v'₁; y₁, u')⁻`, `(v₁; y₂, v₂)⁻`, `(v'₁; y₂, v'₂)`,
`(v₃; y₃, v₂)`, `(v'₃; y₃, v'₂)⁻`, `(v₃; y₄, u)⁻`, `(v'₃; y₄, u')` (apex first, `⁻` for a
conjugated triangle). Every vertex has degree `2h`.

At an ordinary lift with unit diagonal, of order `m`, with `t` colours in a twin class, the
value on twin classes of the ring at the indices `(a', a)` of `(u, u')` is `m⁷ t¹⁰ Y₂(a, a')`
(`classTwoMark_bowtieRing`), where `Y₂ = B₂` is the positive matrix of the slices.

**Lemma 16.3** (`slices_commute_of_bowtieRing_torsion`): if the value of the ring of four
bowties is torsion, the slices of the core commute. In particular they commute at finite type
(`slices_commute_of_ordinaryFRT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Faces

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType SymPlGH.Evaluation.Parity
open scoped BigOperators Classical Matrix

/-! ### The gadget -/

/-- The terminal `u`. -/
abbrev rU : Fin 2 ⊕ Fin 10 := .inl 0
/-- The terminal `u'`. -/
abbrev rU' : Fin 2 ⊕ Fin 10 := .inl 1
/-- `v'₃`. -/
abbrev rP3 : Fin 2 ⊕ Fin 10 := .inr 0
/-- `v₃`. -/
abbrev rR3 : Fin 2 ⊕ Fin 10 := .inr 1
/-- `y₄`. -/
abbrev rC4 : Fin 2 ⊕ Fin 10 := .inr 2
/-- `v'₂`. -/
abbrev rP2 : Fin 2 ⊕ Fin 10 := .inr 3
/-- `v₂`. -/
abbrev rR2 : Fin 2 ⊕ Fin 10 := .inr 4
/-- `y₃`. -/
abbrev rC3 : Fin 2 ⊕ Fin 10 := .inr 5
/-- `v'₁`. -/
abbrev rP1 : Fin 2 ⊕ Fin 10 := .inr 6
/-- `v₁`. -/
abbrev rR1 : Fin 2 ⊕ Fin 10 := .inr 7
/-- `y₂`. -/
abbrev rC2 : Fin 2 ⊕ Fin 10 := .inr 8
/-- `y₁`. -/
abbrev rC1 : Fin 2 ⊕ Fin 10 := .inr 9

/-- The twenty-four sides of the eight triangles of the ring: their two ends, and whether the
side is a conjugate edge. -/
def ringSides : Fin 24 → (Fin 2 ⊕ Fin 10) × (Fin 2 ⊕ Fin 10) × Bool :=
  ![(rC1, rP1, true), (rP1, rU', true), (rC1, rU', false),
    (rC1, rR1, false), (rR1, rU, false), (rC1, rU, true),
    (rC2, rP1, false), (rP1, rP2, false), (rC2, rP2, true),
    (rC2, rR1, true), (rR1, rR2, true), (rC2, rR2, false),
    (rC3, rP3, true), (rP3, rP2, true), (rC3, rP2, false),
    (rC3, rR3, false), (rR3, rR2, false), (rC3, rR2, true),
    (rC4, rP3, false), (rP3, rU', false), (rC4, rU', true),
    (rC4, rR3, true), (rR3, rU, true), (rC4, rU, false)]

/-- The number of parallel edges of a side: `h - 1` for a conjugate edge, one for an edge. -/
def ringMult (h : ℕ) (s : Fin 24) : ℕ := if (ringSides s).2.2 then h - 1 else 1

/-- **The ring of four bowties**, for the period `h`. -/
def bowtieRing (h : ℕ) : PlanarHom.MultiGraph (Fin 2 ⊕ Fin 10) (Σ s : Fin 24, Fin (ringMult h s)) where
  src e := (ringSides e.1).1
  dst e := (ringSides e.1).2.1

theorem card_src (h : ℕ) (v : Fin 2 ⊕ Fin 10)
    [DecidablePred fun e : (Σ s : Fin 24, Fin (ringMult h s)) => (bowtieRing h).src e = v] :
    (Finset.univ.filter fun e => (bowtieRing h).src e = v).card =
      ∑ s, if (ringSides s).1 = v then ringMult h s else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : (ringSides s).1 = v
  · rw [ite_eq_left hs, Finset.sum_congr rfl fun j _ =>
      ite_eq_left (show (bowtieRing h).src ⟨s, j⟩ = v from hs)]
    simp
  · rw [ite_eq_right hs, Finset.sum_congr rfl fun j _ =>
      ite_eq_right (show ¬ (bowtieRing h).src ⟨s, j⟩ = v from hs)]
    simp

theorem card_dst (h : ℕ) (v : Fin 2 ⊕ Fin 10)
    [DecidablePred fun e : (Σ s : Fin 24, Fin (ringMult h s)) => (bowtieRing h).dst e = v] :
    (Finset.univ.filter fun e => (bowtieRing h).dst e = v).card =
      ∑ s, if (ringSides s).2.1 = v then ringMult h s else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : (ringSides s).2.1 = v
  · rw [ite_eq_left hs, Finset.sum_congr rfl fun j _ =>
      ite_eq_left (show (bowtieRing h).dst ⟨s, j⟩ = v from hs)]
    simp
  · rw [ite_eq_right hs, Finset.sum_congr rfl fun j _ =>
      ite_eq_right (show ¬ (bowtieRing h).dst ⟨s, j⟩ = v from hs)]
    simp

/-- Every inner vertex of the ring has degree `2h`. -/
theorem bowtieRing_degree_inner {h : ℕ} (hh : 1 ≤ h) (v : Fin 10) :
    (bowtieRing h).degree (.inr v) = 2 * h := by
  unfold PlanarHom.MultiGraph.degree
  rw [card_src, card_dst]
  fin_cases v <;> simp [Fin.sum_univ_succ, ringSides, ringMult] <;> omega

/-! ### The value on twin classes -/

section Value

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)

/-- At a multiple of the period every moment is the size `t` of a twin class. -/
theorem liftMoment_two_period (a : Fin L.order) :
    liftMoment L a (2 * L.period) = L.rowSize := by
  unfold liftMoment
  have e : ∀ x, (if L.rowClass x = a then L.rowPhase x ^ (2 * L.period) else 0) =
      if L.rowClass x = a then (1 : ℂ) else 0 := fun x => by
    rw [mul_comm, pow_mul, L.toPeriodicLift.rowPhase_pow_period, one_pow]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_boole, ← L.row_card a,
    Fintype.card_subtype]

theorem sum_vec_succ {X M : Type} [Fintype X] [AddCommMonoid M] {k : ℕ}
    (F : (Fin (k + 1) → X) → M) :
    ∑ β, F β = ∑ x, ∑ β : Fin k → X, F (Matrix.vecCons x β) := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_vec_zero {X M : Type} [Fintype X] [AddCommMonoid M] (F : (Fin 0 → X) → M) :
    ∑ β, F β = F ![] := by
  rw [Fintype.sum_unique]
  congr 1

/-- A sum over the functions on ten points as ten nested sums. -/
theorem sum_fin_ten {X M : Type} [Fintype X] [AddCommMonoid M] (F : (Fin 10 → X) → M) :
    ∑ β, F β = ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ x6, ∑ x7, ∑ x8, ∑ x9,
      F ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] := by
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_succ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_vec_zero]

/-- The product of the edge weights of the ring is the product of the four bowties. -/
theorem ring_weight (pin : Fin 2 → Fin L.order) (x : Fin 10 → Fin L.order) :
    ∏ e : (Σ s : Fin 24, Fin (ringMult L.period s)),
        L.core (Sum.elim pin x ((bowtieRing L.period).src e))
          (Sum.elim pin x ((bowtieRing L.period).dst e)) =
      (triangleDataOfLift L hdiag).qTie (x 9) (pin 1) (x 6) (pin 0) (x 7) *
        (triangleDataOfLift L hdiag).qsTie (x 8) (x 6) (x 3) (x 7) (x 4) *
        (triangleDataOfLift L hdiag).qTie (x 5) (x 3) (x 0) (x 4) (x 1) *
        (triangleDataOfLift L hdiag).qsTie (x 2) (x 0) (pin 1) (x 1) (pin 0) := by
  have hp : ∀ i j, L.core i j ^ (L.period - 1) = star (L.core i j) := lift_core_pow_pred L
  rw [Fintype.prod_sigma]
  simp only [bowtieRing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Fin.prod_univ_succ, ringSides, ringMult, TriangleData.qTie,
    TriangleData.qsTie, triangleDataOfLift, hp]
  ring

/-- The four applications of the averages, written out. -/
theorem chain_four_sum (a b : Fin L.order) :
    (L.order : ℂ) ^ 8 * chainX L (triangleDataOfLift L hdiag) 4 a b a b =
      ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ x6, ∑ x7, ∑ x8, ∑ x9,
        (triangleDataOfLift L hdiag).qTie x9 a x6 b x7 *
          (triangleDataOfLift L hdiag).qsTie x8 x6 x3 x7 x4 *
          (triangleDataOfLift L hdiag).qTie x5 x3 x0 x4 x1 *
          (triangleDataOfLift L hdiag).qsTie x2 x0 a x1 b := by
  set D := triangleDataOfLift L hdiag
  have h1 : ∀ p' r', (L.order : ℂ) ^ 2 * chainX L D 1 a b p' r' = ∑ c, D.qTie c a p' b r' := by
    intro p' r'
    simp only [chainX, Nat.zero_mod, ite_true]
    rw [D.Q_entry, TriangleData.sum_unit]
  have h2 : ∀ p' r', (L.order : ℂ) ^ 4 * chainX L D 2 a b p' r' =
      ∑ p, ∑ r, ∑ c, (∑ c1, D.qTie c1 a p b r) * D.qsTie c p p' r r' := by
    intro p' r'
    have e : chainX L D 2 a b = D.Qs (chainX L D 1 a b) := by simp [chainX]
    rw [e, show (L.order : ℂ) ^ 4 = (L.order : ℂ) ^ 2 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
      D.Qs_entry]
    simp only [Finset.mul_sum, ← h1]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h3 : ∀ p' r', (L.order : ℂ) ^ 6 * chainX L D 3 a b p' r' =
      ∑ p, ∑ r, ∑ c, (∑ p₁, ∑ r₁, ∑ c₁, (∑ c1, D.qTie c1 a p₁ b r₁) * D.qsTie c₁ p₁ p r₁ r) *
        D.qTie c p p' r r' := by
    intro p' r'
    have e : chainX L D 3 a b = D.Q (chainX L D 2 a b) := by simp [chainX]
    rw [e, show (L.order : ℂ) ^ 6 = (L.order : ℂ) ^ 4 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
      D.Q_entry]
    simp only [Finset.mul_sum, ← h2]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have e : chainX L D 4 a b = D.Qs (chainX L D 3 a b) := by simp [chainX]
  rw [e, show (L.order : ℂ) ^ 8 = (L.order : ℂ) ^ 6 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
    D.Qs_entry]
  simp only [Finset.mul_sum, ← mul_assoc, h3, Finset.sum_mul]

/-- **The value on twin classes of the ring of four bowties** is `m⁷ t¹⁰ Y₂(a, a')` at the
indices `a'` of `u` and `a` of `u'`. -/
theorem classTwoMark_bowtieRing (pin : Fin 2 → Fin L.order) :
    classTwoMark L (bowtieRing L.period) pin =
      (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * (triangleDataOfLift L hdiag).B2 (pin 1) (pin 0) := by
  have hp : 1 ≤ L.period := L.toPeriodicLift.period_pos
  have hn : (L.order : ℂ) ≠ 0 := (triangleDataOfLift L hdiag).n_ne_zero
  have hB : (L.order : ℂ) ^ 8 * chainX L (triangleDataOfLift L hdiag) 4 (pin 1) (pin 0) (pin 1) (pin 0) =
      (L.order : ℂ) ^ 7 * (triangleDataOfLift L hdiag).B2 (pin 1) (pin 0) := by
    have e4 : chainX L (triangleDataOfLift L hdiag) 4 (pin 1) (pin 0) =
        (triangleDataOfLift L hdiag).T ((triangleDataOfLift L hdiag).T
          (TriangleData.unit (pin 1) (pin 0))) := by
      simp [chainX, TriangleData.T]
    rw [e4, TriangleData.B2, TriangleData.ip_unit]
    field_simp
  have hmom : ∀ a : Fin 10 → Fin L.order,
      (∏ v, liftMoment L (a v) (PlanarHom.MultiGraph.degree (bowtieRing L.period) (.inr v))) =
        (L.rowSize : ℂ) ^ 10 := by
    intro a
    rw [Finset.prod_congr rfl fun v _ => by rw [bowtieRing_degree_inner hp v, liftMoment_two_period],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold classTwoMark
  rw [Finset.sum_congr rfl fun a _ => by rw [hmom a, ring_weight L hdiag pin a]]
  rw [← Finset.mul_sum, mul_comm ((L.order : ℂ) ^ 7), mul_assoc, ← hB, chain_four_sum]
  congr 1
  have key := sum_fin_ten (fun x : Fin 10 → Fin L.order =>
    (triangleDataOfLift L hdiag).qTie (x 9) (pin 1) (x 6) (pin 0) (x 7) *
      (triangleDataOfLift L hdiag).qsTie (x 8) (x 6) (x 3) (x 7) (x 4) *
      (triangleDataOfLift L hdiag).qTie (x 5) (x 3) (x 0) (x 4) (x 1) *
      (triangleDataOfLift L hdiag).qsTie (x 2) (x 0) (pin 1) (x 1) (pin 0))
  convert key using 1
  · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · rfl

end Value

/-! ### Lemma 16.3 -/

section Dual

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)

/-- The value of the ring of four bowties at the colours of its two terminals. -/
def bowtieRingValue (x : Fin 2 → Fin q) : ℂ :=
  P.field.complexEmbedding
    (boundaryGraphValue (bowtieRing L.period) (fun _ => Matrix.of P.interaction.table) (fun _ => 1) x)

theorem phases_pow_period (x : Fin 2 → Fin q) :
    (∏ i, L.rowPhase (x i) ^ (bowtieRing L.period).degree (.inl i)) ^ L.period = 1 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, L.toPeriodicLift.rowPhase_pow_period, one_pow]

theorem phases_ne_zero (x : Fin 2 → Fin q) :
    (∏ i, L.rowPhase (x i) ^ (bowtieRing L.period).degree (.inl i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (L.rowPhase_ne_zero _)

/-- **Lemma 16.3**: if the value of the ring of four bowties is torsion, the slices of the
core commute. -/
theorem slices_commute_of_bowtieRing_torsion (htor : HasTorsionRatios (bowtieRingValue L))
    (a b : Fin L.order) :
    Commute ((triangleDataOfLift L hdiag).U a) ((triangleDataOfLift L hdiag).U b) := by
  set D := triangleDataOfLift L hdiag
  have hn : (L.order : ℂ) ≠ 0 := D.n_ne_zero
  have ht : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  have hsurj : Function.Surjective L.rowClass := by
    intro a
    have : 0 < Fintype.card {x // L.rowClass x = a} := L.row_card a ▸ L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have hval : ∀ x : Fin 2 → Fin q, bowtieRingValue L x =
      L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult L.period s)) *
        (∏ i, L.rowPhase (x i) ^ (bowtieRing L.period).degree (.inl i)) *
        ((L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * D.B2 (L.rowClass (x 1)) (L.rowClass (x 0))) := by
    intro x
    rw [bowtieRingValue, ordinary_eq_classTwoMark, classTwoMark_bowtieRing L hdiag]
    rfl
  apply D.commute_of_B2
  intro c d
  obtain ⟨r, hr, hB⟩ := D.B2_pos c d
  obtain ⟨xc, hxc⟩ := hsurj c
  obtain ⟨xd, hxd⟩ := hsurj d
  let x1 : Fin 2 → Fin q := ![xd, xc]
  let x2 : Fin 2 → Fin q := ![xc, xc]
  have hS : L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult L.period s)) ≠ 0 :=
    pow_ne_zero _ L.scale_ne_zero
  have e1 : bowtieRingValue L x1 = L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult L.period s)) *
      (∏ i, L.rowPhase (x1 i) ^ (bowtieRing L.period).degree (.inl i)) *
      ((L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * r) := by
    rw [hval]
    simp only [x1, Matrix.cons_val_one, Matrix.cons_val_zero, hxc, hxd, hB]
  have e2 : bowtieRingValue L x2 = L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult L.period s)) *
      (∏ i, L.rowPhase (x2 i) ^ (bowtieRing L.period).degree (.inl i)) *
      ((L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10) := by
    rw [hval]
    simp only [x2, Matrix.cons_val_one, Matrix.cons_val_zero, hxc, D.B2_self, mul_one]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hK : (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ ht)
  have h1 : bowtieRingValue L x1 ≠ 0 := by
    rw [e1]; exact mul_ne_zero (mul_ne_zero hS (phases_ne_zero L x1)) (mul_ne_zero hK hr0)
  have h2 : bowtieRingValue L x2 ≠ 0 := by
    rw [e2]; exact mul_ne_zero (mul_ne_zero hS (phases_ne_zero L x2)) hK
  have hrat := htor x1 x2 h1 h2
  set Φ1 := ∏ i, L.rowPhase (x1 i) ^ (bowtieRing L.period).degree (.inl i)
  set Φ2 := ∏ i, L.rowPhase (x2 i) ^ (bowtieRing L.period).degree (.inl i)
  have hΦ1 := phases_ne_zero L x1
  have hΦ2 := phases_ne_zero L x2
  have eq : (r : ℂ) = bowtieRingValue L x1 / bowtieRingValue L x2 * (Φ2 / Φ1) := by
    rw [e1, e2]
    field_simp
    exact (div_self (mul_ne_zero hΦ1 hΦ2)).symm
  have hph : IsOfFinOrder (Φ2 / Φ1) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨L.period, L.toPeriodicLift.period_pos, ?_⟩
    rw [div_pow, phases_pow_period L x2, phases_pow_period L x1, div_one]
  have hfin : IsOfFinOrder (r : ℂ) := by
    rw [eq]; exact hrat.mul hph
  rw [hB, TriangleData.eq_one_of_pos_of_finOrder hr hfin]
  simp

/-- **Lemma 16.3, at finite type**: the slices of the core of an ordinary sheet of finite
type with unit diagonal commute. -/
theorem slices_commute_of_ordinaryFRT (frt : OrdinaryFRT P.interaction.table) (a b : Fin L.order) :
    Commute ((triangleDataOfLift L hdiag).U a) ((triangleDataOfLift L hdiag).U b) :=
  commute_of_ordinaryFRT L hdiag frt a b

end Dual

end SymPlGH.Paper.Faces

end
