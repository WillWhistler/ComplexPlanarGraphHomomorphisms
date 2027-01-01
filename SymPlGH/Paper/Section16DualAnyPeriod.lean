module

public import SymPlGH.Paper.PrintedFirstB2
public import SymPlGH.Paper.OpeningPeriod

/-!
# Lemma 16.3 at every period

The ring of four bowties is built from conjugate edges, bundles of `ℓ - 1` parallel edges for the
fixed period `ℓ`; a period is any even positive `ℓ` with `θ_x^ℓ = H(a, a')^ℓ = 1` throughout. The
clauses (c) and (d) of Lemma 16.3 hold at every period.

* `classTwoMark_bowtieRing_at`: the value on twin classes of `bowtieRing ℓ` is `m⁷ t¹⁰ Y₂`.
* `slices_commute_of_bowtieRing_torsion_at`: if the value of `bowtieRing ℓ` is torsion, the slices
  commute.
* `lemma_16_3_printed_full`: **Lemma 16.3** in full, (c) and (d) at every period.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Faces

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType SymPlGH.Evaluation.Parity
open scoped BigOperators Classical Matrix

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) {ℓ : ℕ}
  (hℓ : L.toPeriodicLift.IsPeriod ℓ)

include hℓ in
/-- At twice a period every moment is the size `t` of a twin class. -/
theorem liftMoment_two_period_at (a : Fin L.order) :
    liftMoment L a (2 * ℓ) = L.rowSize := by
  unfold liftMoment
  have e : ∀ x, (if L.rowClass x = a then L.rowPhase x ^ (2 * ℓ) else 0) =
      if L.rowClass x = a then (1 : ℂ) else 0 := fun x => by
    rw [mul_comm, pow_mul, hℓ.rowPhase_pow, one_pow]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_boole, ← L.row_card a,
    Fintype.card_subtype]

include hℓ in
/-- The product of the edge weights of the ring at the period `ℓ` is the product of the four
bowties. -/
theorem ring_weight_at (pin : Fin 2 → Fin L.order) (x : Fin 10 → Fin L.order) :
    ∏ e : (Σ s : Fin 24, Fin (ringMult ℓ s)),
        L.core (Sum.elim pin x ((bowtieRing ℓ).src e))
          (Sum.elim pin x ((bowtieRing ℓ).dst e)) =
      (triangleDataOfLift L hdiag).qTie (x 9) (pin 1) (x 6) (pin 0) (x 7) *
        (triangleDataOfLift L hdiag).qsTie (x 8) (x 6) (x 3) (x 7) (x 4) *
        (triangleDataOfLift L hdiag).qTie (x 5) (x 3) (x 0) (x 4) (x 1) *
        (triangleDataOfLift L hdiag).qsTie (x 2) (x 0) (pin 1) (x 1) (pin 0) := by
  have hp : ∀ i j, L.core i j ^ (ℓ - 1) = star (L.core i j) := fun i j =>
    (star_eq_pow_pred_of_torsion hℓ.pos (hℓ.core_pow i j)).symm
  rw [Fintype.prod_sigma]
  simp only [bowtieRing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Fin.prod_univ_succ, ringSides, ringMult, TriangleData.qTie,
    TriangleData.qsTie, triangleDataOfLift, hp]
  ring

include hℓ in
/-- **The value on twin classes of the ring of four bowties** at the period `ℓ` is
`m⁷ t¹⁰ Y₂(a, a')` at the indices `a'` of `u` and `a` of `u'`. -/
theorem classTwoMark_bowtieRing_at (pin : Fin 2 → Fin L.order) :
    classTwoMark L (bowtieRing ℓ) pin =
      (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * (triangleDataOfLift L hdiag).B2 (pin 1) (pin 0) := by
  have hp : 1 ≤ ℓ := hℓ.pos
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
      (∏ v, liftMoment L (a v) (PlanarHom.MultiGraph.degree (bowtieRing ℓ) (.inr v))) =
        (L.rowSize : ℂ) ^ 10 := by
    intro a
    rw [Finset.prod_congr rfl fun v _ => by rw [bowtieRing_degree_inner hp v, liftMoment_two_period_at L hℓ],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold classTwoMark
  rw [Finset.sum_congr rfl fun a _ => by rw [hmom a, ring_weight_at L hdiag hℓ pin a]]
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

/-- The value of the ring of four bowties at the period `h`, at the colours of its two terminals. -/
def bowtieRingValueAt (h : ℕ) (x : Fin 2 → Fin q) : ℂ :=
  P.field.complexEmbedding
    (boundaryGraphValue (bowtieRing h) (fun _ => Matrix.of P.interaction.table) (fun _ => 1) x)

include hℓ in
theorem phases_pow_period_at (x : Fin 2 → Fin q) :
    (∏ i, L.rowPhase (x i) ^ (bowtieRing ℓ).degree (.inl i)) ^ ℓ = 1 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hℓ.rowPhase_pow, one_pow]

theorem phases_ne_zero_at (x : Fin 2 → Fin q) :
    (∏ i, L.rowPhase (x i) ^ (bowtieRing ℓ).degree (.inl i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (L.rowPhase_ne_zero _)

include hℓ in
/-- **Lemma 16.3**, at the period `ℓ`: if the value of the ring of four bowties is torsion, the slices of the
core commute. -/
theorem slices_commute_of_bowtieRing_torsion_at (htor : HasTorsionRatios (bowtieRingValueAt (P := P) ℓ))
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
  have hval : ∀ x : Fin 2 → Fin q, bowtieRingValueAt (P := P) ℓ x =
      L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult ℓ s)) *
        (∏ i, L.rowPhase (x i) ^ (bowtieRing ℓ).degree (.inl i)) *
        ((L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * D.B2 (L.rowClass (x 1)) (L.rowClass (x 0))) := by
    intro x
    rw [bowtieRingValueAt, ordinary_eq_classTwoMark, classTwoMark_bowtieRing_at L hdiag hℓ]
    rfl
  apply D.commute_of_B2
  intro c d
  obtain ⟨r, hr, hB⟩ := D.B2_pos c d
  obtain ⟨xc, hxc⟩ := hsurj c
  obtain ⟨xd, hxd⟩ := hsurj d
  let x1 : Fin 2 → Fin q := ![xd, xc]
  let x2 : Fin 2 → Fin q := ![xc, xc]
  have hS : L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult ℓ s)) ≠ 0 :=
    pow_ne_zero _ L.scale_ne_zero
  have e1 : bowtieRingValueAt (P := P) ℓ x1 = L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult ℓ s)) *
      (∏ i, L.rowPhase (x1 i) ^ (bowtieRing ℓ).degree (.inl i)) *
      ((L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * r) := by
    rw [hval]
    simp only [x1, Matrix.cons_val_one, Matrix.cons_val_zero, hxc, hxd, hB]
  have e2 : bowtieRingValueAt (P := P) ℓ x2 = L.scale ^ Fintype.card (Σ s : Fin 24, Fin (ringMult ℓ s)) *
      (∏ i, L.rowPhase (x2 i) ^ (bowtieRing ℓ).degree (.inl i)) *
      ((L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10) := by
    rw [hval]
    simp only [x2, Matrix.cons_val_one, Matrix.cons_val_zero, hxc, D.B2_self, mul_one]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hK : (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ ht)
  have h1 : bowtieRingValueAt (P := P) ℓ x1 ≠ 0 := by
    rw [e1]; exact mul_ne_zero (mul_ne_zero hS (phases_ne_zero_at (ℓ := ℓ) L x1)) (mul_ne_zero hK hr0)
  have h2 : bowtieRingValueAt (P := P) ℓ x2 ≠ 0 := by
    rw [e2]; exact mul_ne_zero (mul_ne_zero hS (phases_ne_zero_at (ℓ := ℓ) L x2)) hK
  have hrat := htor x1 x2 h1 h2
  set Φ1 := ∏ i, L.rowPhase (x1 i) ^ (bowtieRing ℓ).degree (.inl i)
  set Φ2 := ∏ i, L.rowPhase (x2 i) ^ (bowtieRing ℓ).degree (.inl i)
  have hΦ1 := phases_ne_zero_at (ℓ := ℓ) L x1
  have hΦ2 := phases_ne_zero_at (ℓ := ℓ) L x2
  have eq : (r : ℂ) = bowtieRingValueAt (P := P) ℓ x1 / bowtieRingValueAt (P := P) ℓ x2 * (Φ2 / Φ1) := by
    rw [e1, e2]
    field_simp
    exact (div_self (mul_ne_zero hΦ1 hΦ2)).symm
  have hph : IsOfFinOrder (Φ2 / Φ1) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨ℓ, hℓ.pos, ?_⟩
    rw [div_pow, phases_pow_period_at L hℓ x2, phases_pow_period_at L hℓ x1, div_one]
  have hfin : IsOfFinOrder (r : ℂ) := by
    rw [eq]; exact hrat.mul hph
  rw [hB, TriangleData.eq_one_of_pos_of_finOrder hr hfin]
  simp

end SymPlGH.Paper.Faces

namespace SymPlGH.Paper.PrintedFirstB2

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Parity.Channel SymPlGH.Paper.Faces SymPlGH.Paper.StarTriangle
open scoped BigOperators Matrix

/-- **Lemma 16.3 (finite type gives a dual)**, in full: as `lemma_16_3_printed`, with (c) and the
first sentence of (d) at every period `ℓ` (an even positive `ℓ` with `θ_x^ℓ = H(a, a')^ℓ = 1`), the
conjugate edges of the ring of four bowties being bundles of `ℓ - 1` parallel edges. -/
theorem lemma_16_3_printed_full :
    -- (a) and (b), for every family of slices
    (∀ {n : ℕ} (D : SliceFamily n),
      ((∀ a b, D.avgMap (SliceFamily.matUnit a b) = (n : ℂ)⁻¹ • (D.U a * (D.U b)ᴴ)) ∧
        (∀ a b, ip (D.avgMap (SliceFamily.matUnit a b)) (D.avgMap (SliceFamily.matUnit a b)) = (n : ℂ)⁻¹) ∧
        (∀ a b, ∃ r : ℝ, 0 < r ∧ D.ytwo a b = r) ∧ (∀ a, D.ytwo a a = 1)) ∧
      (((∀ X, D.avgMap (D.avgMap X) = D.avgMap X) → ∀ a b, Commute (D.U a) (D.U b)) ∧
        ((∀ a b, D.ytwo a b = 1) → ∀ X, D.avgMap (D.avgMap X) = D.avgMap X))) ∧
    -- (c) and (d), for the slices of the factor, at every period
    (∀ {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) (ℓ : ℕ),
      L.toPeriodicLift.IsPeriod ℓ →
      ((∀ pin : Fin 2 → Fin L.order, classTwoMark L (bowtieRing ℓ) pin =
          (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * (factorSlices L hdiag).ytwo (pin 0) (pin 1)) ∧
        (∀ t : Fin 2, ℓ ∣ (bowtieRing ℓ).degree (.inl t))) ∧
      ((HasTorsionRatios (bowtieRingValueAt (P := P) ℓ) →
          ∀ a b, Commute ((factorSlices L hdiag).U a) ((factorSlices L hdiag).U b)) ∧
        (OrdinaryFRT P.interaction.table →
          ∀ a b, Commute ((factorSlices L hdiag).U a) ((factorSlices L hdiag).U b)))) := by
  refine ⟨lemma_16_3_printed_core.1, fun L hdiag ℓ hℓ => ⟨⟨fun pin => ?_,
    fun t => bowtieRing_terminal_neutral hℓ.pos t⟩, fun htor a b => ?_,
    (lemma_16_3_printed_core.2 L hdiag).2.2⟩⟩
  · rw [classTwoMark_bowtieRing_at L hdiag hℓ pin, B2_eq_factorSlices_ytwo]
  · have e : ∀ c, (triangleDataOfLift L hdiag).U c = (StarTriangle.slice L.core c).map star :=
      fun c => StarTriangle.triangleSlice_eq_map_star L.core (triangleDataOfLift L hdiag).symmetric c
    have h := slices_commute_of_bowtieRing_torsion_at L hdiag hℓ htor a b
    rw [e, e] at h
    exact (StarTriangle.commute_map_star_iff _ _).mp h

/-- **Lemma 16.3 (finite type gives a dual).** The printed statement: `lemma_16_3_printed_full`. -/
alias lemma_16_3_printed := lemma_16_3_printed_full

end SymPlGH.Paper.PrintedFirstB2
