module

public import SymPlGH.Hardness.Ordinary.ClassAdjoinableOps
public import SymPlGH.Hardness.Ordinary.ClassNonnegative

/-!
# Real adjoinable class matrices

Theorem 33.4 and Lemmas 31.2 and 31.3, in
the form used by the chart: a real class matrix `M` is **adjoinable**
(`RealAdjoinable`) when a positive real multiple of it is the complex
reading of an adjoinable class matrix over `Qbar`. Positive scaling does not
change the Liu–Meng structure (`NonnegativeClass.pos_smul`), so the planar
nonnegative theorem holds for real adjoinable matrices
(`nonnegativeClass_of_realAdjoinable`), in particular for every real class
matrix proportional to the class matrix of an even actual binary
(`nonnegativeClass_of_classActual`).

The closure rules: actual matrices, real algebraic multiples, parallel and
series composition, the indicator of the entries equal to one of a matrix
with entries in `[0, 1]` (the twin indicator, Lemma 31.2), and the support
indicator of a nonnegative matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom.ProductCompatibility
open scoped Classical

/-- Positive scaling keeps the Liu–Meng structure. -/
theorem NonnegativeClass.pos_smul {C : Type} {X : Matrix C C ℝ}
    (h : PlanarHom.Structures.NonnegativeClass X) {s : ℝ} (hs : 0 < s) :
    PlanarHom.Structures.NonnegativeClass (fun i j => s * X i j) := by
  obtain ⟨t, block, onto, across, blocks⟩ := h
  refine ⟨t, block, onto, fun i j hij => by
    show s * X i j = 0
    rw [across i j hij, mul_zero], fun r => ?_⟩
  rcases blocks r with ⟨e, hM⟩ | ⟨k, d, hk, a, ρ, ha, hρ, e, hM⟩ |
      ⟨k, l, d, hk, hl, a, b, ρ, ha, hb, hρ, e, hM⟩
  · exact .zero e fun i j => by simp only [hM i j, mul_zero]
  · refine .positive k d hk (fun i => Real.sqrt s * a i) ρ
      (fun i => mul_pos (Real.sqrt_pos.mpr hs) (ha i)) hρ e fun i j => ?_
    simp only at hM ⊢
    rw [hM i j]
    have := Real.mul_self_sqrt hs.le
    linear_combination (a (e i).1 * a (e j).1 * PlanarHom.Boolean.tensor ρ (e i).2 (e j).2) * this.symm
  · refine .bipartite k l d hk hl (fun i => s * a i) b ρ (fun i => mul_pos hs (ha i)) hb hρ e
      fun i j => ?_
    simp only at hM ⊢
    rw [hM i j]
    rcases (e i).1 with x | x <;> rcases (e j).1 with y | y <;>
      simp only [PlanarHom.Structures.bipartiteAmplitude, zero_mul, mul_zero] <;> ring

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Real adjoinable class matrices**: a positive multiple is the complex
reading of an adjoinable class matrix. -/
def RealAdjoinable (L : OrdLift P) (M : Matrix (Fin L.order) (Fin L.order) ℝ) : Prop :=
  ∃ (R : Matrix (Fin L.order) (Fin L.order) Qbar) (s : ℝ), 0 < s ∧ ClassAdjoinable L R ∧
    ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = ((s * M a b : ℝ) : ℂ)

/-- **The planar nonnegative theorem for real adjoinable matrices**. -/
theorem nonnegativeClass_of_realAdjoinable (nh : ¬ IsTuringHard P)
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M)
    (hsym : ∀ a b, M a b = M b a) (hnn : ∀ a b, 0 ≤ M a b) :
    PlanarHom.Structures.NonnegativeClass M := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  have h := nonnegativeClass_of_adjoinable nh hR (fun a b => s * M a b) read
    (fun a b => by rw [hsym]) (fun a b => mul_nonneg hs.le (hnn a b))
  have h' := NonnegativeClass.pos_smul h (inv_pos.mpr hs)
  convert h' using 2 with a b
  field_simp

/-- **An actual class matrix is real adjoinable**: a real class matrix
proportional to the class matrix of an even actual binary. -/
theorem realAdjoinable_of_classActual {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • M.map Complex.ofRealHom)
    (hnn : ∀ a b, 0 ≤ M a b) : RealAdjoinable L M := by
  obtain ⟨T, hT, c, hc, read⟩ := hM
  have entry (a b : Fin L.order) :
      P.field.complexEmbedding (res P L T a b) = c * M a b := by
    have := congrArg (fun N : Matrix (Fin L.order) (Fin L.order) ℂ => N a b) read
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      using this
  by_cases zero : ∀ a b, M a b = 0
  · refine ⟨(0 : Qbar) • (res P L T).map P.field.intoQbar, 1, one_pos, .actual hT 0,
      fun a b => ?_⟩
    simp [zero a b]
  · simp only [not_forall] at zero
    obtain ⟨a₀, b₀, h₀⟩ := zero
    have pos₀ : 0 < M a₀ b₀ := (hnn a₀ b₀).lt_of_ne (Ne.symm h₀)
    have k0 : P.field.intoQbar (res P L T a₀ b₀) ≠ 0 := by
      intro h
      have := entry a₀ b₀
      change SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar _) = _ at this
      rw [h, map_zero] at this
      exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr h₀) this.symm
    refine ⟨(P.field.intoQbar (res P L T a₀ b₀))⁻¹ • (res P L T).map P.field.intoQbar,
      (M a₀ b₀)⁻¹, inv_pos.mpr pos₀, .actual hT _, fun a b => ?_⟩
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀]
    have e1 := entry a b
    have e0 := entry a₀ b₀
    change SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar _) = _ at e1 e0
    rw [e1, e0]
    push_cast
    field_simp

/-- **The planar nonnegative theorem on actual binaries**: a nonnegative
real class matrix proportional to the class matrix of an even actual binary
of a nonhard sheet has the Liu–Meng structure. -/
theorem nonnegativeClass_of_classActual (nh : ¬ IsTuringHard P)
    {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • M.map Complex.ofRealHom)
    (hnn : ∀ a b, 0 ≤ M a b) (hsym : ∀ a b, M a b = M b a) :
    PlanarHom.Structures.NonnegativeClass M :=
  nonnegativeClass_of_realAdjoinable nh (realAdjoinable_of_classActual hM hnn) hsym hnn

namespace RealAdjoinable

/-- Real algebraic multiples. -/
theorem smul {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M) (γ : Qbar)
    (c : ℝ) (hγ : SymPlGH.Bridge.qbarComplexEmbedding γ = c) :
    RealAdjoinable L (fun a b => c * M a b) := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  refine ⟨γ • R, s, hs, hR.smul γ, fun a b => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hγ, read]
  push_cast
  ring

/-- Parallel composition. -/
theorem had {M N : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M)
    (hN : RealAdjoinable L N) : RealAdjoinable L (fun a b => M a b * N a b) := by
  obtain ⟨R, s, hs, hR, readR⟩ := hM
  obtain ⟨S, t, ht, hS, readS⟩ := hN
  refine ⟨Matrix.of fun a b => R a b * S a b, s * t, mul_pos hs ht, hR.parallel hS, fun a b => ?_⟩
  simp only [Matrix.of_apply, map_mul, readR, readS]
  push_cast
  ring

/-- Series composition. -/
theorem mul {M N : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M)
    (hN : RealAdjoinable L N) : RealAdjoinable L (M * N) := by
  obtain ⟨R, s, hs, hR, readR⟩ := hM
  obtain ⟨S, t, ht, hS, readS⟩ := hN
  refine ⟨R * S, s * t, mul_pos hs ht, hR.series hS, fun a b => ?_⟩
  simp only [Matrix.mul_apply, map_sum, map_mul, readR, readS]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- A product of reals in `(0, 1]` lies in `(0, 1]`. -/
theorem list_prod_mem_Ioc {l : List ℝ} (h : ∀ x ∈ l, 0 < x ∧ x ≤ 1) :
    0 < l.prod ∧ l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    obtain ⟨p, le⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons]
    exact ⟨mul_pos hx.1 p, by nlinarith [hx.1, hx.2]⟩

/-- A product of reals in `(0, 1]` is one exactly when every factor is. -/
theorem list_prod_eq_one_iff {l : List ℝ} (h : ∀ x ∈ l, 0 < x ∧ x ≤ 1) :
    l.prod = 1 ↔ ∀ x ∈ l, x = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have hl : ∀ y ∈ l, 0 < y ∧ y ≤ 1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨pos, le⟩ := list_prod_mem_Ioc hl
    rw [List.prod_cons, List.forall_mem_cons, ← ih hl]
    constructor
    · intro e
      have h1 : x = 1 := by nlinarith [hx.1, hx.2]
      refine ⟨h1, ?_⟩
      rw [h1, one_mul] at e
      exact e
    · rintro ⟨rfl, e⟩
      rw [e, one_mul]

/-- The `0/1` class matrix of a relation, over `Qbar`. -/
def indicatorQbar (S : Fin L.order → Fin L.order → Prop) : Matrix (Fin L.order) (Fin L.order) Qbar :=
  fun a b => if S a b then 1 else 0

/-- Products of an indicator along a word. -/
theorem prod_indicator (S : Fin L.order → Fin L.order → Prop) (xs : List (Fin L.order × Fin L.order)) :
    (xs.map fun p => indicatorQbar (L := L) S p.1 p.2).prod =
      if ∀ p ∈ xs, S p.1 p.2 then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hp : S p.1 p.2 <;> by_cases hx : ∀ r ∈ xs, S r.1 r.2 <;>
      simp_all [indicatorQbar]

/-- Reading the real scale through a word of a real adjoinable matrix. -/
private theorem word_eq {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} {s : ℝ} (hs : 0 < s)
    (read : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = ((s * M a b : ℝ) : ℂ))
    (xs ys : List (Fin L.order × Fin L.order)) (hlen : xs.length = ys.length)
    (heq : (xs.map fun p => R p.1 p.2).prod = (ys.map fun p => R p.1 p.2).prod) :
    (xs.map fun p => M p.1 p.2).prod = (ys.map fun p => M p.1 p.2).prod := by
  have h := congrArg SymPlGH.Bridge.qbarComplexEmbedding heq
  simp only [map_list_prod, List.map_map, Function.comp_def, read] at h
  have hc : ∀ zs : List (Fin L.order × Fin L.order),
      (zs.map fun p => (((s * M p.1 p.2 : ℝ)) : ℂ)).prod =
        ((s ^ zs.length * (zs.map fun p => M p.1 p.2).prod : ℝ) : ℂ) := by
    intro zs
    induction zs with
    | nil => simp
    | cons p zs ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ]
      push_cast
      ring
  rw [hc, hc, hlen] at h
  have := Complex.ofReal_injective h
  exact mul_left_cancel₀ (pow_ne_zero _ hs.ne') this

/-- **The twin indicator** (Lemma 31.2): for a real adjoinable matrix with
entries in `[0, 1]`, the indicator of its entries equal to one. -/
theorem twin {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M)
    (h0 : ∀ a b, 0 ≤ M a b) (h1 : ∀ a b, M a b ≤ 1) :
    RealAdjoinable L (fun a b => if M a b = 1 then 1 else 0) := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  have zeroR (a b : Fin L.order) : R a b = 0 ↔ M a b = 0 := by
    constructor
    · intro h
      have := read a b
      rw [h, map_zero] at this
      have := Complex.ofReal_injective this.symm
      exact (mul_eq_zero.mp this).resolve_left hs.ne'
    · intro h
      apply SymPlGH.Bridge.qbarComplexEmbedding.injective
      rw [read, h, map_zero]
      simp
  refine ⟨indicatorQbar fun a b => M a b = 1, 1, one_pos, .compatible hR ?_ ?_, fun a b => ?_⟩
  · intro a b h
    simp only [indicatorQbar, (zeroR a b).mp h, zero_ne_one, ite_false]
  · intro xs ys hlen hxs hys heq
    have hM := word_eq hs read xs ys hlen heq
    simp only [prod_indicator]
    have pos (zs : List (Fin L.order × Fin L.order)) (hz : ∀ i ∈ zs, R i.1 i.2 ≠ 0) :
        ∀ x ∈ zs.map (fun p => M p.1 p.2), 0 < x ∧ x ≤ 1 := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨(h0 _ _).lt_of_ne (fun e => hz p hp ((zeroR _ _).mpr e.symm)), h1 _ _⟩
    have ix := list_prod_eq_one_iff (pos xs hxs)
    have iy := list_prod_eq_one_iff (pos ys hys)
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at ix iy
    rw [hM] at ix
    split_ifs with hxx hyy hyy
    · rfl
    · exact absurd (iy.mp (ix.mpr hxx)) hyy
    · exact absurd (ix.mp (iy.mpr hyy)) hxx
    · rfl
  · simp only [indicatorQbar]
    split_ifs <;> simp

/-- **The support indicator** of a nonnegative real adjoinable matrix. -/
theorem supp {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M) :
    RealAdjoinable L (fun a b => if M a b ≠ 0 then 1 else 0) := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  have zeroR (a b : Fin L.order) : R a b = 0 ↔ M a b = 0 := by
    constructor
    · intro h
      have := read a b
      rw [h, map_zero] at this
      have := Complex.ofReal_injective this.symm
      exact (mul_eq_zero.mp this).resolve_left hs.ne'
    · intro h
      apply SymPlGH.Bridge.qbarComplexEmbedding.injective
      rw [read, h, map_zero]
      simp
  refine ⟨indicatorQbar fun a b => M a b ≠ 0, 1, one_pos, .compatible hR ?_ ?_, fun a b => ?_⟩
  · intro a b h
    simp only [indicatorQbar, (zeroR a b).mp h, ne_eq, not_true_eq_false, ite_false]
  · intro xs ys _ hxs hys _
    simp only [prod_indicator]
    have hx : ∀ p ∈ xs, M p.1 p.2 ≠ 0 := fun p hp e => hxs p hp ((zeroR _ _).mpr e)
    have hy : ∀ p ∈ ys, M p.1 p.2 ≠ 0 := fun p hp e => hys p hp ((zeroR _ _).mpr e)
    split_ifs
    rfl
  · simp only [indicatorQbar]
    split_ifs <;> simp

end RealAdjoinable

end SymPlGH.Hardness.Ordinary
