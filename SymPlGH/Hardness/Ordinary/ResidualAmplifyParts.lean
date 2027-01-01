module

public import SymPlGH.Hardness.Ordinary.ResidualTwins
public import SymPlGH.Hardness.Ordinary.ResidualCodes

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison binary of the local amplification (Lemma 36.3)

Lemma 36.3, with the band replaced by the
twin indicator of the diamond: for an `F`-label binary `W`, the physical
binary `B = N (W̃ ∘ 1_G) N` (`W̃(u, v) = W(F u, F v)`, `1_G` the indicator of
same outer and active label) is

  `B(u, v) = scale² h² [i_u = i_v] W(F u, F v) T_{i_u}²(x_u, x_v)`

(`bl_apply`), `T_i` the Ising matrix of the selected pump on the cube
(`ising`), which is positive definite (`ising_posDef`, a principal
submatrix of the twin quotient of the endpoint of `N`). Its quadratic form
splits over outer labels into Kronecker forms `W_i ⊗ T_i²` of the hidden
sums (`qform_bl`), which gives domination of `1_T 1_Tᵀ` for
`T = {i} × τ × {x₀} × [h]` from domination of `1_τ 1_τᵀ` by `W_i`
(`bl_dominate`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.NoPump

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The Ising matrix of an outer label: `∏_c (1 if x_c = y_c else ρ_{i,c})`. -/
def ising (C : SeparatedChart P L X) (i : Fin C.h) : Matrix (Cube C.e) (Cube C.e) ℝ :=
  fun x y => ∏ c, if x c = y c then 1 else C.ρ i c

/-- Every entry of the Ising factor of the chart is positive. -/
theorem ising_pos (C : SeparatedChart P L X) (i : Fin C.h) (x y : Cube C.e) : 0 < ising C i x y :=
  Finset.prod_pos fun c _ => by split_ifs <;> [exact one_pos; exact C.ρ_pos i c]

/-- The selected pump is `scale` times the Ising factor on equal `F`-classes and zero otherwise. -/
theorem pump_ising (C : SeparatedChart P L X) (u v : Fin L.order) :
    X u v = if fClass C u = fClass C v then
      C.scale * ising C (C.label u).1 (C.label u).2.2.1 (C.label v).2.2.1 else 0 := by
  rw [C.pump_form u v]
  simp only [fClass, Prod.mk.injEq, ising]
  split_ifs <;> simp

/-- **The Ising matrix is positive definite** (a principal submatrix of the
positive definite twin quotient of the endpoint of the selected pump). -/
theorem ising_posDef (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    (i : Fin C.h) : (ising C i).PosDef := by
  obtain ⟨⟨hpump, hact⟩, hfull, -⟩ := hX
  obtain ⟨E⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hact hpump.1 hpump.2.1 hfull
  obtain ⟨B, _, Q, part, -, hQ, hXQ⟩ := E.quotient
  let p0 : Fin C.s := ⟨0, C.s_pos⟩
  let a0 : Fin C.h := ⟨0, by have := C.two_le_h; omega⟩
  let g : Cube C.e → Fin L.order := fun x => C.label.symm (i, p0, x, a0)
  have hrow : ∀ u v, X u v = Q (part u) (part v) := fun u v => by rw [hXQ]; rfl
  have inj : Function.Injective (part ∘ g) := by
    intro x y hxy
    have hrows : X (g x) = X (g y) := by
      funext w; rw [hrow, hrow]; simp only [Function.comp_apply] at hxy; rw [hxy]
    have := (pump_row_eq_iff C (g x) (g y)).mp hrows
    simpa [g] using this.2.2
  have hsub := hQ.submatrix inj
  have e : Q.submatrix (part ∘ g) (part ∘ g) = C.scale • ising C i := by
    ext x y
    simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hrow, pump_ising C]
    simp [g, fClass]
  rw [e] at hsub
  have := hsub.smul (inv_pos.mpr C.scale_pos)
  rwa [smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul] at this

/-- The Ising factor of the chart is symmetric. -/
theorem ising_symm (C : SeparatedChart P L X) (i : Fin C.h) (x y : Cube C.e) :
    ising C i y x = ising C i x y := by
  simp only [ising, eq_comm]

/-- The square of the Ising matrix is positive definite. -/
theorem ising_sq_posDef (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    (i : Fin C.h) : (ising C i * ising C i).PosDef := by
  have hT := ising_posDef I1 hdiag nh hX C i
  have hinj : Function.Injective (ising C i).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hT.isUnit
  have h := Matrix.PosDef.conjTranspose_mul_self (ising C i) hinj
  have ht : (ising C i)ᴴ = ising C i := by
    ext x y; simp [Matrix.conjTranspose_apply, ising_symm]
  rwa [ht] at h

/-- The `F`-lift of an `F`-label binary. -/
def fLift (C : SeparatedChart P L X) (W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ) :
    Matrix (Fin L.order) (Fin L.order) ℝ :=
  Matrix.of fun w w' => W (fClass C w) (fClass C w')

/-- Summing over colours through the labels. -/
theorem sum_label (C : SeparatedChart P L X) (g : Fin L.order → ℝ) :
    ∑ w, g w = ∑ j : Fin C.h, ∑ p : Fin C.s, ∑ y : Cube C.e, ∑ a : Fin C.h,
      g (C.label.symm (j, p, y, a)) := by
  rw [← C.label.symm.sum_comp]
  simp only [Fintype.sum_prod_type]

/-- The inner sum of the comparison binary is `scale · h` times the Ising factor times the lifted
    `F`-binary on equal outer classes, and zero otherwise. -/
theorem inner_sum (C : SeparatedChart P L X) (W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ)
    (u w' : Fin L.order) :
    ∑ w, X u w * (fLift C W w w' * gInd C w w') =
      C.scale * C.h * (if (C.label u).1 = (C.label w').1 then
        ising C (C.label u).1 (C.label u).2.2.1 (C.label w').2.2.1 * W (fClass C u) (fClass C w')
        else 0) := by
  rw [sum_label C]
  simp only [pump_ising C, fLift, gInd, gKey, Matrix.of_apply, Equiv.apply_symm_apply, fClass,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single (C.label u).1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  rw [Finset.sum_eq_single (C.label u).2.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  by_cases ho : (C.label u).1 = (C.label w').1
  · rw [Finset.sum_eq_single (C.label w').2.2.1 (fun y _ hy => by simp [ho, hy]) (by simp)]
    simp [ho, Finset.sum_const, Finset.card_univ]
    ring
  · simp [ho]

/-- **The comparison binary** `N (W̃ ∘ 1_G) N`. -/
theorem bl_apply (C : SeparatedChart P L X) (W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ)
    (u v : Fin L.order) :
    (X * (fLift C W ⊙ gInd C) * X) u v = C.scale ^ 2 * (C.h : ℝ) ^ 2 *
      (if (C.label u).1 = (C.label v).1 then W (fClass C u) (fClass C v) *
        (ising C (C.label u).1 * ising C (C.label u).1) (C.label u).2.2.1 (C.label v).2.2.1
        else 0) := by
  simp only [Matrix.mul_apply, Matrix.hadamard_apply]
  simp_rw [inner_sum C W u]
  rw [sum_label C]
  simp only [pump_ising C, Equiv.apply_symm_apply, fClass, Prod.mk.injEq]
  rw [Finset.sum_eq_single (C.label v).1 (fun j _ hj => by simp [hj]) (by simp)]
  rw [Finset.sum_eq_single (C.label v).2.1 (fun j _ hj => by simp [hj]) (by simp)]
  by_cases ho : (C.label u).1 = (C.label v).1
  · simp only [ho, ite_true, and_self]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · simp [ho]

/-- The hidden sums of a vector on an outer label. -/
def hidSum (C : SeparatedChart P L X) (w : Fin L.order → ℝ) (i : Fin C.h) :
    Fin C.s × Cube C.e → ℝ :=
  fun px => ∑ a : Fin C.h, w (C.label.symm (i, px.1, px.2, a))

/-- The key of a colour: outer, residual and active label. -/
def eKeyR (C : SeparatedChart P L X) (u : Fin L.order) : Fin C.h × Fin C.s × Cube C.e :=
  ((C.label u).1, (C.label u).2.1, (C.label u).2.2.1)

/-- A sum over an `E`-key fibre is the hidden sum at that key. -/
theorem fiber_eKeyR (C : SeparatedChart P L X) (w : Fin L.order → ℝ) (k : Fin C.h × Fin C.s × Cube C.e) :
    ∑ u ∈ Finset.univ.filter (fun u => eKeyR C u = k), w u = hidSum C w k.1 (k.2.1, k.2.2) := by
  rw [Finset.sum_filter, sum_label C]
  simp only [eKeyR, Equiv.apply_symm_apply, hidSum]
  rw [Finset.sum_eq_single k.1 (fun j _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  rw [Finset.sum_eq_single k.2.1 (fun j _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  rw [Finset.sum_eq_single k.2.2 (fun j _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  simp

/-- **The form of the comparison binary splits** into Kronecker forms of the
hidden sums. -/
theorem qform_bl (C : SeparatedChart P L X) (W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ)
    (w : Fin L.order → ℝ) :
    qform (X * (fLift C W ⊙ gInd C) * X) w = C.scale ^ 2 * (C.h : ℝ) ^ 2 *
      ∑ i, qform ((Matrix.of fun p p' => W (i, p) (i, p')) ⊗ₖ
        (ising C i * ising C i)) (hidSum C w i) := by
  classical
  set Bh : Fin C.h × Fin C.s × Cube C.e → Fin C.h × Fin C.s × Cube C.e → ℝ := fun k k' =>
    C.scale ^ 2 * (C.h : ℝ) ^ 2 * (if k.1 = k'.1 then W (k.1, k.2.1) (k'.1, k'.2.1) *
      (ising C k.1 * ising C k.1) k.2.2 k'.2.2 else 0) with hBh
  have hB : ∀ u v, (X * (fLift C W ⊙ gInd C) * X) u v = Bh (eKeyR C u) (eKeyR C v) := by
    intro u v; rw [bl_apply]; rfl
  set ζ : Fin C.h × Fin C.s × Cube C.e → ℝ := fun k =>
    ∑ u ∈ Finset.univ.filter (fun u => eKeyR C u = k), w u
  have step : qform (X * (fLift C W ⊙ gInd C) * X) w = ∑ k, ∑ k', ζ k * Bh k k' * ζ k' := by
    unfold qform
    have e1 : ∀ u, ∑ v, w u * (X * (fLift C W ⊙ gInd C) * X) u v * w v =
        w u * ∑ k', Bh (eKeyR C u) k' * ζ k' := by
      intro u
      simp_rw [hB, mul_assoc, ← Finset.mul_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      exact sum_fiber_mul (eKeyR C) (Bh (eKeyR C u)) w
    simp_rw [e1]
    have e2 := sum_fiber_mul (eKeyR C) (fun k => ∑ k', Bh k k' * ζ k') w
    simp_rw [mul_comm (w _)] at e2 ⊢
    rw [e2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp only [ζ]
    ring
  rw [step]
  simp only [Fintype.sum_prod_type, hBh]
  first | rw [Finset.mul_sum] | (dsimp only; rw [Finset.mul_sum])
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qform
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true, ζ, fiber_eKeyR]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- Every box indicator is positive semidefinite. -/
theorem boxInd_posSemidef {n : Type} [Fintype n] (S : n → Prop) [DecidablePred S] :
    (boxInd S).PosSemidef :=
  psd_of_qform (fun u v => by simp only [boxInd, Matrix.of_apply, and_comm])
    fun w => by rw [qform_boxInd]; exact sq_nonneg _

/-- The Kronecker product of two box indicators is the box indicator of the product set. -/
theorem boxInd_kronecker {m n : Type} [Fintype m] [Fintype n] (S : m → Prop) [DecidablePred S]
    (T : n → Prop) [DecidablePred T] :
    boxInd S ⊗ₖ boxInd T = boxInd (fun pq : m × n => S pq.1 ∧ T pq.2) := by
  ext ⟨p, x⟩ ⟨p', x'⟩
  simp only [Matrix.kroneckerMap_apply, boxInd, Matrix.of_apply]
  by_cases h1 : S p <;> by_cases h2 : S p' <;> by_cases h3 : T x <;> by_cases h4 : T x' <;>
    simp [h1, h2, h3, h4]

/-- **Kronecker domination.** -/
theorem kron_dominate {m n : Type} [Fintype m] [Fintype n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (S : m → Prop) [DecidablePred S] (T : n → Prop) [DecidablePred T] {ε1 ε2 : ℝ}
    (hε1 : 0 ≤ ε1) (hA : (A - ε1 • boxInd S).PosSemidef) (hB : B.PosSemidef)
    (hBd : (B - ε2 • boxInd T).PosSemidef) :
    (A ⊗ₖ B - (ε1 * ε2) • boxInd (fun pq : m × n => S pq.1 ∧ T pq.2)).PosSemidef := by
  have e : A ⊗ₖ B - (ε1 * ε2) • boxInd (fun pq : m × n => S pq.1 ∧ T pq.2) =
      (A - ε1 • boxInd S) ⊗ₖ B + ε1 • (boxInd S ⊗ₖ (B - ε2 • boxInd T)) := by
    rw [← boxInd_kronecker]
    ext ⟨p, x⟩ ⟨p', x'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply]
    ring
  rw [e]
  exact (hA.kronecker hB).add ((boxInd_posSemidef S).kronecker hBd |>.smul hε1)

/-- The squared Ising factor is symmetric. -/
theorem ising_sq_symm (C : SeparatedChart P L X) (i : Fin C.h) (x y : Cube C.e) :
    (ising C i * ising C i) y x = (ising C i * ising C i) x y := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ising_symm C i y z, ising_symm C i z x, mul_comm]

/-- **Domination by the comparison binary** of `1_T 1_Tᵀ`,
`T = {i₀} × τ × {x₀} × [h]`. -/
theorem bl_dominate (C : SeparatedChart P L X)
    (W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ) (hWsymm : ∀ s t, W t s = W s t)
    (hWpsd : ∀ i, (Matrix.of fun p p' => W (i, p) (i, p')).PosSemidef)
    (hT2 : ∀ i, (ising C i * ising C i).PosSemidef) (i0 : Fin C.h) (τ : Fin C.s → Prop)
    [DecidablePred τ] (x0 : Cube C.e) {ε1 ε2 : ℝ} (hε1 : 0 ≤ ε1)
    (hd1 : ((Matrix.of fun p p' => W (i0, p) (i0, p')) - ε1 • boxInd τ).PosSemidef)
    (hd2 : (ising C i0 * ising C i0 - ε2 • boxInd (fun x => x = x0)).PosSemidef) :
    (X * (fLift C W ⊙ gInd C) * X - (C.scale ^ 2 * (C.h : ℝ) ^ 2 * (ε1 * ε2)) •
      boxInd (fun u => (C.label u).1 = i0 ∧ τ (C.label u).2.1 ∧ (C.label u).2.2.1 = x0)).PosSemidef := by
  classical
  have hBs : ∀ u v, (X * (fLift C W ⊙ gInd C) * X) v u = (X * (fLift C W ⊙ gInd C) * X) u v := by
    intro u v
    rw [bl_apply, bl_apply]
    by_cases ho : (C.label u).1 = (C.label v).1
    · rw [ite_eq_left ho.symm, ite_eq_left ho, hWsymm (fClass C u) (fClass C v),
        show (C.label v).1 = (C.label u).1 from ho.symm, ising_sq_symm]
    · rw [ite_eq_right (Ne.symm ho), ite_eq_right ho]
  have hbox : ∀ (S : Fin L.order → Prop) [DecidablePred S] (u v : Fin L.order),
      boxInd S v u = boxInd S u v := by
    intro S _ u v; simp only [boxInd, Matrix.of_apply, and_comm]
  refine psd_of_qform (fun u v => ?_) fun w => ?_
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hBs u v, hbox]
  rw [qform_sub, qform_smul, qform_bl, qform_boxInd]
  have hK : ∀ i, 0 ≤ qform ((Matrix.of fun p p' => W (i, p) (i, p')) ⊗ₖ
      (ising C i * ising C i)) (hidSum C w i) := fun i =>
    qform_nonneg ((hWpsd i).kronecker (hT2 i)) _
  have hdom := kron_dominate τ (fun x => x = x0) hε1 hd1 (hT2 i0) hd2
  have h0 := qform_nonneg hdom (hidSum C w i0)
  rw [qform_sub, qform_smul, qform_boxInd] at h0
  have hsum : (∑ px ∈ Finset.univ.filter (fun pq : Fin C.s × Cube C.e => τ pq.1 ∧ pq.2 = x0),
      hidSum C w i0 px) = ∑ u ∈ Finset.univ.filter
        (fun u => (C.label u).1 = i0 ∧ τ (C.label u).2.1 ∧ (C.label u).2.2.1 = x0), w u := by
    rw [Finset.sum_filter, Finset.sum_filter, sum_label C, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, hidSum]
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj]) (by simp)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : τ p ∧ x = x0
    · simp [h]
    · simp [h]
  rw [hsum] at h0
  have hκ : 0 ≤ C.scale ^ 2 * (C.h : ℝ) ^ 2 := by positivity
  have hle : qform ((Matrix.of fun p p' => W (i0, p) (i0, p')) ⊗ₖ (ising C i0 * ising C i0))
      (hidSum C w i0) ≤ ∑ i, qform ((Matrix.of fun p p' => W (i, p) (i, p')) ⊗ₖ
        (ising C i * ising C i)) (hidSum C w i) :=
    Finset.single_le_sum (f := fun i => qform ((Matrix.of fun p p' => W (i, p) (i, p')) ⊗ₖ
        (ising C i * ising C i)) (hidSum C w i)) (fun i _ => hK i) (Finset.mem_univ i0)
  nlinarith [mul_le_mul_of_nonneg_left hle hκ]

end SymPlGH.Hardness.Ordinary.NoPump
