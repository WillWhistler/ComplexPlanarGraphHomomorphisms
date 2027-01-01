module

public import SymPlGH.Structure.Primary.FieldGadgetValue
public import SymPlGH.Structure.Primary.FieldsTwoPart

/-!
# Finite rays of the four-cycle chains

See Section 10. Reading the first port of the palette network of a chain against
the conjugate of a row of `C` at the two-power label `t` (`chainReadout`) pins the common
two-power label of all midpoints to `t` (`chainPalette_readout`). In `ℂ` the operator
`X_t` is the weighted Hadamard kernel of the moment's `o`-th power on the character chart,
`Y_t` its conjugate, and the readout is a nonzero multiple of the `(k+1)`-st power of the
four-cycle (`chainReadout_eq`). Finitely many rays of the palette at the binary column word
give finitely many rays of these powers (`fourCycleRays_of_palette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom
open scoped Classical BigOperators Matrix ComplexConjugate

/-- An `n`-th root of unity to the `n - 1` is its conjugate. -/
theorem root_pow_pred_eq_star {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : z ^ (n - 1) = star z := by
  have unit : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
  have inv : z ^ (n - 1) = z⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hn, hz])
  rw [inv, Complex.inv_eq_conj unit]
  rfl

/-- The `(2T-1)`-st power of a `T`-th root of unity or zero is its conjugate. -/
theorem pow_two_mul_pred_eq_star {w : ℂ} {T : ℕ} (hT : 0 < T) (hw : w = 0 ∨ w ^ T = 1) :
    w ^ (2 * T - 1) = star w := by
  rcases hw with rfl | hw
  · rw [zero_pow (by omega), star_zero]
  · have split : 2 * T - 1 = T + (T - 1) := by omega
    rw [split, pow_add, hw, one_mul, root_pow_pred_eq_star hT hw]

section Orthogonality

variable {K : Type} [Field K] (ι : K →+* ℂ) {n' T : ℕ} [NeZero T] (C : Fin n' → Fin n' → K)
  (Croot : ∀ x y, C x y ^ T = 1) (hadamard : (Matrix.of fun x y => ι (C x y)).IsHadamard)

include Croot hadamard in
/-- The rows of the Hadamard matrix are orthogonal against the `(T - 1)`-th powers. -/
theorem orth_of_hadamard (x x' : Fin n') :
    ∑ y, C x y * C x' y ^ (T - 1) = if x = x' then (n' : K) else 0 := by
  apply ι.injective
  have rows := congrFun (congrFun hadamard.mul_conjTranspose x) x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, Fintype.card_fin] at rows
  rw [map_sum]
  simp only [map_mul, map_pow]
  rw [Finset.sum_congr rfl fun y _ => by
    rw [root_pow_pred_eq_star (NeZero.pos T) (by rw [← map_pow, Croot, map_one])], rows]
  split_ifs <;> simp

include Croot hadamard in
/-- The `(T - 1)`-th powers of the rows of the Hadamard matrix are orthogonal against the rows. -/
theorem orth_of_hadamard' (x x' : Fin n') :
    ∑ y, C x y ^ (T - 1) * C x' y = if x = x' then (n' : K) else 0 := by
  rw [Finset.sum_congr rfl fun y _ => mul_comm _ _, orth_of_hadamard ι C Croot hadamard x' x]
  simp only [eq_comm]

end Orthogonality

section Readout

variable {q m n' : ℕ} (P : Presentation q q) (R : ResiduePalette P) {o T : ℕ} [NeZero o] [NeZero T]
  (hco : Nat.Coprime o T) (hleft : R.leftOrder ∣ o * T) (hright : R.rightOrder ∣ o * T)
  (md : Fin P.leftFields.length) (k : ℕ)
  (A : Fin m → Fin m → P.field.K) (C : Fin n' → Fin n' → P.field.K) (row col : Fin q ≃ Fin m × Fin n')

/-- The port colours with first labels `b₀, b₁` and second labels `y₀, y₁`. -/
def chainPorts (b0 b1 : Fin m) (y0 y1 : Fin n') (i : Fin 2) : Fin q ⊕ Fin q :=
  .inr (col.symm (if i = 0 then (b0, y0) else (b1, y1)))

/-- **The readout at the two-power label `t`**: the first port summed against the
conjugate of the row `t` of `C`, the last port at the second label `ys`. -/
def chainReadout (t ys : Fin n') (g : (Fin 2 → Fin q ⊕ Fin q) → P.field.K) (b0 b1 : Fin m) : P.field.K :=
  ∑ y0, C t y0 ^ (T - 1) * g (chainPorts col b0 b1 y0 ys)

omit [NeZero T] in
/-- The chain readout is linear in the function. -/
theorem chainReadout_smul (t ys : Fin n') (c : P.field.K) (g : (Fin 2 → Fin q ⊕ Fin q) → P.field.K)
    (b0 b1 : Fin m) :
    chainReadout P (T := T) C col t ys (c • g) b0 b1 = c * chainReadout P (T := T) C col t ys g b0 b1 := by
  unfold chainReadout
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- If the `(T - 1)`-th powers of the rows of `C` are orthogonal to the rows with norm `n'`, then
    `∑ y0, C t y0 ^ (T - 1) * (c * ∑ x0, C x0 y0 * D x0 * F x0) = c * n' * D t * F t`. -/
theorem readout_sum {K : Type} [Field K] {n' T : ℕ} (C : Fin n' → Fin n' → K)
    (orth' : ∀ x x', ∑ y, C x y ^ (T - 1) * C x' y = if x = x' then (n' : K) else 0)
    (c : K) (D F : Fin n' → K) (t : Fin n') :
    ∑ y0, C t y0 ^ (T - 1) * (c * ∑ x0, C x0 y0 * D x0 * F x0) = c * n' * D t * F t := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have each (x0 : Fin n') : ∑ y0, C t y0 ^ (T - 1) * (c * (C x0 y0 * D x0 * F x0)) =
      (∑ y0, C t y0 ^ (T - 1) * C x0 y0) * (c * D x0 * F x0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y0 _ => by ring
  simp only [each, orth', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The readout pins the two-power label.** -/
theorem gadgetPalette_readout (G : FieldGadget) (signed : G.Signed o)
    (split : ∀ i j, P.block i j = A (row i).1 (col j).1 * C (row i).2 (col j).2)
    (Aroot : ∀ a b, A a b ^ o = 1) (Croot : ∀ x y, C x y ^ T = 1)
    (orth : ∀ x x', ∑ y, C x y * C x' y ^ (T - 1) = if x = x' then (n' : P.field.K) else 0)
    (orth' : ∀ x x', ∑ y, C x y ^ (T - 1) * C x' y = if x = x' then (n' : P.field.K) else 0)
    (t ys : Fin n') (b0 b1 : Fin m) :
    chainReadout P (T := T) C col t ys (gadgetPalette P R hco hleft hright md G signed).tensor b0 b1 =
      ((m : P.field.K) * n') ^ Fintype.card G.network.InnerLink *
        (n' : P.field.K) ^ Fintype.card G.C.I * (n' : P.field.K) *
        C t ys ^ gadgetLastResidue P R hco hleft hright md G signed *
        TwoTerminal.coloredSignature G.C.H
          (edgeOperators G.C (fieldOperator P md (o := o) A row t) (conjOperator P md (o := o) (T := T) A row t))
          (fun _ => 1) b0 b1 := by
  unfold chainReadout
  have ports (y0 : Fin n') : chainPorts col b0 b1 y0 ys =
      fun i => .inr ((fun i : Fin 2 => col.symm (if i = 0 then (b0, y0) else (b1, ys))) i) := rfl
  simp only [ports, gadgetPalette_tensor P R hco hleft hright md G signed A C row col split Aroot Croot orth,
    Equiv.apply_symm_apply, ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
  exact readout_sum C orth' _ _ _ t

end Readout

/-- Reindexing commutes with matrix powers. -/
theorem submatrix_pow_equiv {α J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (M : Matrix J J α)
    [CommSemiring α] (e : Fin m ≃ J) (k : ℕ) :
    (M ^ k).submatrix e e = (M.submatrix e e) ^ k := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ← ih, Matrix.submatrix_mul_equiv]

section Complex

variable {K : Type} [Field K] (ι : K →+* ℂ) {q m n' : ℕ} {J : Type} [CommGroup J] [Fintype J]
  (χ : J → J →* ℂˣ) (e : Fin m ≃ J) (A : Fin m → Fin m → K) (row : Fin q ≃ Fin m × Fin n')
  {o T : ℕ} (h : Fin q → K) (t : Fin n')

/-- The weight of the four-cycle at the two-power label `t`. -/
def chainWeight (z : J) : ℂ := ι (h (row.symm (e.symm z, t))) ^ o

/-- The left middle operator maps to the weighted Hadamard kernel. -/
theorem midOperator_map_left (oPos : 0 < o) (Aroot : ∀ a b, A a b ^ o = 1)
    (read : ∀ a b, ι (A a b) = (χ (e b) (e a) : ℂ)) (b b' : Fin m) :
    ι (midOperator A row (fun i => h i ^ o) t 1 (o - 1) b b') =
      weightedHadamardKernel (characterColumns χ) (chainWeight ι e row (o := o) h t) (e b) (e b') := by
  unfold midOperator
  rw [map_sum, weightedHadamardKernel_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have root : (χ (e b') (e a) : ℂ) ^ o = 1 := by rw [← read, ← map_pow, Aroot, map_one]
  simp only [map_mul, map_pow, pow_one, read, chainWeight, Equiv.symm_apply_apply, characterColumns,
    root_pow_pred_eq_star oPos root]

/-- The right middle operator maps to the conjugate weighted Hadamard kernel. -/
theorem midOperator_map_right (oPos : 0 < o) (TPos : 0 < T) (Aroot : ∀ a b, A a b ^ o = 1)
    (read : ∀ a b, ι (A a b) = (χ (e b) (e a) : ℂ)) (hroots : ∀ i, h i = 0 ∨ h i ^ (o * T) = 1)
    (b b' : Fin m) :
    ι (midOperator A row (fun i => h i ^ (o * (2 * T - 1))) t (o - 1) 1 b b') =
      star (weightedHadamardKernel (characterColumns χ) (chainWeight ι e row (o := o) h t) (e b) (e b')) := by
  unfold midOperator
  rw [map_sum, weightedHadamardKernel_apply, star_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have root : (χ (e b) (e a) : ℂ) ^ o = 1 := by rw [← read, ← map_pow, Aroot, map_one]
  have weight : ι (h (row.symm (a, t))) ^ (o * (2 * T - 1)) = star (ι (h (row.symm (a, t))) ^ o) := by
    rw [pow_mul]
    refine pow_two_mul_pred_eq_star TPos ?_
    rcases hroots (row.symm (a, t)) with zero | one
    · left
      rw [zero, map_zero, zero_pow oPos.ne']
    · right
      rw [← pow_mul, ← map_pow, one, map_one]
  simp only [map_mul, map_pow, pow_one, read, chainWeight, Equiv.symm_apply_apply, characterColumns,
    root_pow_pred_eq_star oPos root, weight, star_mul, star_star]
  ring

/-- The chain operator maps to the power of the kernel product. -/
theorem chainOperator_map (oPos : 0 < o) (TPos : 0 < T) (Aroot : ∀ a b, A a b ^ o = 1)
    (read : ∀ a b, ι (A a b) = (χ (e b) (e a) : ℂ)) (hroots : ∀ i, h i = 0 ∨ h i ^ (o * T) = 1)
    (k : ℕ) (b0 b1 : Fin m) :
    ι (((Matrix.of fun b b' =>
        midOperator A row (fun i => h i ^ o) t 1 (o - 1) b b' *
        midOperator A row (fun i => h i ^ (o * (2 * T - 1))) t (o - 1) 1 b b') ^ (k + 1)) b0 b1) =
      (characterFourCycle χ (chainWeight ι e row (o := o) h t) ^ (k + 1)) (e b0) (e b1) := by
  have entry : (Matrix.of fun b b' =>
        midOperator A row (fun i => h i ^ o) t 1 (o - 1) b b' *
        midOperator A row (fun i => h i ^ (o * (2 * T - 1))) t (o - 1) 1 b b').map ι =
      (characterFourCycle χ (chainWeight ι e row (o := o) h t)).submatrix e e := by
    ext b b'
    simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.submatrix_apply, characterFourCycle,
      midOperator_map_left ι χ e A row h t oPos Aroot read,
      midOperator_map_right ι χ e A row h t oPos TPos Aroot read hroots]
  have power := congrArg (fun M => M b0 b1) (Matrix.map_pow (f := ι) (Matrix.of fun b b' =>
        midOperator A row (fun i => h i ^ o) t 1 (o - 1) b b' *
        midOperator A row (fun i => h i ^ (o * (2 * T - 1))) t (o - 1) 1 b b') (k + 1))
  simp only [Matrix.map_apply] at power
  rw [power, entry, ← submatrix_pow_equiv]
  rfl

end Complex

section Rays

variable {q m n' : ℕ} (P : Presentation q q) (R : ResiduePalette P) {o T : ℕ} [NeZero o] [NeZero T]
  (hco : Nat.Coprime o T) (hleft : R.leftOrder ∣ o * T) (hright : R.rightOrder ∣ o * T)
  (md : Fin P.leftFields.length)
  (A : Fin m → Fin m → P.field.K) (C : Fin n' → Fin n' → P.field.K) (row col : Fin q ≃ Fin m × Fin n')
  (ι : P.field.K →+* ℂ) {J : Type} [CommGroup J] [Fintype J] (χ : J → J →* ℂˣ) (e : Fin m ≃ J)

/-- The readout in `ℂ` on the character chart. -/
def chainChart (t ys : Fin n') (g : (Fin 2 → Fin q ⊕ Fin q) → P.field.K) : Matrix J J ℂ :=
  fun z z' => ι (chainReadout P (T := T) C col t ys g (e.symm z) (e.symm z'))

omit [NeZero o] [NeZero T] [CommGroup J] [Fintype J] in
/-- The chain chart is linear in the function. -/
theorem chainChart_smul (t ys : Fin n') (c : P.field.K) (g : (Fin 2 → Fin q ⊕ Fin q) → P.field.K) :
    chainChart P (T := T) C col ι e t ys (c • g) = ι c • chainChart P (T := T) C col ι e t ys g := by
  ext z z'
  simp only [chainChart, chainReadout_smul, map_mul, Matrix.smul_apply, smul_eq_mul]

omit [NeZero o] [NeZero T] [CommGroup J] [Fintype J] in
/-- Chain charts of two functions have the same projective ray. -/
theorem chainChart_ray_eq (t ys : Fin n') {g g' : (Fin 2 → Fin q ⊕ Fin q) → P.field.K}
    (same : projectiveRay P.field.K g = projectiveRay P.field.K g') :
    projectiveRay ℂ (chainChart P (T := T) C col ι e t ys g) =
      projectiveRay ℂ (chainChart P (T := T) C col ι e t ys g') := by
  obtain ⟨u, hu⟩ := (projectiveRay_eq_iff _ g g').mp same
  rw [← hu, Units.smul_def, chainChart_smul, projectiveRay_smul_nonzero]
  exact (map_ne_zero ι).mpr u.ne_zero

include hco hleft hright in
/-- **Finite rays of the four-cycle chains** (for Lemma 10.5): over a split block
with a Hadamard factor `C` of `T`-th roots of unity and an odd factor `A` read by a
character chart, finitely many rays of the palette at the binary column word give finitely
many rays of the series powers of the four-cycle of the `o`-th power of every moment at every
two-power label. -/
theorem fourCycleRays_of_palette
    (split : ∀ i j, P.block i j = A (row i).1 (col j).1 * C (row i).2 (col j).2)
    (Aroot : ∀ a b, A a b ^ o = 1) (Croot : ∀ x y, C x y ^ T = 1)
    (hadamard : (Matrix.of fun x y => ι (C x y)).IsHadamard)
    (read : ∀ a b, ι (A a b) = (χ (e b) (e a) : ℂ))
    (hroots : ∀ i, P.leftFields.get md i = 0 ∨ P.leftFields.get md i ^ (o * T) = 1)
    (finite : (ResidueBoundaryGadget.unmarkedRays R (fun _ : Fin 2 => true)).Finite) (t : Fin n') :
    FourCycleRays χ (chainWeight ι e row (o := o) (P.leftFields.get md) t) := by
  have orth := orth_of_hadamard ι C Croot hadamard
  have orth' := orth_of_hadamard' ι C Croot hadamard
  let Ψ := chainChart P (T := T) C col ι e t t
  let S := ResidueBoundaryGadget.unmarkedRays R (fun _ : Fin 2 => true)
  let rep (r : Submodule P.field.K ((Fin 2 → Fin q ⊕ Fin q) → P.field.K)) :
      (Fin 2 → Fin q ⊕ Fin q) → P.field.K :=
    if h : ∃ g, projectiveRay P.field.K g = r then h.choose else 0
  let gmap (r : Submodule P.field.K ((Fin 2 → Fin q ⊕ Fin q) → P.field.K)) := projectiveRay ℂ (Ψ (rep r))
  refine ((finite.image gmap).insert ⊥).subset ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  beta_reduce
  -- the readout of the palette network is a nonzero multiple of the power
  have mPos : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (e.symm 1)).ne'
  have nPos : (n' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos t).ne'
  have Cne : ι (C t t) ≠ 0 := by
    intro zero
    have := congrArg ι (Croot t t)
    rw [map_pow, zero, zero_pow (NeZero.ne T), map_one] at this
    exact zero_ne_one this
  let G := chainGadget k
  have signed : G.Signed o := chainGadget_signed o k
  let N := gadgetPalette P R hco hleft hright md G signed
  let scalar : ℂ := ι (((m : P.field.K) * n') ^ Fintype.card G.network.InnerLink *
    (n' : P.field.K) ^ Fintype.card G.C.I * (n' : P.field.K) *
    C t t ^ gadgetLastResidue P R hco hleft hright md G signed)
  have scalarNe : scalar ≠ 0 := by
    simp only [scalar, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero mPos nPos)) (pow_ne_zero _ nPos))
      nPos) (pow_ne_zero _ Cne)
  have readout : Ψ N.tensor = scalar • characterFourCycle χ (chainWeight ι e row (o := o) (P.leftFields.get md) t) ^ (k + 1) := by
    ext z z'
    simp only [Ψ, chainChart, Matrix.smul_apply, smul_eq_mul, scalar]
    rw [gadgetPalette_readout P R hco hleft hright md A C row col G signed split Aroot Croot orth orth', map_mul]
    have sig := congrArg (fun M => M (e.symm z) (e.symm z')) (chain_signature
      (fieldOperator P md (o := o) A row t) (conjOperator P md (o := o) (T := T) A row t) k)
    beta_reduce at sig
    rw [show edgeOperators G.C (fieldOperator P md (o := o) A row t) (conjOperator P md (o := o) (T := T) A row t) =
      fun e => if (chain k).conj e then conjOperator P md (o := o) (T := T) A row t
        else fieldOperator P md (o := o) A row t from rfl]
    erw [sig]
    rw [chainOperator_map ι χ e A row (P.leftFields.get md) t (NeZero.pos o) (NeZero.pos T) Aroot read hroots,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have rayEq : projectiveRay ℂ (characterFourCycle χ (chainWeight ι e row (o := o) (P.leftFields.get md) t) ^ (k + 1)) =
      projectiveRay ℂ (Ψ N.tensor) := by
    rw [readout, projectiveRay_smul_nonzero _ _ scalarNe]
  rw [rayEq]
  -- the palette network is a gadget up to a nonzero scalar
  obtain ⟨G, c, hc, unmarked, hG⟩ := sublistNetworkGadgets R N
    ⟨G.network.linkSublistRows P (by norm_num)
      (gadgetNetwork_degree _ _ G.incident) (gadgetNetwork_midDegree _ _) _ _ _⟩
    (gadgetPalette_legal P R hco hleft hright md G signed)
  by_cases zero : N.tensor = 0
  · left
    rw [zero]
    have : Ψ 0 = 0 := by
      have := chainChart_smul P (T := T) C col ι e t t 0 0
      simpa using this
    rw [this, projectiveRay_zero]
  · right
    have live : G.tensor ≠ 0 := by
      rw [hG]
      exact smul_ne_zero hc zero
    have mem : projectiveRay P.field.K G.tensor ∈ S := ⟨G.tensor, ⟨G, unmarked, live, rfl⟩, rfl⟩
    refine ⟨_, mem, ?_⟩
    have exists_rep : ∃ g, projectiveRay P.field.K g = projectiveRay P.field.K G.tensor := ⟨_, rfl⟩
    simp only [gmap, rep, dite_eq_left exists_rep]
    rw [chainChart_ray_eq P C col ι e t t exists_rep.choose_spec, hG, chainChart_smul,
      projectiveRay_smul_nonzero _ _ ((map_ne_zero ι).mpr hc)]

end Rays

end SymPlGH.Structure.Primary
