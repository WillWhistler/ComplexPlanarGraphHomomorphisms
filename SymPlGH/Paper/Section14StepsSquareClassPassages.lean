module

public import SymPlGH.Paper.Section14StepsSquareRangeHalf
public import SymPlGH.Paper.Section14StepsSquareClasses
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Paper.Section14StepsFiveWireCrossing

/-!
# The passages `c_u` of the wire of the square classes through the left colour (Lemma 14.25(ii), matrices)

For an exponent `u` prime to the order of the entries, `c_u` is the passage of `C^{∘u}` (`crossing C u`) with its
right colour compressed to the wire `𝔻` of the square classes:
`c_u(e_J ⊗ e_x) = ∑_{z, J'} ⟨e_{J'}, P^{(u)}_{xz} e_J⟩ e_z ⊗ e_{J'}` (`cuMat`, `cuMat_apply`). Its entries form the
four-index array `Lc z x J J' = (e^* P^{(u)}_{xz} e)(J, J')`.

* `cuMat_colourBlocks`: the blocks of `c_u` over the left colours are an array of orthogonal projections with sum
  `1` in every row and column (the compressions of the `P^{(u)}`, which commute with the projection onto `𝔻`).
* `cuMat_unitary`.
* `cuMat_labelBlocks`: the blocks of `c_u` over the square classes are an array of orthogonal projections with sum
  `1` in every row and column: by the chord test every `ρ_{zx}` is constant on the square classes or sums to zero on
  each, and the number of `w` with `ρ_{zw}` constant on the classes is `n / t`.
* `cuMat_unitLabels`, `cuMat_unitColours`: `c_u` carries `∑_J e_J` and `𝟙` across.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.CopyPartition
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ}

theorem PassageArray.swap {X κ : Type} [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] {A : κ → κ → Matrix X X ℂ}
    (hA : PassageArray A) : PassageArray (fun i j => A j i) :=
  ⟨fun i j => hA.herm j i, fun i j j' => hA.col j j' i, fun i i' j => hA.row j i i', fun i => hA.colSum i,
    fun j => hA.rowSum j⟩

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- The entries of `c_u`: `Lc z x = e^* P^{(u)}_{xz} e`. -/
def Lc (u : ℤ) (z x : ι) : Matrix Cl Cl ℂ := Q.eDᴴ * Pab C u u x z * Q.eD

/-- **The passage `c_u`** of the wire of the square classes through the left colour wire: the passage of `C^{∘u}`
with its right colour compressed to `𝔻`. -/
def cuMat (u : ℤ) : Matrix (ι × Cl) (Cl × ι) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ Q.eD)ᴴ * crossing C u * (Q.eD ⊗ₖ (1 : Matrix ι ι ℂ))

theorem crossing_apply_Pab (u : ℤ) (z yh y x : ι) : crossing C u (z, yh) (y, x) = Pab C u u x z yh y := by
  simp only [crossing, coef, Pab, rankOne, rho, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    star_mul', star_star, Complex.star_def, Complex.conj_conj]
  ring

/-- **The entries of `c_u`**: `c_u((z, J), (J', x)) = (e^* P^{(u)}_{xz} e)(J, J')`. -/
theorem kron_left_mul {A : Type} [Fintype A] (M : Matrix (ι × ι) A ℂ) (z : ι) (J : Cl) (p : A) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ Q.eD)ᴴ * M) (z, J) p = ∑ yh, star (Q.eD yh J) * M (z, yh) p := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    star_mul', apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]

theorem mul_kron_right {A : Type} [Fintype A] (N : Matrix A (ι × ι) ℂ) (r : A) (J' : Cl) (x : ι) :
    (N * (Q.eD ⊗ₖ (1 : Matrix ι ι ℂ))) r (J', x) = ∑ y, N r (y, x) * Q.eD y J' := by
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The entries of `c_u`**: `c_u((z, J), (J', x)) = (e^* P^{(u)}_{xz} e)(J, J')`. -/
theorem cuMat_apply (u : ℤ) (z x : ι) (J J' : Cl) : Q.cuMat u (z, J) (J', x) = Q.Lc u z x J J' := by
  rw [cuMat, mul_kron_right]
  simp only [kron_left_mul]
  simp only [crossing_apply_Pab, Lc, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]

end SquareClasses


/-- A four-index array of orthogonal projections gives the blocks of a passage. -/
theorem blocksOfArray {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {f : Matrix (X × A) (A × X) ℂ} {L : A → A → Matrix X X ℂ} (hf : ∀ z x, passageBlock f z x = L z x)
    (hA : PassageArray L) : CheckerboardBlockProjections f :=
  ⟨fun a x => by rw [hf]; exact hA.herm a x, fun a x z => by simp only [hf]; exact hA.row a x z,
    fun x a c => by simp only [hf]; exact hA.col a c x, fun a => by simp_rw [hf]; exact hA.rowSum a,
    fun x => by simp_rw [hf]; exact hA.colSum x⟩

theorem unitary_of_submatrix {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℂ} (e : Y ≃ X) (f : X ≃ Y)
    (h : (M.submatrix e f) * (M.submatrix e f)ᴴ = 1 ∧ (M.submatrix e f)ᴴ * M.submatrix e f = 1) :
    M * Mᴴ = 1 ∧ Mᴴ * M = 1 := by
  obtain ⟨h1, h2⟩ := h
  rw [conjTranspose_submatrix, submatrix_mul_equiv] at h1 h2
  constructor
  · have := congrArg (fun T => T.submatrix e.symm e.symm) h1
    simpa [submatrix_submatrix] using this
  · have := congrArg (fun T => T.submatrix f.symm f.symm) h2
    simpa [submatrix_submatrix] using this

namespace SquareClasses

variable (Q : SquareClasses C Cl) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1) (hC : C.IsHadamard)
  (chord : ChordRows C Q.clR) (u : ℤ) (cop : u.natAbs.Coprime N)

include hN roots hC chord cop in
theorem Lc_passageArray [Nonempty ι] : PassageArray (Q.Lc u) :=
  PassageArray.swap (Q.cu_passageArray hC hN roots chord u cop)

theorem colourBlock (z x : ι) : passageBlock (secondProbeExchange (Q.cuMat u)) z x = Q.Lc u z x := by
  ext J J'
  simp only [passageBlock, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact Q.cuMat_apply u z x J J'

theorem labelBlock (J J' : Cl) : passageBlock (Q.cuMat u) J J' = Matrix.of fun z x => Q.Lc u z x J J' := by
  ext z x
  simp only [passageBlock, Matrix.of_apply]
  exact Q.cuMat_apply u z x J J'

include hN roots hC chord cop in
/-- **`c_u` respects the copying tensor of the left colour**: its blocks over the left colours are an array of
orthogonal projections with sum `1` in every row and column. -/
theorem cuMat_colourBlocks [Nonempty ι] : CheckerboardBlockProjections (secondProbeExchange (Q.cuMat u)) :=
  blocksOfArray (Q.colourBlock u) (Q.Lc_passageArray hN roots hC chord u cop)

include hN roots hC chord cop in
theorem cuMat_unitary [Nonempty ι] : Q.cuMat u * (Q.cuMat u)ᴴ = 1 ∧ (Q.cuMat u)ᴴ * Q.cuMat u = 1 := by
  have h := blocks_unitary (Q.cuMat_colourBlocks hN roots hC chord u cop)
  exact unitary_of_submatrix (M := Q.cuMat u) (Equiv.prodComm Cl ι) (Equiv.prodComm ι Cl) h

/-- The vector `W_{zx} = e^* ρ_{zx}` of a pair of left colours. -/
def Wv (z x : ι) : Cl → ℂ := Q.eDᴴ *ᵥ rho C u u z x

theorem Lc_eq (z x : ι) (J J' : Cl) :
    Q.Lc u z x J J' = (Fintype.card ι : ℂ)⁻¹ * Q.Wv u z x J * star (Q.Wv u z x J') := by
  simp only [Lc, Wv, Pab, rankOne, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `ρ_{zx}` lies in `𝔻`. -/
def RhoInD (z x : ι) : Prop := (Q.eD * Q.eDᴴ) *ᵥ rho C u u z x = rho C u u z x

theorem rho_star_mul (hu : (pw C u).IsHadamard) (z x y : ι) : star (rho C u u z x y) * rho C u u z x y = 1 := by
  have a := Unitary.star_mul_self_of_mem (hu.apply_mem z y)
  have b := Unitary.star_mul_self_of_mem (hu.apply_mem x y)
  simp only [rho, star_mul', star_star]
  linear_combination (star (pw C u x y) * pw C u x y) * a + b

theorem rho_mul_rho (hu : (pw C u).IsHadamard) (z w x y : ι) :
    rho C u u z x y = rho C u u z w y * rho C u u w x y := by
  have a := Unitary.mul_star_self_of_mem (hu.apply_mem w y)
  simp only [rho]
  linear_combination (-(star (pw C u z y) * pw C u x y)) * a

theorem good_value (z x : ι) (h : Q.RhoInD u z x) (y : ι) : Q.Wv u z x (Q.clR y) = Q.st * rho C u u z x y := by
  have e := congrFun h y
  rw [← Matrix.mulVec_mulVec, Q.eD_eq, Q.classMat_mulVec] at e
  rw [← Q.eD_eq] at e
  simp only [Wv]
  rw [← e]
  field_simp [Q.st_ne_zero]

theorem good_const (z x : ι) (h : Q.RhoInD u z x) (y y' : ι) (hy : Q.clR y = Q.clR y') :
    rho C u u z x y = rho C u u z x y' := by
  have a := Q.good_value u z x h y
  have b := Q.good_value u z x h y'
  rw [hy] at a
  have := a.symm.trans b
  exact mul_left_cancel₀ Q.st_ne_zero this

theorem good_of_const (z x : ι) (h : ∀ y y', Q.clR y = Q.clR y' → rho C u u z x y = rho C u u z x y') :
    Q.RhoInD u z x := by
  have m := Q.classMat_mem Q.clR Q.fibR (fun _ => 1) (rho C u u z x) (fun _ => by simp) h
  simp only [one_mul] at m
  rw [← Q.eD_eq] at m
  exact m

theorem good_trans (hu : (pw C u).IsHadamard) {z w x : ι} (h1 : Q.RhoInD u z w) (h2 : Q.RhoInD u w x) :
    Q.RhoInD u z x := by
  refine Q.good_of_const u z x fun y y' hy => ?_
  rw [rho_mul_rho u hu z w x y, rho_mul_rho u hu z w x y', Q.good_const u z w h1 y y' hy, Q.good_const u w x h2 y y' hy]

include hC in
theorem good_right (hu : (pw C u).IsHadamard) {z w x : ι} (h1 : Q.RhoInD u z w) (h2 : Q.RhoInD u z x) :
    Q.RhoInD u w x := by
  refine Q.good_of_const u w x fun y y' hy => ?_
  have e : ∀ y, rho C u u w x y = star (rho C u u z w y) * rho C u u z x y := fun y => by
    rw [rho_mul_rho u hu z w x y, ← mul_assoc, rho_star_mul u hu, one_mul]
  rw [e y, e y', Q.good_const u z w h1 y y' hy, Q.good_const u z x h2 y y' hy]

include hN roots hC chord cop in
theorem not_good (z x : ι) (h : ¬ Q.RhoInD u z x) : Q.Wv u z x = 0 := by
  rcases Q.rhoD_range hC hN roots chord u cop z x with g | g
  · exact absurd g h
  · exact g

theorem st_real' : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]

include hC in
theorem good_Lc (hu : (pw C u).IsHadamard) (z x : ι) (h : Q.RhoInD u z x) (J J' : Cl) :
    Q.Lc u z x J J' = (Fintype.card ι : ℂ)⁻¹ * Q.t * rho C u u z x (Q.repR J) * star (rho C u u z x (Q.repR J')) := by
  rw [Q.Lc_eq, ← Q.repR_spec J, ← Q.repR_spec J', Q.good_value u z x h, Q.good_value u z x h,
    Q.repR_spec J, Q.repR_spec J', star_mul', Q.st_real']
  rw [show (Q.t : ℂ) = Q.st * Q.st by rw [← pow_two, Q.st_sq]]
  ring


theorem eD_real (y : ι) (J : Cl) : star (Q.eD y J) = Q.eD y J := by
  simp only [SquareClasses.eD, Matrix.of_apply]
  split_ifs <;> simp [Q.st_real']

theorem rho_swap_star (z x y : ι) : rho C u u x z y = star (rho C u u z x y) := by
  simp [rho, star_mul', mul_comm]

theorem Wv_swap (z x : ι) (J : Cl) : Q.Wv u x z J = star (Q.Wv u z x J) := by
  simp only [Wv, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', rho_swap_star u z x, star_star, Q.eD_real]

theorem Lc_swap (z x : ι) (J J' : Cl) : star (Q.Lc u x z J J') = Q.Lc u z x J J' := by
  rw [Q.Lc_eq, Q.Lc_eq, Q.Wv_swap u z x, Q.Wv_swap u z x]
  simp only [star_mul', star_star, star_inv₀, star_natCast]

open Classical in
include hN roots hC chord cop in
theorem Lc_diag (hu : (pw C u).IsHadamard) (z x : ι) (J : Cl) :
    Q.Lc u z x J J = if Q.RhoInD u z x then (Fintype.card ι : ℂ)⁻¹ * Q.t else 0 := by
  split_ifs with h
  · rw [Q.good_Lc hC u hu z x h, mul_assoc, mul_comm (rho C u u z x (Q.repR J)), rho_star_mul u hu, mul_one]
  · rw [Q.Lc_eq, Q.not_good hN roots hC chord u cop z x h]
    simp

open Classical in
include hN roots hC chord cop in
/-- **The number of `w` with `ρ_{zw}` in `𝔻` is `n / t`.** -/
theorem card_good [Nonempty ι] (hu : (pw C u).IsHadamard) (z : ι) :
    ((Finset.univ.filter fun w => Q.RhoInD u z w).card : ℂ) * Q.t = Fintype.card ι := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty ι›
  have h := congrFun (congrFun ((Q.Lc_passageArray hN roots hC chord u cop).rowSum z) (Q.clR y0)) (Q.clR y0)
  simp only [Matrix.sum_apply, Matrix.one_apply, if_true] at h
  simp only [Q.Lc_diag hN roots hC chord u cop hu] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp at h
  linear_combination h

open Classical in
include hN roots hC chord cop in
/-- The blocks of `c_u` over the square classes are idempotent. -/
theorem labelBlock_idem [Nonempty ι] (hu : (pw C u).IsHadamard) (J J' : Cl) :
    IsIdempotentElem (passageBlock (Q.cuMat u) J J') := by
  classical
  rw [Q.labelBlock u J J', IsIdempotentElem]
  ext z x
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hzx : Q.RhoInD u z x
  · have term : ∀ w, Q.Lc u z w J J' * Q.Lc u w x J J' = if Q.RhoInD u z w then
        ((Fintype.card ι : ℂ)⁻¹ * Q.t) ^ 2 * rho C u u z x (Q.repR J) * star (rho C u u z x (Q.repR J')) else 0 := by
      intro w
      split_ifs with hzw
      · have hwx := Q.good_right hC u hu hzw hzx
        rw [Q.good_Lc hC u hu z w hzw, Q.good_Lc hC u hu w x hwx, rho_mul_rho u hu z w x (Q.repR J),
          rho_mul_rho u hu z w x (Q.repR J'), star_mul']
        ring
      · rw [Q.Lc_eq u z w, Q.not_good hN roots hC chord u cop z w hzw]
        simp
    simp only [term]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Q.good_Lc hC u hu z x hzx]
    have c := Q.card_good hN roots hC chord u cop hu z
    have tne : (Q.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Q.t_pos.ne'
    have : ((Finset.univ.filter fun w => Q.RhoInD u z w).card : ℂ) = Fintype.card ι / Q.t := by
      field_simp; linear_combination c
    rw [this]
    field_simp
  · have z0 : Q.Lc u z x J J' = 0 := by rw [Q.Lc_eq, Q.not_good hN roots hC chord u cop z x hzx]; simp
    rw [z0]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hzw : Q.RhoInD u z w
    · have hwx : ¬ Q.RhoInD u w x := fun hwx => hzx (Q.good_trans u hu hzw hwx)
      rw [Q.Lc_eq u w x, Q.not_good hN roots hC chord u cop w x hwx]; simp
    · rw [Q.Lc_eq u z w, Q.not_good hN roots hC chord u cop z w hzw]; simp

include hN roots hC chord cop in
/-- **`c_u` respects the copying tensor of the wire of the square classes**: its blocks over the square classes are
an array of orthogonal projections with sum `1` in every row and column. -/
theorem cuMat_labelBlocks [Nonempty ι] : CheckerboardBlockProjections (Q.cuMat u) := by
  have hu := pw_isHadamard hC hN roots u cop
  obtain ⟨co, iso⟩ := Q.cuMat_unitary hN roots hC chord u cop
  refine checkerboardBlockProjections_of_unitary_blocks _ iso co (fun J J' => ?_)
    (fun J J' => Q.labelBlock_idem hN roots hC chord u cop hu J J')
  rw [Q.labelBlock u J J']
  ext z x
  simp only [conjTranspose_apply, Matrix.of_apply]
  exact Q.Lc_swap u z x J J'

include hN roots hC chord cop in
/-- **`c_u` carries `𝟙` across**: `c_u(e_J ⊗ 𝟙) = 𝟙 ⊗ e_J`. -/
theorem cuMat_unitColours [Nonempty ι] (J : Cl) :
    Q.cuMat u *ᵥ (fun p : Cl × ι => if p.1 = J then (1 : ℂ) else 0) = fun p : ι × Cl => if p.2 = J then 1 else 0 := by
  funext ⟨z, J''⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Q.cuMat_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  have h := congrFun (congrFun ((Q.Lc_passageArray hN roots hC chord u cop).rowSum z) J'') J
  simp only [Matrix.sum_apply, Matrix.one_apply] at h
  exact h

theorem card_classes_mul : (Fintype.card ι : ℂ) = Fintype.card Cl * Q.t := by
  classical
  have h : Fintype.card ι = ∑ J : Cl, (Finset.univ.filter fun y => Q.clR y = J).card :=
    (Finset.card_eq_sum_card_fiberwise (fun y _ => Finset.mem_univ (Q.clR y))).trans rfl
  simp only [Q.fibR, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [h]; push_cast; ring

include hC in
/-- **`c_u` carries `∑_J e_J` across**: `c_u(∑_J e_J ⊗ e_x) = e_x ⊗ ∑_J e_J`. -/
theorem cuMat_unitLabels [Nonempty ι] (hu : (pw C u).IsHadamard) (x : ι) :
    Q.cuMat u *ᵥ (fun p : Cl × ι => if p.2 = x then (1 : ℂ) else 0) = fun p : ι × Cl => if p.1 = x then 1 else 0 := by
  funext ⟨z, J''⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Q.cuMat_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Q.Lc_eq, ← Finset.mul_sum]
  have sumW : ∑ J', star (Q.Wv u z x J') = Q.st⁻¹ * star (∑ y, rho C u u z x y) := by
    simp only [Wv, mulVec, dotProduct, conjTranspose_apply, Q.eD_real, ← star_sum]
    rw [Finset.sum_comm, star_sum, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, star_mul']
    congr 1
    simp only [SquareClasses.eD, Matrix.of_apply]
    rw [Finset.sum_ite_eq]
    simp [Q.st_real']
  have rowsum : ∑ y, rho C u u z x y = if z = x then (Fintype.card ι : ℂ) else 0 := by
    have e := congrFun (congrFun hu.mul_conjTranspose x) z
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
    simp only [rho]
    rw [show (∑ y, star (pw C u z y) * pw C u x y) = ∑ y, pw C u x y * star (pw C u z y) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
    by_cases h : z = x
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sumW, rowsum]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h : z = x
  · subst h
    have one : ∀ y, rho C u u z z y = 1 := fun y => by
      rw [rho, mul_comm]; exact Unitary.mul_star_self_of_mem (hu.apply_mem z y) |>.symm ▸ by
        simpa using Unitary.mul_star_self_of_mem (hu.apply_mem z y)
    have g : Q.RhoInD u z z := Q.good_of_const u z z fun y y' _ => by rw [one, one]
    have w := Q.good_value u z z g (Q.repR J'')
    rw [Q.repR_spec, one] at w
    rw [w, if_pos rfl, if_pos rfl, star_natCast]
    field_simp [Q.st_ne_zero]
  · rw [if_neg h, if_neg h]
    simp

end SquareClasses

end SymPlGH.Paper.StepsSquareRange
