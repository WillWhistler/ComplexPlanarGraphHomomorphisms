module

public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.Network

/-!
# The host passage of an old word

Lemma 14.7. The
source host `C` is the matrix algebra on the colours of `A_L`, with the chart
`T(e_x ⊗ e_y) = q^{1/2} P_x Q_y`. The products `P_x Q_y` are a basis of the host (`hostBasis`), with
coordinates `hostCoord` and the product `(P_x Q_y)(P_{x'} Q_{y'}) = s_1(x, y'; y, x') P_x Q_{y'}`, the
crossing of the two shores (`hostBasis_mul`, Lemma 14.4). The host passage of a word `W` with the
passages `p_L` (blocks `h`) and `p_R` (blocks `j`) is `(I ⊗ T)(p_L ⊗ I)(I ⊗ p_R)(T^* ⊗ I)`; its block
at the assignments `t` (output) and `s` (input) of `W` is

  `Γ^W_{t s}(P_x Q_y) = Σ_{z,w} (h^W_{z x} j^W_{w y})_{t s} P_z Q_w`  (`hostPassage`).

* `hostPassage_one`, `hostPassage_rowProjection`, `hostPassage_columnProjection`: the unit and the
  regular corners of both shores pass by the magic laws of the passages of the word alone
  (Lemma 14.7).
* `WordCube`: the source cube `(Q) s_a → s_b` of a word (Theorem 14.1) in blocks:
  `Σ_{f,c} s_a(f,c; y,x) h_{z f} j_{w c} = Σ_{v,k} s_b(z,w; v,k) j_{v y} h_{k x}`.
* `hostPassage_mul`: at a word with the cube `s_1 → s_1` the host passage is natural for the
  host product (Lemma 14.7).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators Matrix

section SumOver

variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (dim : ℕ → ℕ)

/-- A sum over the assignments of a word commutes with an additive map. -/
theorem sumOver_map_hom (g : M →+ N) (w : Word) (f : List ℕ → M) :
    sumOver dim w (fun l => g (f l)) = g (sumOver dim w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver, map_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- A sum over the assignments of a word commutes with a finite sum. -/
theorem sumOver_finsetSum {ι : Type*} (s : Finset ι) (w : Word) (F : ι → List ℕ → M) :
    sumOver dim w (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, sumOver dim w (F i) := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => ih _

end SumOver

section WordProduct

variable {K : Type} [CommRing K] (dim : ℕ → ℕ) (W : Word)

/-- The product of two operators on the assignments of a word: `(A B)_{t s} = Σ_m A_{t m} B_{m s}`. -/
def wmul (A B : List ℕ → List ℕ → K) : List ℕ → List ℕ → K :=
  fun t s => sumOver dim W (fun m => A t m * B m s)

variable {dim W}

/-- Word multiplication is associative. -/
theorem wmul_assoc (A B C : List ℕ → List ℕ → K) :
    wmul dim W (wmul dim W A B) C = wmul dim W A (wmul dim W B C) := by
  funext t s
  unfold wmul
  have left : ∀ m, sumOver dim W (fun n => A t n * B n m) * C m s = sumOver dim W (fun n => A t n * B n m * C m s) :=
    fun m => (sumOver_map_hom dim (AddMonoidHom.mulRight (C m s)) W (fun n => A t n * B n m)).symm
  have right : ∀ n, A t n * sumOver dim W (fun m => B n m * C m s) = sumOver dim W (fun m => A t n * (B n m * C m s)) :=
    fun n => (sumOver_map_hom dim (AddMonoidHom.mulLeft (A t n)) W (fun m => B n m * C m s)).symm
  simp only [left, right]
  rw [sumOver_comm]
  simp only [mul_assoc]

/-- Word multiplication distributes over a finite sum in the middle factor. -/
theorem wmul_sum_mid {ι : Type*} (s : Finset ι) (A D : List ℕ → List ℕ → K) (F : ι → List ℕ → List ℕ → K)
    (t u : List ℕ) :
    wmul dim W A (wmul dim W (fun a b => ∑ i ∈ s, F i a b) D) t u =
      ∑ i ∈ s, wmul dim W A (wmul dim W (F i) D) t u := by
  unfold wmul
  have inner : ∀ m, sumOver dim W (fun n => (∑ i ∈ s, F i m n) * D n u) =
      ∑ i ∈ s, sumOver dim W (fun n => F i m n * D n u) := by
    intro m
    simp only [Finset.sum_mul]
    exact sumOver_finsetSum dim s W _
  simp only [inner, Finset.mul_sum]
  exact sumOver_finsetSum dim s W _

/-- Word multiplication commutes with a scalar in the middle factor. -/
theorem wmul_smul_mid (c : K) (A D F : List ℕ → List ℕ → K) (t u : List ℕ) :
    wmul dim W A (wmul dim W (fun a b => c * F a b) D) t u = c * wmul dim W A (wmul dim W F D) t u := by
  unfold wmul
  rw [← sumOver_mul_left]
  refine sumOver_congr dim W fun m _ => ?_
  rw [show (fun n => c * F m n * D n u) = fun n => c * (F m n * D n u) from funext fun n => mul_assoc _ _ _,
    sumOver_mul_left]
  ring

/-- The product only reads its factors at valid inner assignments. -/
theorem wmul_congr {A A' B B' : List ℕ → List ℕ → K} {t u : List ℕ}
    (hA : ∀ m, Valid dim W m → A t m = A' t m) (hB : ∀ m, Valid dim W m → B m u = B' m u) :
    wmul dim W A B t u = wmul dim W A' B' t u :=
  sumOver_congr dim W fun m hm => by rw [hA m hm, hB m hm]

end WordProduct

section Basis

variable {K : Type} [Field K] [StarRing K] {q : ℕ} (H : Matrix (Fin q) (Fin q) K)

/-- The basis `P_x Q_y` of the source host (Theorem 14.1). -/
def hostBasis (x y : Fin q) : Matrix (Fin q) (Fin q) K :=
  checkerboardRowProjection x * checkerboardColumnProjection H y

/-- The coordinate of a host matrix on the basis vector `P_x Q_y`. -/
def hostCoord (M : Matrix (Fin q) (Fin q) K) (x y : Fin q) : K :=
  (∑ b, M x b * H b y) * star (H x y)

/-- The coordinate as a linear form. -/
def hostCoordLin (x y : Fin q) : Matrix (Fin q) (Fin q) K →ₗ[K] K where
  toFun M := hostCoord H M x y
  map_add' M N := by
    simp only [hostCoord, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [hostCoord, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [← Finset.mul_sum, mul_assoc]

/-- The entries of the host basis matrix at `x` and `y` vanish outside the row `x`, and on it the
    entry at `b` is `q⁻¹ * (H x y * star (H b y))`. -/
theorem hostBasis_apply (x y a b : Fin q) :
    hostBasis H x y a b = if a = x then (q : K)⁻¹ * (H x y * star (H b y)) else 0 := by
  unfold hostBasis
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [checkerboardRowProjection_apply, checkerboardColumnProjection_apply, Fintype.card_fin]
    by_cases h : a = x <;> simp [h]
  · intro c _ hc
    rw [checkerboardRowProjection_apply]
    simp [hc]
  · simp

variable {H}

/-- The host coordinates of a host basis matrix are the indicator of its index. -/
theorem hostCoord_basis (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (x' y' x y : Fin q) :
    hostCoord H (hostBasis H x' y') x y = if x = x' ∧ y = y' then 1 else 0 := by
  unfold hostCoord
  simp only [hostBasis_apply]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true, true_and]
    have gram : ∑ b, star (H b y') * H b y = if y' = y then (q : K) else 0 := by
      have e := congrFun (congrFun hH.conjTranspose_mul y') y
      rw [Matrix.mul_apply] at e
      simp only [Matrix.conjTranspose_apply] at e
      rw [e, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
      by_cases h : y' = y <;> simp [h]
    calc
      _ = (q : K)⁻¹ * H x y' * (∑ b, star (H b y') * H b y) * star (H x y) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
        rw [gram]
        by_cases h : y = y'
        · subst h
          simp only [ite_true]
          rw [mul_assoc ((q : K)⁻¹ * H x y), mul_comm (q : K), ← mul_assoc, mul_assoc ((q : K)⁻¹),
            Unitary.mul_star_self_of_mem (hH.apply_mem x y)]
          field_simp
        · simp [Ne.symm h, h]
  · simp [hx]

/-- Every matrix is the sum of the host basis matrices weighted by its host coordinates. -/
theorem hostCoord_expand (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (M : Matrix (Fin q) (Fin q) K) :
    M = ∑ x, ∑ y, hostCoord H M x y • hostBasis H x y := by
  ext a b
  have gram : ∀ b', ∑ y, H b' y * star (H b y) = if b' = b then (q : K) else 0 := by
    intro b'
    have e := congrFun (congrFun hH.mul_conjTranspose b') b
    rw [Matrix.mul_apply] at e
    simp only [Matrix.conjTranspose_apply] at e
    rw [e, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    by_cases h : b' = b <;> simp [h]
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hostBasis_apply, ite_true, hostCoord]
    calc
      _ = ∑ b', M a b' * (q : K)⁻¹ * ((∑ y, H b' y * star (H b y))) := by
        simp only [gram, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ b]
        simp only [Finset.mem_univ, ite_true]
        field_simp
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b' _ => ?_
        calc
          _ = (star (H a y) * H a y) * (M a b' * (q : K)⁻¹ * (H b' y * star (H b y))) := by
            rw [Unitary.star_mul_self_of_mem (hH.apply_mem a y), one_mul]
          _ = _ := by ring
  · intro x _ hx
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hostBasis_apply, Ne.symm hx, ite_false,
      mul_zero, Finset.sum_const_zero]
  · simp

/-- **The product of two basis vectors** (Lemma 14.4): `(P_x Q_y)(P_{x'} Q_{y'}) = s_1(x, y'; y, x') P_x Q_{y'}`. -/
theorem hostBasis_mul (hH : H.IsHadamard) (x y x' y' : Fin q) :
    hostBasis H x y * hostBasis H x' y' = crossingEntry H x.val y'.val y.val x'.val • hostBasis H x y' := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [hostBasis_apply, crossingEntry, natEntry, x.isLt, y.isLt, x'.isLt, y'.isLt, and_self, dite_true, Fin.eta]
  rw [Finset.sum_eq_single x']
  · by_cases h : a = x
    · simp only [h, ite_true]
      calc
        _ = (q : K)⁻¹ * (H x y * star (H x' y)) * ((q : K)⁻¹ * (H x' y' * star (H b y'))) := by simp
        _ = (star (H x y') * H x y') * ((q : K)⁻¹ * (q : K)⁻¹ * H x y * star (H x' y) * H x' y' *
              star (H b y')) := by
          rw [Unitary.star_mul_self_of_mem (hH.apply_mem x y'), one_mul]; ring
        _ = _ := by ring
    · simp [h]
  · intro c _ hc
    simp [hc]
  · simp

/-- The checkerboard column projections sum to the identity. -/
theorem sum_columnProjection (hH : H.IsHadamard) (hq : (q : K) ≠ 0) :
    ∑ y, checkerboardColumnProjection H y = 1 := by
  ext a b
  simp only [Matrix.sum_apply, checkerboardColumnProjection_apply, Fintype.card_fin, ← Finset.mul_sum]
  have e := congrFun (congrFun hH.mul_conjTranspose a) b
  rw [Matrix.mul_apply] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [e, Matrix.smul_apply, Fintype.card_fin, smul_eq_mul]
  by_cases h : a = b
  · subst h
    simp [Matrix.one_apply, hq]
  · simp [Matrix.one_apply, h]

omit [StarRing K] in
/-- The checkerboard row projections sum to the identity. -/
theorem sum_rowProjection : ∑ x : Fin q, (checkerboardRowProjection x : Matrix (Fin q) (Fin q) K) = 1 := by
  ext a b
  simp only [Matrix.sum_apply, checkerboardRowProjection_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) h

/-- A row projection is the sum of the host basis matrices of its row. -/
theorem rowProjection_eq_sum (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (x : Fin q) :
    checkerboardRowProjection x = ∑ y, hostBasis H x y := by
  simp only [hostBasis, ← Matrix.mul_sum, sum_columnProjection hH hq, Matrix.mul_one]

/-- A column projection is the sum of the host basis matrices of its column. -/
theorem columnProjection_eq_sum (y : Fin q) :
    checkerboardColumnProjection H y = ∑ x, hostBasis H x y := by
  simp only [hostBasis, ← Matrix.sum_mul, sum_rowProjection, Matrix.one_mul]

end Basis

section RowSum

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **Every row of the passage of a word is a resolution of the identity** (Theorem 14.1). -/
theorem wordBlock_rowSum (M : MagicBlocks dim letters n h) (W : Word) (old : MagicBlocks.OnWord letters W)
    (j : ℕ) (hj : j < n) (y' y : List ℕ) (v' : Valid dim W y') (v : Valid dim W y) :
    ∑ i : Fin n, wordBlock n h W j i.val y' y = if y' = y then 1 else 0 := by
  induction W generalizing j y' y with
  | nil =>
      cases v'; cases v
      simp only [wordBlock, ite_true]
      rw [sum_fin_delta_left hj (fun _ => (1 : K))]
  | cons x W ih =>
      cases v' with
      | cons ha' v'' =>
      cases v with
      | cons ha v₃ =>
      rename_i a' r' a r
      have oldx : x.1 ∈ letters := old x List.mem_cons_self
      have oldW : MagicBlocks.OnWord letters W := fun b hb => old b (List.mem_cons_of_mem x hb)
      simp only [wordBlock]
      rw [Finset.sum_comm]
      have inner : ∀ k : Fin n, (∑ i : Fin n, h x k.val i.val a' a * wordBlock n h W j k.val r' r) =
          (if a' = a then 1 else 0) * wordBlock n h W j k.val r' r := by
        intro k
        rw [← Finset.sum_mul, M.row x oldx k.val k.isLt a' a ha' ha]
      simp only [inner]
      rw [← Finset.mul_sum, ih oldW j hj r' r v'' v₃]
      by_cases s₁ : a' = a <;> by_cases s₂ : r' = r <;> simp [s₁, s₂]

end RowSum

section Passage

variable {K : Type} [Field K] [StarRing K] {q : ℕ} (dim : ℕ → ℕ) (H : Matrix (Fin q) (Fin q) K)
  (hL hR : Blocks K) (W : Word)

/-- The coefficient `(h^W_{z x} j^W_{w y})_{t s}` of the host passage: the passage of `A_R` first,
then that of `A_L` (Theorem 14.1). -/
def hostCoeff (t s : List ℕ) (z x w y : Fin q) : K :=
  wmul dim W (wordBlock q hL W z.val x.val) (wordBlock q hR W w.val y.val) t s

/-- **The host passage of a word** (Lemma 14.7) at the assignments `t` (output) and `s`
(input): `Γ^W_{t s}(P_x Q_y) = Σ_{z,w} (h^W_{z x} j^W_{w y})_{t s} P_z Q_w`. -/
def hostPassage (t s : List ℕ) : Matrix (Fin q) (Fin q) K →ₗ[K] Matrix (Fin q) (Fin q) K :=
  ∑ x, ∑ y, ∑ z, ∑ w, hostCoeff dim hL hR W t s z x w y • (hostCoordLin H x y).smulRight (hostBasis H z w)

/-- The host passage expands in the host basis with the host coefficients. -/
theorem hostPassage_apply (t s : List ℕ) (M : Matrix (Fin q) (Fin q) K) :
    hostPassage dim H hL hR W t s M =
      ∑ x, ∑ y, ∑ z, ∑ w, (hostCoeff dim hL hR W t s z x w y * hostCoord H M x y) • hostBasis H z w := by
  simp only [hostPassage, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_smul]
  rfl

variable {dim H hL hR W}

/-- The host passage of a host basis matrix expands with the host coefficients. -/
theorem hostPassage_basis (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (t s : List ℕ) (x y : Fin q) :
    hostPassage dim H hL hR W t s (hostBasis H x y) =
      ∑ z, ∑ w, hostCoeff dim hL hR W t s z x w y • hostBasis H z w := by
  rw [hostPassage_apply, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [hostCoord_basis hH hq]
    · intro y' _ hy
      simp [hostCoord_basis hH hq, hy]
    · simp
  · intro x' _ hx
    simp [hostCoord_basis hH hq, hx]
  · simp

variable {letters : List ℕ}

/-- Summing the host coefficients over `y` gives the left word block. -/
theorem hostCoeff_sum_right (MR : MagicBlocks dim letters q hR) (old : MagicBlocks.OnWord letters W)
    (t s : List ℕ) (vs : Valid dim W s) (z x w : Fin q) :
    ∑ y, hostCoeff dim hL hR W t s z x w y = wordBlock q hL W z.val x.val t s := by
  unfold hostCoeff wmul
  rw [← sumOver_finsetSum]
  rw [sumOver_congr dim W (g := fun m => (if s = m then 1 else 0) * wordBlock q hL W z.val x.val t m)]
  · rw [MagicBlocks.sumOver_delta dim W s vs]
  · intro m vm
    rw [← Finset.mul_sum, wordBlock_rowSum MR W old w.val w.isLt m s vm vs]
    by_cases e : s = m
    · subst e; simp
    · simp [e, Ne.symm e]

/-- Summing the host coefficients over `x` gives the right word block. -/
theorem hostCoeff_sum_left (ML : MagicBlocks dim letters q hL) (old : MagicBlocks.OnWord letters W)
    (t s : List ℕ) (vt : Valid dim W t) (z w y : Fin q) :
    ∑ x, hostCoeff dim hL hR W t s z x w y = wordBlock q hR W w.val y.val t s := by
  unfold hostCoeff wmul
  rw [← sumOver_finsetSum]
  rw [sumOver_congr dim W (g := fun m => (if t = m then 1 else 0) * wordBlock q hR W w.val y.val m s)]
  · rw [MagicBlocks.sumOver_delta dim W t vt]
  · intro m vm
    rw [← Finset.sum_mul, wordBlock_rowSum ML W old z.val z.isLt t m vt vm]

/-- **The host passage reads the regular corners of the shore L** (Lemma 14.7):
`Γ^W_{t s}(P_x) = Σ_z h^W_{z x}(t, s) P_z`. -/
theorem hostPassage_rowProjection (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (MR : MagicBlocks dim letters q hR)
    (old : MagicBlocks.OnWord letters W) (t s : List ℕ) (vs : Valid dim W s) (x : Fin q) :
    hostPassage dim H hL hR W t s (checkerboardRowProjection x) =
      ∑ z : Fin q, wordBlock q hL W z.val x.val t s • checkerboardRowProjection z := by
  rw [rowProjection_eq_sum hH hq x, map_sum]
  simp only [hostPassage_basis hH hq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm, rowProjection_eq_sum hH hq z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul, hostCoeff_sum_right MR old t s vs]

/-- **The host passage reads the regular corners of the shore R** (Lemma 14.7):
`Γ^W_{t s}(Q_y) = Σ_w j^W_{w y}(t, s) Q_w`. -/
theorem hostPassage_columnProjection (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (old : MagicBlocks.OnWord letters W) (t s : List ℕ) (vt : Valid dim W t) (y : Fin q) :
    hostPassage dim H hL hR W t s (checkerboardColumnProjection H y) =
      ∑ w : Fin q, wordBlock q hR W w.val y.val t s • checkerboardColumnProjection H w := by
  rw [columnProjection_eq_sum y, map_sum]
  simp only [hostPassage_basis hH hq]
  rw [Finset.sum_comm]
  have rhs : ∑ w : Fin q, wordBlock q hR W w.val y.val t s • checkerboardColumnProjection H w =
      ∑ z, ∑ w, wordBlock q hR W w.val y.val t s • hostBasis H z w := by
    simp only [columnProjection_eq_sum, Finset.smul_sum]
    exact Finset.sum_comm
  rw [rhs]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul, hostCoeff_sum_left ML old t s vt]

/-- **The host passage fixes the unit** (Lemma 14.7): `Γ^W_{t s}(1) = [t = s]`. -/
theorem hostPassage_one (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (MR : MagicBlocks dim letters q hR) (old : MagicBlocks.OnWord letters W) (t s : List ℕ)
    (vt : Valid dim W t) (vs : Valid dim W s) :
    hostPassage dim H hL hR W t s 1 = if t = s then 1 else 0 := by
  rw [← sum_rowProjection, map_sum]
  simp only [hostPassage_rowProjection hH hq MR old t s vs]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, wordBlock_rowSum ML W old _ (Fin.isLt _) t s vt vs]
  by_cases e : t = s
  · simp [e, sum_rowProjection]
  · simp [e]

end Passage

section Product

section Sums

variable {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M] (dim : ℕ → ℕ)

/-- Summing over assignments commutes with scalar multiplication. -/
theorem sumOver_smul (W : Word) (c : R) (f : List ℕ → M) :
    sumOver dim W (fun m => c • f m) = c • sumOver dim W f := by
  induction W generalizing f with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Summing scalar multiples of a fixed matrix is the summed scalar times the matrix. -/
theorem sumOver_smul_const (W : Word) (f : List ℕ → R) (E : M) :
    sumOver dim W (fun m => f m • E) = sumOver dim W f • E := by
  induction W generalizing f with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Reordering a fourfold finite sum: `Σ_a Σ_b Σ_c Σ_d = Σ_c Σ_b Σ_d Σ_a`. -/
theorem sum_comm_four {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (G : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ c, ∑ b, ∑ d, ∑ a, G a b c d := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm]
  exact Finset.sum_comm

end Sums

section Mid

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {W : Word}

/-- Word multiplication depends only on the middle factor through its value. -/
theorem wmul_congr_mid {A G G' D : List ℕ → List ℕ → K} {t u : List ℕ}
    (e : ∀ a b, Valid dim W a → Valid dim W b → G a b = G' a b) :
    wmul dim W A (wmul dim W G D) t u = wmul dim W A (wmul dim W G' D) t u :=
  wmul_congr (fun _ _ => rfl) fun m vm => wmul_congr (fun n vn => e m n vm vn) fun _ _ => rfl

/-- Word multiplication of conditional matrices is the product of the conditions times the product. -/
theorem wmul_ite_ite (A D : List ℕ → List ℕ → K) (p r : Prop) [Decidable p] [Decidable r] (t u : List ℕ) :
    wmul dim W (fun a b => if p then A a b else 0) (fun a b => if r then D a b else 0) t u =
      (if p then 1 else 0) * (if r then 1 else 0) * wmul dim W A D t u := by
  unfold wmul
  by_cases hp : p <;> by_cases hr : r <;> simp [hp, hr, ← sumOver_mul_left dim W (0 : K)]

/-- **The source cube of a word** (for Lemma 14.7) in blocks, from the crossing `σa` at the
entrance of the word to the crossing `σb` at its exit (`σ f c y x` is the coefficient
`s(f, c; y, x)`, inputs `y` in `A_R` and `x` in `A_L`):
`Σ_{f,c} σa(f, c; y, x) h_{z f} j_{w c} = Σ_{v,k} σb(z, w; v, k) j_{v y} h_{k x}`, the passage of the
factor written on the right applied first. -/
def WordCube (dim : ℕ → ℕ) (q : ℕ) (hL hR : Blocks K) (W : Word) (σa σb : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ y x z w : Fin q, ∀ t s, Valid dim W t → Valid dim W s →
    ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val y.val x.val *
        wmul dim W (wordBlock q hL W z.val f.val) (wordBlock q hR W w.val c.val) t s =
      ∑ v : Fin q, ∑ k : Fin q, σb z.val w.val v.val k.val *
        wmul dim W (wordBlock q hR W v.val y.val) (wordBlock q hL W k.val x.val) t s

end Mid

variable {K : Type} [Field K] [StarRing K] {q : ℕ} {dim : ℕ → ℕ} {H : Matrix (Fin q) (Fin q) K}
  {hL hR : Blocks K} {W : Word} {letters : List ℕ}

/-- **The coefficient identity of the product law** (Lemma 14.7): at a word with the cube `s_1 → s_1`,
`Σ_{w,z'} s_1(z, w'; w, z') (h_{z x} j_{w y} h_{z' x'} j_{w' y'})_{t s} = s_1(x, y'; y, x') (h_{z x} j_{w' y'})_{t s}`. -/
theorem hostCoeff_cube (ML : MagicBlocks dim letters q hL) (MR : MagicBlocks dim letters q hR)
    (old : MagicBlocks.OnWord letters W) (cube : WordCube dim q hL hR W (crossingEntry H) (crossingEntry H))
    (x y x' y' z w' : Fin q) (t s : List ℕ) (vt : Valid dim W t) (vs : Valid dim W s) :
    ∑ w : Fin q, ∑ z' : Fin q, crossingEntry H z.val w'.val w.val z'.val *
        wmul dim W (fun a b => hostCoeff dim hL hR W a b z x w y) (fun a b => hostCoeff dim hL hR W a b z' x' w' y') t s =
      crossingEntry H x.val y'.val y.val x'.val * hostCoeff dim hL hR W t s z x w' y' := by
  let A := wordBlock q hL W z.val x.val
  let D := wordBlock q hR W w'.val y'.val
  let jb := fun (w y : Fin q) => wordBlock q hR W w.val y.val
  let hb := fun (z x : Fin q) => wordBlock q hL W z.val x.val
  have h1 : ∀ w z', wmul dim W (fun a b => hostCoeff dim hL hR W a b z x w y)
      (fun a b => hostCoeff dim hL hR W a b z' x' w' y') t s =
        wmul dim W A (wmul dim W (wmul dim W (jb w y) (hb z' x')) D) t s := by
    intro w z'
    show wmul dim W (wmul dim W A (jb w y)) (wmul dim W (hb z' x') D) t s = _
    rw [wmul_assoc, ← wmul_assoc (jb w y) (hb z' x') D]
  simp only [h1]
  have h2 : wmul dim W A (wmul dim W (fun a b => ∑ w : Fin q, ∑ z' : Fin q, crossingEntry H z.val w'.val w.val z'.val *
      wmul dim W (jb w y) (hb z' x') a b) D) t s =
      ∑ w : Fin q, ∑ z' : Fin q, crossingEntry H z.val w'.val w.val z'.val *
        wmul dim W A (wmul dim W (wmul dim W (jb w y) (hb z' x')) D) t s := by
    rw [wmul_sum_mid Finset.univ A D (fun w a b => ∑ z' : Fin q, crossingEntry H z.val w'.val w.val z'.val *
      wmul dim W (jb w y) (hb z' x') a b)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wmul_sum_mid Finset.univ A D (fun z' a b => crossingEntry H z.val w'.val w.val z'.val *
      wmul dim W (jb w y) (hb z' x') a b)]
    exact Finset.sum_congr rfl fun z' _ => wmul_smul_mid _ A D _ t s
  rw [← h2, wmul_congr_mid (G' := fun a b => ∑ f : Fin q, ∑ c : Fin q, crossingEntry H f.val c.val y.val x'.val *
      wmul dim W (hb z f) (jb w' c) a b) (fun a b va vb => (cube y x' z w' a b va vb).symm)]
  rw [wmul_sum_mid Finset.univ A D (fun f a b => ∑ c : Fin q, crossingEntry H f.val c.val y.val x'.val *
      wmul dim W (hb z f) (jb w' c) a b)]
  have term : ∀ f c : Fin q, wmul dim W A (wmul dim W (wmul dim W (hb z f) (jb w' c)) D) t s =
      (if x.val = f.val then 1 else 0) * (if c.val = y'.val then 1 else 0) * wmul dim W A D t s := by
    intro f c
    rw [wmul_assoc (hb z f) (jb w' c) D, ← wmul_assoc A (hb z f) (wmul dim W (jb w' c) D)]
    rw [← wmul_ite_ite]
    refine wmul_congr (fun m vm => ?_) (fun m vm => ?_)
    · exact ML.wordBlock_rowOrthogonal W old z.val x.val f.val x.isLt f.isLt t m vt vm
    · have e := MR.wordBlock_rowOrthogonal W old w'.val c.val y'.val c.isLt y'.isLt m s vm vs
      show wmul dim W (jb w' c) D m s = _
      unfold wmul
      rw [e]
      by_cases hc : c.val = y'.val
      · simp only [hc, ite_true]
        rfl
      · simp [hc]
  have collapse : ∀ f : Fin q, (∑ c : Fin q, crossingEntry H f.val c.val y.val x'.val *
      wmul dim W A (wmul dim W (wmul dim W (hb z f) (jb w' c)) D) t s) =
      (if x.val = f.val then crossingEntry H f.val y'.val y.val x'.val * wmul dim W A D t s else 0) := by
    intro f
    simp only [term]
    rw [Finset.sum_eq_single y']
    · by_cases hf : x.val = f.val <;> simp [hf]
    · intro c _ hc
      have : c.val ≠ y'.val := fun e => hc (Fin.ext e)
      simp [this]
    · simp
  have each : ∀ f : Fin q, wmul dim W A (wmul dim W (fun a b => ∑ c : Fin q,
      crossingEntry H f.val c.val y.val x'.val * wmul dim W (hb z f) (jb w' c) a b) D) t s =
      (if x.val = f.val then crossingEntry H f.val y'.val y.val x'.val * wmul dim W A D t s else 0) := by
    intro f
    rw [wmul_sum_mid Finset.univ A D (fun c a b => crossingEntry H f.val c.val y.val x'.val *
      wmul dim W (hb z f) (jb w' c) a b), ← collapse f]
    exact Finset.sum_congr rfl fun c _ => wmul_smul_mid _ A D _ t s
  rw [Finset.sum_congr rfl fun f _ => each f, Finset.sum_eq_single x]
  · simp only [ite_true]
    rfl
  · intro f _ hf
    have : x.val ≠ f.val := fun e => hf (Fin.ext e).symm
    simp [this]
  · simp

/-- The host passage of a product of host basis matrices, in closed form. -/
theorem hostPassage_basis_mul (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (MR : MagicBlocks dim letters q hR) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim q hL hR W (crossingEntry H) (crossingEntry H))
    (t s : List ℕ) (vt : Valid dim W t) (vs : Valid dim W s) (x y x' y' : Fin q) :
    hostPassage dim H hL hR W t s (hostBasis H x y * hostBasis H x' y') =
      sumOver dim W (fun m => hostPassage dim H hL hR W t m (hostBasis H x y) *
        hostPassage dim H hL hR W m s (hostBasis H x' y')) := by
  rw [hostBasis_mul hH, map_smul, hostPassage_basis hH hq]
  simp only [hostPassage_basis hH hq, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hostBasis_mul hH,
    smul_smul]
  simp only [sumOver_finsetSum, sumOver_smul_const]
  rw [sum_comm_four]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w' _ => ?_
  simp only [← Finset.sum_smul]
  congr 1
  rw [← hostCoeff_cube ML MR old cube x y x' y' z w' t s vt vs]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z' _ => ?_
  unfold wmul
  rw [← sumOver_mul_left]
  exact sumOver_congr dim W fun m _ => by ring

/-- **The host passage is natural for the host product** (Lemma 14.7): at a word whose
passages are magic arrays and which has the source cube `s_1 → s_1`,
`Γ^W_{t s}(M N) = Σ_m Γ^W_{t m}(M) Γ^W_{m s}(N)`. -/
theorem hostPassage_mul (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (MR : MagicBlocks dim letters q hR) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim q hL hR W (crossingEntry H) (crossingEntry H))
    (t s : List ℕ) (vt : Valid dim W t) (vs : Valid dim W s) (M N : Matrix (Fin q) (Fin q) K) :
    hostPassage dim H hL hR W t s (M * N) =
      sumOver dim W (fun m => hostPassage dim H hL hR W t m M * hostPassage dim H hL hR W m s N) := by
  rw [hostCoord_expand hH hq M, hostCoord_expand hH hq N]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, sumOver_finsetSum,
    sumOver_smul, hostPassage_basis_mul hH hq ML MR old cube t s vt vs]

end Product

end SymPlGH.Record.Direct
