module

public import SymPlGH.Hardness.Ordinary.Chart.DiagonalTest
public import SymPlGH.Evaluation.Parity.BTwoEntries

/-!
# Hidden sectors of the triangle slices

Lemma 35.10 (first paragraph). In the hidden
law the hidden block of the triangle slice with input outer `j`, output outer
`i` and control of outer label `k` is a multiple of `|w_{i,b}⟩⟨w_{j,b}|`,
`w_{l,b} = h^{-1/2} conj U_l(·, b)`, with `b = j *_i k`: the triangles act in
the sectors `b`. A control of outer label `b` fixes the outer label on the
sector `b`. Hence commuting triangles give, in every sector `b = j *_i k`,
the intertwining of the payload blocks (`payload_intertwine`):

  `Σ_W M_{k,Z}(X, W) M^{jj}_{b,Z'}(W, Y) = Σ_W M^{ii}_{b,Z'}(X, W) M_{k,Z}(W, Y)`,

`M_{k,Z}(X, Y) = conj C_ik(X, Z) conj C_ij(X, Y) C_jk(Y, Z)`.

The compression to sectors is `sectorComp`; it multiplies by the
completeness of the character table (`U_orth`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- A triple sum may be taken with the last index outermost. -/
theorem sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

/-- A fivefold sum may be taken with the last three indices outermost. -/
theorem sum_reorder5 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (F : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, F a b c d e := by
  rw [sum_swap3 (fun a b c => ∑ d, ∑ e, F a b c d e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_swap3 (fun a b d => ∑ e, F a b c d e)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_swap3 (fun a b e => F a b c d e)]

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- The colour of outer label `i`, middle label `Z` and hidden label `a`. -/
def col (i : Fin H.h) (Z : Fin H.s × Cube H.e) (a : Fin H.h) : Fin L.order :=
  H.label.symm (i, Z.1, Z.2, a)

/-- The label of a hidden-law colour is its tuple of coordinates. -/
theorem label_col (i Z a) : H.label (H.col i Z a) = (i, Z.1, Z.2, a) := Equiv.apply_symm_apply _ _

/-- The compression of a matrix to the hidden currents `t`, `t'`. -/
def sectorComp (M : Matrix (Fin L.order) (Fin L.order) ℂ) (i : Fin H.h) (Z : Fin H.s × Cube H.e)
    (t j : Fin H.h) (W : Fin H.s × Cube H.e) (t' : Fin H.h) : ℂ :=
  ∑ a, ∑ a', H.U i a t * M (H.col i Z a) (H.col j W a') * star (H.U j a' t')

/-- The rows of each character table are orthogonal with squared norm `h`. -/
theorem U_row_orth (i : Fin H.h) (a a' : Fin H.h) :
    ∑ t, H.U i a t * star (H.U i a' t) = if a = a' then (H.h : ℂ) else 0 := by
  have := congrFun (congrFun (H.U_orth i) a) a'
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- The columns of each character table are orthogonal with squared norm `h`. -/
theorem U_col_orth (i : Fin H.h) (t t' : Fin H.h) :
    ∑ a, star (H.U i a t) * H.U i a t' = if t = t' then (H.h : ℂ) else 0 := by
  have hh : (H.h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < H.h by have := H.two_le_h; omega).ne'
  have h1 : ((H.h : ℂ)⁻¹ • H.U i) * (H.U i)ᴴ = 1 := by
    rw [Matrix.smul_mul, H.U_orth, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have h2 : (H.U i)ᴴ * ((H.h : ℂ)⁻¹ • H.U i) = 1 := mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 t) t'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at h3
  have : ∑ a, star (H.U i a t) * H.U i a t' =
      (H.h : ℂ) * ∑ a, star (H.U i a t) * ((H.h : ℂ)⁻¹ * H.U i a t') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  rw [this, h3]
  split_ifs <;> simp

/-- Every entry of a character table is nonzero. -/
theorem U_ne_zero (i a t : Fin H.h) : H.U i a t ≠ 0 := by
  obtain ⟨k, hk⟩ := H.mul_inv i t
  intro h0
  have := H.U_mul i a t k
  rw [hk, H.U_one, h0, zero_mul] at this
  exact one_ne_zero this

/-- The character table entry at `t t` is the square of the entry at `t`. -/
theorem u_sq (i a t : Fin H.h) : H.U i a (H.mul i t t) = H.U i a t * H.U i a t := H.U_mul i a t t

/-- The entries of a character table have modulus one. -/
theorem u_norm (i a t : Fin H.h) : ‖H.U i a t‖ = 1 := by
  have : Nonempty (Fin H.h) := ⟨⟨0, by have := H.two_le_h; omega⟩⟩
  obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun t => ‖H.U i a t‖)
    Finset.univ_nonempty
  obtain ⟨t₁, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun t => ‖H.U i a t‖)
    Finset.univ_nonempty
  have hle : ‖H.U i a t₀‖ ≤ 1 := by
    have h := hmax (H.mul i t₀ t₀) (Finset.mem_univ _)
    rw [u_sq, norm_mul] at h
    have hp : 0 < ‖H.U i a t₀‖ := norm_pos_iff.mpr (H.U_ne_zero i a t₀)
    nlinarith
  have hge : 1 ≤ ‖H.U i a t₁‖ := by
    have h := hmin (H.mul i t₁ t₁) (Finset.mem_univ _)
    rw [u_sq, norm_mul] at h
    have hp : 0 < ‖H.U i a t₁‖ := norm_pos_iff.mpr (H.U_ne_zero i a t₁)
    nlinarith
  have h1 := hmax t (Finset.mem_univ _)
  have h2 := hmin t (Finset.mem_univ _)
  linarith

/-- Every entry of a character table has unit modulus. -/
theorem u_unimod (i a t : Fin H.h) : star (H.U i a t) * H.U i a t = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, u_norm]
  simp

/-- Sums over colours by outer, middle and hidden labels. -/
theorem sum_col (f : Fin L.order → ℂ) :
    ∑ u, f u = ∑ l, ∑ Y : Fin H.s × Cube H.e, ∑ c, f (H.col l Y c) := by
  rw [← Equiv.sum_comp H.label.symm]
  simp only [Fintype.sum_prod_type, col]

/-- **Completeness of the hidden currents.** -/
theorem sum_insert (A B : Fin L.order) (M N : Matrix (Fin L.order) (Fin L.order) ℂ) :
    ∑ u, M A u * N u B = (H.h : ℂ)⁻¹ * ∑ l, ∑ Y, ∑ t'',
      (∑ c, M A (H.col l Y c) * star (H.U l c t'')) * (∑ c', H.U l c' t'' * N (H.col l Y c') B) := by
  have hh : (H.h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < H.h by have := H.two_le_h; omega).ne'
  rw [H.sum_col]
  rw [eq_inv_mul_iff_mul_eq₀ hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have hc : ∀ c', ∑ t'', M A (H.col l Y c) * star (H.U l c t'') * (H.U l c' t'' * N (H.col l Y c') B) =
      M A (H.col l Y c) * N (H.col l Y c') B * (∑ t'', H.U l c' t'' * star (H.U l c t'')) := by
    intro c'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hc, H.U_row_orth]
  rw [Finset.sum_eq_single c]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

/-- **Products of compressions.** -/
theorem sectorComp_mul (M N : Matrix (Fin L.order) (Fin L.order) ℂ) (i Z t j W t') :
    H.sectorComp (M * N) i Z t j W t' = (H.h : ℂ)⁻¹ *
      ∑ l, ∑ Y, ∑ t'', H.sectorComp M i Z t l Y t'' * H.sectorComp N l Y t'' j W t' := by
  unfold sectorComp
  simp only [Matrix.mul_apply]
  simp_rw [H.sum_insert _ _ M N]
  -- both sides as one five-fold sum
  have lhs : ∀ a a', H.U i a t * ((H.h : ℂ)⁻¹ * ∑ l, ∑ Y, ∑ t'',
      (∑ c, M (H.col i Z a) (H.col l Y c) * star (H.U l c t'')) *
        (∑ c', H.U l c' t'' * N (H.col l Y c') (H.col j W a'))) * star (H.U j a' t') =
      (H.h : ℂ)⁻¹ * ∑ l, ∑ Y, ∑ t'', (H.U i a t * ∑ c, M (H.col i Z a) (H.col l Y c) *
        star (H.U l c t'')) * ((∑ c', H.U l c' t'' * N (H.col l Y c') (H.col j W a')) *
          star (H.U j a' t')) := by
    intro a a'
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun Y _ =>
      Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun c' _ => by ring
  simp_rw [lhs, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hl : ∀ l Y t'', ∑ a, ∑ a', H.U i a t * M (H.col i Z a) (H.col l Y a') * star (H.U l a' t'') =
      ∑ a, H.U i a t * ∑ c, M (H.col i Z a) (H.col l Y c) * star (H.U l c t'') := by
    intro l Y t''
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hr : ∀ l Y t'', ∑ a, ∑ a', H.U l a t'' * N (H.col l Y a) (H.col j W a') * star (H.U j a' t') =
      ∑ a', (∑ c', H.U l c' t'' * N (H.col l Y c') (H.col j W a')) * star (H.U j a' t') := by
    intro l Y t''
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hl, hr, Finset.sum_mul_sum]
  exact sum_reorder5 _

/-- The columns of each character table are orthogonal with squared norm `h`. -/
theorem U_col_orth' (i : Fin H.h) (t t' : Fin H.h) :
    ∑ a, H.U i a t * star (H.U i a t') = if t = t' then (H.h : ℂ) else 0 := by
  have h := congrArg star (H.U_col_orth i t t')
  rw [star_sum] at h
  simp only [star_mul', star_star] at h
  rw [h]
  split_ifs <;> simp

/-- The core at two hidden-law colours factors through the gauge, the middle matrix and the
    character tables. -/
theorem core_col (k i : Fin H.h) (Zc Z : Fin H.s × Cube H.e) (d a : Fin H.h) :
    L.core (H.col k Zc d) (H.col i Z a) = H.gauge (H.col k Zc d) * H.gauge (H.col i Z a) *
      (H.C k i Zc Z * H.U k d i * H.U i a k) := by
  rw [H.core_eq, H.label_col, H.label_col]

/-- **The triangle slices in sectors** (Lemma 35.10, first paragraph). -/
theorem sectorComp_triangle (sc : ℂ) (k : Fin H.h) (Zc : Fin H.s × Cube H.e) (d : Fin H.h)
    (i : Fin H.h) (Z : Fin H.s × Cube H.e) (t j : Fin H.h) (W : Fin H.s × Cube H.e) (t' : Fin H.h) :
    H.sectorComp (SymPlGH.ProjectingSpider.triangleSlice L.core sc (H.col k Zc d)) i Z t j W t' =
      if t = H.mul i j k ∧ t' = H.mul i j k then
        (H.h : ℂ) ^ 2 * sc⁻¹ * (star (H.U k d i) * H.U k d j) *
          (star (H.C k i Zc Z) * star (H.C i j Z W) * H.C k j Zc W)
      else 0 := by
  set b := H.mul i j k
  have hb : H.mul j i b = k := H.mul_inv_compat i j k
  set K := sc⁻¹ * (star (H.U k d i) * H.U k d j) *
    (star (H.C k i Zc Z) * star (H.C i j Z W) * H.C k j Zc W)
  have hentry : ∀ a a', SymPlGH.ProjectingSpider.triangleSlice L.core sc (H.col k Zc d)
      (H.col i Z a) (H.col j W a') =
      K * (star (H.U i a b)) * (star (H.U j a' i) * H.U j a' k) := by
    intro a a'
    unfold SymPlGH.ProjectingSpider.triangleSlice
    rw [H.core_col, H.core_col, H.core_col]
    simp only [star_mul', H.star_gauge]
    have hU : H.U i a b = H.U i a j * H.U i a k := H.U_mul i a j k
    rw [hU, star_mul']
    have g1 := H.gauge_mul_self (H.col k Zc d)
    have g2 := H.gauge_mul_self (H.col i Z a)
    have g3 := H.gauge_mul_self (H.col j W a')
    simp only [K]
    set R := sc⁻¹ * (star (H.U k d i) * H.U k d j) *
      (star (H.C k i Zc Z) * star (H.C i j Z W) * H.C k j Zc W) *
        (star (H.U i a j) * star (H.U i a k)) * (star (H.U j a' i) * H.U j a' k)
    linear_combination R * (H.gauge (H.col i Z a) * H.gauge (H.col i Z a) *
      (H.gauge (H.col j W a') * H.gauge (H.col j W a'))) * g1 +
      R * (H.gauge (H.col j W a') * H.gauge (H.col j W a')) * g2 + R * g3
  have hj : ∀ a', star (H.U j a' i) * H.U j a' k = H.U j a' b := by
    intro a'
    rw [← hb, H.U_mul j a' i b]
    linear_combination (H.U j a' b) * H.u_unimod j a' i
  have hsplit : H.sectorComp (SymPlGH.ProjectingSpider.triangleSlice L.core sc (H.col k Zc d))
      i Z t j W t' = K * ((∑ a, star (H.U i a b) * H.U i a t) *
        (∑ a', H.U j a' b * star (H.U j a' t'))) := by
    unfold sectorComp
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hentry, hj]
    ring
  rw [hsplit, H.U_col_orth, H.U_col_orth']
  by_cases h1 : b = t <;> by_cases h2 : b = t'
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]; simp only [K]; ring
  · rw [ite_eq_right h2, ite_eq_right (fun (h : t = b ∧ t' = b) => h2 h.2.symm)]; ring
  · rw [ite_eq_right h1, ite_eq_right (fun (h : t = b ∧ t' = b) => h1 h.1.symm)]; ring
  · rw [ite_eq_right h1, ite_eq_right (fun (h : t = b ∧ t' = b) => h1 h.1.symm)]; ring

/-- A triple sum with an indicator of `(l, t) = (l₀, t₀)` reduces to the sum at `l₀`. -/
theorem sum_ite_pair (l₀ t₀ : Fin H.h) (f : Fin H.h → (Fin H.s × Cube H.e) → ℂ) :
    ∑ l, ∑ Y, ∑ t'' : Fin H.h, (if l = l₀ ∧ t'' = t₀ then f l Y else 0) = ∑ Y, f l₀ Y := by
  rw [Finset.sum_eq_single l₀]
  · refine Finset.sum_congr rfl fun Y _ => ?_
    simp
  · intro l _ hl
    simp [hl]
  · simp

/-- If `l j b = b` in the hidden group, then `j = l`. -/
theorem eq_of_mul_eq_right {l j b : Fin H.h} (h : H.mul l j b = b) : j = l := by
  obtain ⟨k, hk⟩ := H.mul_inv l b
  have := H.mul_assoc l j b k
  rw [h, hk, H.mul_one] at this
  exact this.symm

/-- In the hidden group based at `j`, `j b = b`. -/
theorem mul_self_left (j b : Fin H.h) : H.mul j j b = b := by
  rw [H.mul_comm, H.mul_one]

/-- The payload block `M_{k,Z_c}(Z, W) = conj C_ki(Z_c, Z) conj C_ij(Z, W) C_kj(Z_c, W)` of the
triangle with control `(k, Z_c)` from outer `j` to outer `i`. -/
def payload (k i j : Fin H.h) (Zc Z W : Fin H.s × Cube H.e) : ℂ :=
  star (H.C k i Zc Z) * star (H.C i j Z W) * H.C k j Zc W

/-- **Intertwining in a sector** (Lemma 35.10): commuting triangle slices make
the moving payload block with control `k` intertwine the stationary payload
blocks with control `b = j *_i k` at outer labels `j` and `i`. -/
theorem payload_intertwine (sc : ℂ) (hsc : sc ≠ 0)
    (comm : ∀ c d, Commute (SymPlGH.ProjectingSpider.triangleSlice L.core sc c)
      (SymPlGH.ProjectingSpider.triangleSlice L.core sc d))
    (i j k : Fin H.h) (Zc Zs Z W : Fin H.s × Cube H.e) :
    ∑ Y, H.payload k i j Zc Z Y * H.payload (H.mul i j k) j j Zs Y W =
      ∑ Y, H.payload (H.mul i j k) i i Zs Z Y * H.payload k i j Zc Y W := by
  set b := H.mul i j k
  set a₀ : Fin H.h := ⟨0, by have := H.two_le_h; omega⟩
  have hh : (H.h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < H.h by have := H.two_le_h; omega).ne'
  have h := congrArg (fun M => H.sectorComp M i Z b j W b) (comm (H.col k Zc a₀) (H.col b Zs a₀))
  simp only [H.sectorComp_mul, H.sectorComp_triangle] at h
  -- the left side: only `l = j`, `t'' = b`
  have hL : ∀ l Y t'', (if b = H.mul i l k ∧ t'' = H.mul i l k then
      (H.h : ℂ) ^ 2 * sc⁻¹ * (star (H.U k a₀ i) * H.U k a₀ l) *
        (star (H.C k i Zc Z) * star (H.C i l Z Y) * H.C k l Zc Y) else 0) *
      (if t'' = H.mul l j b ∧ b = H.mul l j b then
        (H.h : ℂ) ^ 2 * sc⁻¹ * (star (H.U b a₀ l) * H.U b a₀ j) *
          (star (H.C b l Zs Y) * star (H.C l j Y W) * H.C b j Zs W) else 0) =
      if l = j ∧ t'' = b then (H.h : ℂ) ^ 4 * sc⁻¹ ^ 2 * (star (H.U k a₀ i) * H.U k a₀ j) *
        (H.payload k i j Zc Z Y * H.payload b j j Zs Y W) else 0 := by
    intro l Y t''
    by_cases hl : l = j
    · subst hl
      by_cases ht : t'' = b
      · subst ht
        rw [ite_eq_left (c := b = H.mul i l k ∧ b = H.mul i l k) ⟨rfl, rfl⟩,
          ite_eq_left (c := b = H.mul l l b ∧ b = H.mul l l b)
            ⟨(H.mul_self_left l b).symm, (H.mul_self_left l b).symm⟩,
          ite_eq_left (c := l = l ∧ b = b) ⟨rfl, rfl⟩, H.u_unimod]
        simp only [payload]; ring
      · rw [ite_eq_right (fun (hh : b = H.mul i l k ∧ t'' = H.mul i l k) => ht hh.2),
          ite_eq_right (fun (hh : l = l ∧ t'' = b) => ht hh.2), zero_mul]
    · rw [ite_eq_right (fun (hh : t'' = H.mul l j b ∧ b = H.mul l j b) =>
          hl (H.eq_of_mul_eq_right hh.2.symm).symm),
        ite_eq_right (fun (hh : l = j ∧ t'' = b) => hl hh.1), mul_zero]
  have hR : ∀ l Y t'', (if b = H.mul i l b ∧ t'' = H.mul i l b then
      (H.h : ℂ) ^ 2 * sc⁻¹ * (star (H.U b a₀ i) * H.U b a₀ l) *
        (star (H.C b i Zs Z) * star (H.C i l Z Y) * H.C b l Zs Y) else 0) *
      (if t'' = H.mul l j k ∧ b = H.mul l j k then
        (H.h : ℂ) ^ 2 * sc⁻¹ * (star (H.U k a₀ l) * H.U k a₀ j) *
          (star (H.C k l Zc Y) * star (H.C l j Y W) * H.C k j Zc W) else 0) =
      if l = i ∧ t'' = b then (H.h : ℂ) ^ 4 * sc⁻¹ ^ 2 * (star (H.U k a₀ i) * H.U k a₀ j) *
        (H.payload b i i Zs Z Y * H.payload k i j Zc Y W) else 0 := by
    intro l Y t''
    by_cases hl : l = i
    · subst hl
      by_cases ht : t'' = b
      · subst ht
        rw [ite_eq_left (c := b = H.mul l l b ∧ b = H.mul l l b)
            ⟨(H.mul_self_left l b).symm, (H.mul_self_left l b).symm⟩,
          ite_eq_left (c := b = H.mul l j k ∧ b = H.mul l j k) ⟨rfl, rfl⟩,
          ite_eq_left (c := l = l ∧ b = b) ⟨rfl, rfl⟩, H.u_unimod]
        simp only [payload]; ring
      · rw [ite_eq_right (fun (hh : b = H.mul l l b ∧ t'' = H.mul l l b) =>
            ht (hh.2.trans (H.mul_self_left l b))),
          ite_eq_right (fun (hh : l = l ∧ t'' = b) => ht hh.2), zero_mul]
    · rw [ite_eq_right (fun (hh : b = H.mul i l b ∧ t'' = H.mul i l b) =>
          hl (H.eq_of_mul_eq_right hh.1.symm)),
        ite_eq_right (fun (hh : l = i ∧ t'' = b) => hl hh.1), zero_mul]
  simp_rw [hL, hR, H.sum_ite_pair] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have hK : (H.h : ℂ) ^ 4 * sc⁻¹ ^ 2 * (star (H.U k a₀ i) * H.U k a₀ j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ (inv_ne_zero hsc)))
      (mul_ne_zero ((star_ne_zero).mpr (H.U_ne_zero _ _ _)) (H.U_ne_zero _ _ _))
  have h2 := mul_left_cancel₀ (inv_ne_zero hh) h
  exact mul_left_cancel₀ hK h2

end HiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
