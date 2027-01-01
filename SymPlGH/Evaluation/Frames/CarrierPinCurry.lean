module

public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Frames.PointReader
public import SymPlGH.Even.Record.ActionReaderLine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pin of two pointed codes inside a carrier and its mate (Lemmas 13.19 and 15.16)

See Lemmas 13.19 and 15.16
(`End(V) = V ⊗ Vᵛ` as a carrier of the old reference, with the range `Z_R` of an actual chart in it),
Section 15 and Lemma 13.19 (the reader `(I ⊗ p^*) c` of a carrier by a point).

For two codes `a`, `b` with points `pa`, `pb` crossed literally by every code (`PointFlips`), a carrier `V` and a
carrier `Vd` whose blocks are the transposes of those of `V` (its mate), the products of the reader blocks
`X_(l, r) := B^a_(pa l) B^b_(pb r)` of `V`, read as vectors of `V ⊗ Vd`, form a natural map from the pin
`line a ⊗ line b` (the code lines, passed by the crossings) into `V ⊗ Vd`:

* `block_mul_pointBlock`: a block of any code moves past a reader block, through the crossing with the pointed code;
* `pinCurryRaw_hom`: **the map `(l, r) ↦ X_(l, r)` is natural** from `line a ⊗ line b` to `V ⊗ Vd`;
* `pinCurryRaw_gram`: its Gram matrix is diagonal, with the squared norms of the `X_(l, r)`;
* `pinCurry`, `pinCurry_hom`, `pinCurry_iso`: when no `X_(l, r)` vanishes, the normalized map is a **natural
  isometry** from the pin into `V ⊗ Vd`, and `pinCurry_mul_conj`: its range projection is
  `Σ |X_c⟩⟨X_c| / ‖X_c‖²`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A block of a code moves past a reader block of a pointed code** (Lemma 13.19): through the half-braid of the two
codes at the carrier, read at the output point `p` crossed literally by every code. -/
theorem block_mul_pointBlock (V : F.Carrier Y) {s t : σ} {p : F.X t} (flips : F.PointFlips t p)
    (h w : F.X s) (m : F.X t) :
    passageBlock (V.pass s) h w * passageBlock (V.pass t) p m =
      ∑ j : F.X t × F.X s, F.cross s t j (w, m) •
        (passageBlock (V.pass t) p j.1 * passageBlock (V.pass s) h j.2) := by
  have hb := V.braid s t w h m p
  rw [← hb, Fintype.sum_eq_single (h, p)]
  · rw [flips s h (h, p), ite_eq_left rfl, one_smul]
  · intro i hi
    rw [flips s h i, ite_eq_right hi, zero_smul]

/-- **The raw pin map**: the pin point `(l, r)` goes to the product of the reader blocks `B^a_(pa l) B^b_(pb r)` of
`V`, read as a vector of `V ⊗ V`. -/
def pinCurryRaw (V : F.Carrier Y) (a b : σ) (pa : F.X a) (pb : F.X b) : Matrix (Y × Y) (F.X a × F.X b) ℂ :=
  Matrix.of fun y c => (passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2) y.1 y.2

/-- A Kronecker product applied to a matrix read as a vector is the two-sided product. -/
theorem kron_mul_vec_apply {Z : Type} (A B : Matrix Y Y ℂ) (M : Matrix (Y × Y) Z ℂ) (y : Y × Y) (z : Z) :
    ((A ⊗ₖ B) * M) y z = (A * Matrix.of (fun u v => M (u, v) z) * Bᵀ) y.1 y.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  ring

variable (V Vd : F.Carrier Y)

/-- Real scalars of the normalization: `s⁻¹ (x s⁻¹) = 1` and `s⁻¹ s⁻¹ = x⁻¹` for `s = √x`, `x > 0`. -/
theorem inv_sqrt_scalars {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * (x * (Real.sqrt x)⁻¹) = 1 ∧ (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ = x⁻¹ := by
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  refine ⟨?_, ?_⟩
  · calc (Real.sqrt x)⁻¹ * (x * (Real.sqrt x)⁻¹) =
          (Real.sqrt x)⁻¹ * ((Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹) := by rw [hs]
      _ = 1 := by field_simp
  · rw [← mul_inv, hs]

/-- The coefficient of the pin block of a code: the cable of the crossings with the two pointed codes. -/
theorem pin_block_apply (s : σ) {a b : σ} (β w : F.X s) (c d : F.X a × F.X b) :
    passageBlock (((F.lineCarrier a).tensor (F.lineCarrier b)).pass s) β w c d =
      ∑ h : F.X s, F.cross s a (c.1, h) (w, d.1) * F.cross s b (c.2, β) (h, d.2) := by
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  rfl

/-- The block sum of the pin map against a block of a code. -/
theorem pinBlocks_sandwich {a b : σ} {pa : F.X a} {pb : F.X b} (fa : F.PointFlips a pa)
    (fb : F.PointFlips b pb) (s : σ) (β w : F.X s) (l : F.X a) (r : F.X b) :
    ∑ h : F.X s, passageBlock (V.pass s) h w * (passageBlock (V.pass a) pa l * passageBlock (V.pass b) pb r) *
        passageBlock (V.pass s) h β =
      ∑ c : F.X a × F.X b, (∑ h : F.X s, F.cross s a (c.1, h) (w, l) * F.cross s b (c.2, β) (h, r)) •
        (passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2) := by
  have hcol := (V.magic s).columnSum β
  have hrow := (V.magic s).rowProduct
  have z : ∀ (h : F.X s) (A : Matrix Y Y ℂ) (k2 : F.X s),
      A * passageBlock (V.pass s) h k2 * passageBlock (V.pass s) h β =
        if k2 = β then A * passageBlock (V.pass s) h β else 0 := by
    intro h A k2
    rw [Matrix.mul_assoc, hrow h k2 β]
    by_cases hk : k2 = β
    · subst hk
      simp only [ite_true]
    · simp only [hk, ite_false, Matrix.mul_zero]
  have step : ∀ h : F.X s, passageBlock (V.pass s) h w *
      (passageBlock (V.pass a) pa l * passageBlock (V.pass b) pb r) * passageBlock (V.pass s) h β =
      ∑ j : F.X a × F.X s, ∑ k : F.X b, (F.cross s a j (w, l) * F.cross s b (k, β) (j.2, r)) •
        (passageBlock (V.pass a) pa j.1 * passageBlock (V.pass b) pb k * passageBlock (V.pass s) h β) := by
    intro h
    rw [← Matrix.mul_assoc, block_mul_pointBlock V fa h w l, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e3 := block_mul_pointBlock V fb h j.2 r
    have e4 : F.cross s a j (w, l) • (passageBlock (V.pass a) pa j.1 * passageBlock (V.pass s) h j.2) *
        passageBlock (V.pass b) pb r * passageBlock (V.pass s) h β =
        F.cross s a j (w, l) • (passageBlock (V.pass a) pa j.1 *
          (passageBlock (V.pass s) h j.2 * passageBlock (V.pass b) pb r) * passageBlock (V.pass s) h β) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [e4, e3, Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e5 : ∀ k2 : F.X s, F.cross s a j (w, l) • (passageBlock (V.pass a) pa j.1 *
        (F.cross s b (k, k2) (j.2, r) • (passageBlock (V.pass b) pb k * passageBlock (V.pass s) h k2)) *
          passageBlock (V.pass s) h β) =
        (F.cross s a j (w, l) * F.cross s b (k, k2) (j.2, r)) •
          (passageBlock (V.pass a) pa j.1 * passageBlock (V.pass b) pb k * passageBlock (V.pass s) h k2 *
            passageBlock (V.pass s) h β) := by
      intro k2
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    simp only [e5]
    rw [Fintype.sum_eq_single β]
    · rw [z h _ β, ite_eq_left rfl]
    · intro k2 hk2
      rw [z h _ k2, ite_eq_right hk2, smul_zero]
  rw [Finset.sum_congr rfl fun h _ => step h, Finset.sum_comm]
  have e2 : ∀ j : F.X a × F.X s, (∑ h : F.X s, ∑ k : F.X b,
      (F.cross s a j (w, l) * F.cross s b (k, β) (j.2, r)) •
        (passageBlock (V.pass a) pa j.1 * passageBlock (V.pass b) pb k * passageBlock (V.pass s) h β)) =
      ∑ k : F.X b, (F.cross s a j (w, l) * F.cross s b (k, β) (j.2, r)) •
        (passageBlock (V.pass a) pa j.1 * passageBlock (V.pass b) pb k) := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.smul_sum, ← Matrix.mul_sum, hcol, Matrix.mul_one]
  rw [Finset.sum_congr rfl fun j _ => e2 j, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  rw [Finset.sum_smul]

/-- **The pin map is natural** (Lemma 13.19 and Section 15): from the pin `line a ⊗ line b` of two codes with points
crossed literally by every code into `V ⊗ Vd`, `Vd` the mate of `V`. -/
theorem pinCurryRaw_hom (hmate : ∀ s x z, passageBlock (Vd.pass s) x z = (passageBlock (V.pass s) z x)ᵀ)
    {a b : σ} {pa : F.X a} {pb : F.X b} (fa : F.PointFlips a pa) (fb : F.PointFlips b pb) :
    Carrier.Hom ((F.lineCarrier a).tensor (F.lineCarrier b)) (V.tensor Vd) (pinCurryRaw V a b pa pb) := by
  intro s β w
  ext y ⟨l, r⟩
  have L : (passageBlock ((V.tensor Vd).pass s) β w * pinCurryRaw V a b pa pb) y (l, r) =
      (∑ h : F.X s, passageBlock (V.pass s) h w *
        (passageBlock (V.pass a) pa l * passageBlock (V.pass b) pb r) * passageBlock (V.pass s) h β) y.1 y.2 := by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.sum_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [kron_mul_vec_apply, hmate, Matrix.transpose_transpose]
    rfl
  rw [L, pinBlocks_sandwich V fa fb s β w l r, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pin_block_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The squared norm of the vector of the pin point `c`. -/
def pinNormSq (a b : σ) (pa : F.X a) (pb : F.X b) (c : F.X a × F.X b) : ℝ :=
  ∑ y : Y × Y, Complex.normSq (pinCurryRaw V a b pa pb y c)

/-- **The Gram matrix of the pin map is diagonal**, with the squared norms of the vectors of the pin points: the
reader blocks of one row are orthogonal projections. -/
theorem pinCurryRaw_gram (a b : σ) (pa : F.X a) (pb : F.X b) :
    (pinCurryRaw V a b pa pb)ᴴ * pinCurryRaw V a b pa pb =
      Matrix.diagonal fun c => (pinNormSq V a b pa pb c : ℂ) := by
  ext c c'
  by_cases hcc : c = c'
  · subst hcc
    rw [Matrix.diagonal_apply_eq, Matrix.mul_apply, pinNormSq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hcc]
    have tr : ((pinCurryRaw V a b pa pb)ᴴ * pinCurryRaw V a b pa pb) c c' =
        ((passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2)ᴴ *
          (passageBlock (V.pass a) pa c'.1 * passageBlock (V.pass b) pb c'.2)).trace := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, pinCurryRaw, Matrix.of_apply]
      exact Finset.sum_comm
    rw [tr, Matrix.conjTranspose_mul, ((V.magic a).hermitian pa c.1).eq, ((V.magic b).hermitian pb c.2).eq]
    have e1 : passageBlock (V.pass b) pb c.2 * passageBlock (V.pass a) pa c.1 *
        (passageBlock (V.pass a) pa c'.1 * passageBlock (V.pass b) pb c'.2) =
        passageBlock (V.pass b) pb c.2 * (passageBlock (V.pass a) pa c.1 * passageBlock (V.pass a) pa c'.1) *
          passageBlock (V.pass b) pb c'.2 := by
      simp only [Matrix.mul_assoc]
    rw [e1, (V.magic a).rowProduct pa c.1 c'.1]
    by_cases hl : c.1 = c'.1
    · rw [ite_eq_left hl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (V.magic b).rowProduct pb c'.2 c.2]
      have hr : c'.2 ≠ c.2 := fun h => hcc (Prod.ext hl h.symm)
      rw [ite_eq_right hr, Matrix.zero_mul, Matrix.trace_zero]
    · rw [ite_eq_right hl, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]

/-- **A diagonal matrix commuting with a matrix keeps commuting after any function of its entries.** -/
theorem diagonal_comp_comm {Z : Type} [Fintype Z] [DecidableEq Z] (g : Z → ℂ) (f : ℂ → ℂ) (M : Matrix Z Z ℂ)
    (h : Matrix.diagonal g * M = M * Matrix.diagonal g) :
    Matrix.diagonal (fun z => f (g z)) * M = M * Matrix.diagonal (fun z => f (g z)) := by
  ext i j
  have e := congrFun (congrFun h i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e ⊢
  by_cases hM : M i j = 0
  · rw [hM, mul_zero, zero_mul]
  · have hg : g i = g j := mul_right_cancel₀ hM (e.trans (mul_comm _ _))
    rw [hg, mul_comm]

/-- The normalizing scalars of the pin points: the inverse norms of their vectors. -/
def pinScale (a b : σ) (pa : F.X a) (pb : F.X b) (c : F.X a × F.X b) : ℂ :=
  ((Real.sqrt (pinNormSq V a b pa pb c))⁻¹ : ℝ)

/-- **The pin map normalized**: the vector of every pin point divided by its norm. -/
def pinCurry (a b : σ) (pa : F.X a) (pb : F.X b) : Matrix (Y × Y) (F.X a × F.X b) ℂ :=
  pinCurryRaw V a b pa pb * Matrix.diagonal (pinScale V a b pa pb)

/-- **The normalized pin map is natural** from `line a ⊗ line b` to `V ⊗ Vd`. -/
theorem pinCurry_hom (hmate : ∀ s x z, passageBlock (Vd.pass s) x z = (passageBlock (V.pass s) z x)ᵀ)
    {a b : σ} {pa : F.X a} {pb : F.X b} (fa : F.PointFlips a pa) (fb : F.PointFlips b pb) :
    Carrier.Hom ((F.lineCarrier a).tensor (F.lineCarrier b)) (V.tensor Vd) (pinCurry V a b pa pb) := by
  have h := pinCurryRaw_hom V Vd hmate fa fb
  have hG := h.comp h.adjoint
  rw [pinCurryRaw_gram] at hG
  have hD : Carrier.Hom ((F.lineCarrier a).tensor (F.lineCarrier b)) ((F.lineCarrier a).tensor (F.lineCarrier b))
      (Matrix.diagonal (pinScale V a b pa pb)) := by
    intro s x z
    have e := diagonal_comp_comm (fun c => (pinNormSq V a b pa pb c : ℂ))
      (fun u => ((Real.sqrt u.re)⁻¹ : ℝ)) _ (hG s x z).symm
    simp only [Complex.ofReal_re] at e
    exact e.symm
  exact hD.comp h

/-- The squared norm of a nonzero pin vector is positive. -/
theorem pinNormSq_pos {a b : σ} {pa : F.X a} {pb : F.X b} (c : F.X a × F.X b)
    (hc : passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2 ≠ 0) : 0 < pinNormSq V a b pa pb c := by
  obtain ⟨u, v, huv⟩ : ∃ u v, (passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2) u v ≠ 0 := by
    by_contra hh
    exact hc (Matrix.ext fun u v => not_not.mp fun h' => hh ⟨u, v, h'⟩)
  refine lt_of_lt_of_le (Complex.normSq_pos.mpr huv) ?_
  have e : Complex.normSq ((passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2) u v) =
      Complex.normSq (pinCurryRaw V a b pa pb (u, v) c) := by simp only [pinCurryRaw, Matrix.of_apply]
  rw [e]
  delta pinNormSq
  exact Finset.single_le_sum (f := fun y : Y × Y => Complex.normSq (pinCurryRaw V a b pa pb y c))
    (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ (u, v))

/-- **The normalized pin map is an isometry** when no pin vector vanishes. -/
theorem pinCurry_iso {a b : σ} {pa : F.X a} {pb : F.X b}
    (hne : ∀ c : F.X a × F.X b, passageBlock (V.pass a) pa c.1 * passageBlock (V.pass b) pb c.2 ≠ 0) :
    (pinCurry V a b pa pb)ᴴ * pinCurry V a b pa pb = 1 := by
  rw [pinCurry, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pinCurryRaw V a b pa pb)ᴴ,
    pinCurryRaw_gram, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext c
  simp only [pinScale, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, (inv_sqrt_scalars (pinNormSq_pos V c (hne c))).1,
    Complex.ofReal_one]

end SymPlGH.Evaluation.Frames.CodeFamily
