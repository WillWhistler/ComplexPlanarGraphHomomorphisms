module

public import SymPlGH.Hardness.Ordinary.Chart.SepWordAlgebra
public import SymPlGH.Hardness.Ordinary.Chart.SepTransport
public import SymPlGH.Hardness.Ordinary.Chart.SepRigid
public import SymPlGH.Hardness.Ordinary.ChartInterface
public import SymPlGH.Hardness.Ordinary.ScalarLines
public import SymPlGH.Util.SharedFacts

/-!
# The separation of the middle blocks

See Lemma 35.8. The looped word gadget
with families `N^{∘(k+1)}` on the last wire and `N^{∘(a+1)}` on the middle
edge (`N` the normalized selected pump) is an even actual binary. Normalized,
its class matrix tends to the identity (`ainf` is the limit of the pump
powers, and the word sum at `ainf` is `h^6 n^2` times the identity). The
invertible even class matrices lie on finitely many lines Corollary 31.5, so
the late members are scalar Lemma 35.7. Expanding `N^{∘(a+1)} = Σ_λ λ^{a+1}
[N = λ]` and applying the Vandermonde argument, every coefficient is scalar, hence so is the sum
of the coefficients, the word sum with the support indicator of `N` on the
middle edge; letting `k → ∞` the same holds with `ainf` on the last wire.
The trace comparison of `SepTrace` then gives `ColumnSeparation`
(`separation_of`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary Filter Topology
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- An `if` with a true condition takes its first branch. -/
theorem ite_t {α : Type} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a :=
  if_pos h

/-- An `if` with a false condition takes its second branch. -/
theorem ite_f {α : Type} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b :=
  if_neg h

namespace DiagonalHiddenLaw

variable (D : DiagonalHiddenLaw P L X)

/-- The normalized pump `N = X / scale`. -/
def npump (u v : Fin L.order) : ℂ := ((X u v / D.scale : ℝ) : ℂ)

/-- The Ising product of the pump on a block. -/
def ising (i : Fin D.h) (x y : Cube D.e) : ℝ := ∏ c, (if x c = y c then 1 else D.ρ i c)

/-- Every entry of the Ising factor is positive. -/
theorem ising_pos (i : Fin D.h) (x y : Cube D.e) : 0 < D.ising i x y :=
  Finset.prod_pos fun c _ => by split_ifs; exacts [one_pos, D.ρ_pos i c]

/-- The Ising factor has unit diagonal. -/
theorem ising_self (i : Fin D.h) (x : Cube D.e) : D.ising i x x = 1 := by
  simp [ising]

/-- Off the diagonal, every Ising entry of the chart is below one. -/
theorem ising_lt_one (i : Fin D.h) {x y : Cube D.e} (h : x ≠ y) : D.ising i x y < 1 := by
  obtain ⟨c0, hc0⟩ := Function.ne_iff.mp h
  unfold ising
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c0), ite_f hc0]
  have hle : ∏ c ∈ Finset.univ.erase c0, (if x c = y c then (1 : ℝ) else D.ρ i c) ≤ 1 :=
    Finset.prod_le_one₀ (fun c _ => by split_ifs; exacts [zero_le_one, (D.ρ_pos i c).le])
      (fun c _ => by split_ifs; exacts [le_rfl, (D.ρ_lt_one i c).le])
  have hpos : 0 ≤ ∏ c ∈ Finset.univ.erase c0, (if x c = y c then (1 : ℝ) else D.ρ i c) :=
    Finset.prod_nonneg fun c _ => by split_ifs; exacts [zero_le_one, (D.ρ_pos i c).le]
  nlinarith [D.ρ_lt_one i c0, D.ρ_pos i c0]

/-- The normalized pump is the Ising factor on equal outer and residual classes and zero otherwise. -/
theorem npump_eq (u v : Fin L.order) : D.npump u v =
    ((if (D.label u).1 = (D.label v).1 ∧ (D.label u).2.1 = (D.label v).2.1 then
      D.ising (D.label u).1 (D.label u).2.2.1 (D.label v).2.2.1 else 0 : ℝ) : ℂ) := by
  unfold npump ising
  rw [D.pump_form u v, mul_div_cancel_left₀ _ D.scale_pos.ne']

/-- The limit matrix is the indicator of equal outer, residual and cube coordinates. -/
theorem ainf_apply (u v : Fin L.order) : D.ainf u v =
    if ((D.label u).1, ((D.label u).2.1, (D.label u).2.2.1)) =
      ((D.label v).1, ((D.label v).2.1, (D.label v).2.2.1)) then 1 else 0 := rfl

/-- The entrywise powers of the normalized pump converge to the limit matrix. -/
theorem tendsto_npow (u v : Fin L.order) :
    Tendsto (fun k : ℕ => D.npump u v ^ (k + 1)) atTop (𝓝 (D.ainf u v)) := by
  rw [D.npump_eq, D.ainf_apply]
  by_cases h1 : (D.label u).1 = (D.label v).1 ∧ (D.label u).2.1 = (D.label v).2.1
  · rw [ite_t h1]
    by_cases hx : (D.label u).2.2.1 = (D.label v).2.2.1
    · rw [hx, D.ising_self, ite_t (by rw [h1.1, h1.2])]
      simp
    · rw [ite_f (fun h => hx (by simpa using congrArg (fun t => t.2.2) h))]
      have h0 := D.ising_pos (D.label u).1 (D.label u).2.2.1 (D.label v).2.2.1
      have hl := D.ising_lt_one (D.label u).1 hx
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one h0.le hl
      have t' := (Complex.continuous_ofReal.tendsto 0).comp t
      rw [Complex.ofReal_zero] at t'
      have t'' := (tendsto_add_atTop_iff_nat 1).mpr t'
      simpa [Function.comp_def, Complex.ofReal_pow] using t''
  · rw [ite_f h1, ite_f (fun h => h1 ⟨by simpa using congrArg Prod.fst h,
      by simpa using congrArg (fun t => t.2.1) h⟩)]
    simp

/-- The normalized pump powers. -/
def npow (k : ℕ) : Matrix (Fin L.order) (Fin L.order) ℂ := Matrix.of fun u v => D.npump u v ^ k

/-- The matrices of entrywise powers of the normalized pump converge to the limit matrix. -/
theorem tendsto_npow_mat : Tendsto (fun k : ℕ => D.npow (k + 1)) atTop (𝓝 D.ainf) :=
  tendsto_pi_nhds.2 fun u => tendsto_pi_nhds.2 fun v => D.tendsto_npow u v

/-- The middle family with all weights one is the limit matrix. -/
theorem mmat_one : D.mmat (fun _ => 1) = D.ainf := by
  ext u v
  simp only [mmat, HiddenLaw.mof, ainf, HiddenLaw.eind]
  by_cases h : (D.toLab u).1 = (D.toLab v).1
  · rw [ite_t h]
    by_cases h2 : (D.toLab u).2.1 = (D.toLab v).2.1
    · rw [h2, Matrix.one_apply_eq, ite_t (by rw [h])]
    · rw [Matrix.one_apply_ne h2, ite_f (show ¬ ((D.toLab u).1, (D.toLab u).2.1) =
        ((D.toLab v).1, (D.toLab v).2.1) from fun e => h2 (Prod.ext_iff.mp e).2)]
  · rw [ite_f h, ite_f (show ¬ ((D.toLab u).1, (D.toLab u).2.1) = ((D.toLab v).1, (D.toLab v).2.1)
      from fun e => h (Prod.ext_iff.mp e).1)]

/-- The class word of the limit matrix is the scalar `h ^ 6 (s 2 ^ e) ^ 2` on the diagonal. -/
theorem classWord_Ainf (c c' : Fin L.order) :
    classWord L.core D.ainf D.ainf c c' =
      if c = c' then (D.h : ℂ) ^ 6 * ((D.s * 2 ^ D.e : ℕ) : ℂ) ^ 2 else 0 := by
  rw [show classWord L.core D.ainf D.ainf c c' = classWord L.core D.ainf (D.mmat fun _ => 1) c c'
    by rw [D.mmat_one], D.classWord_transport, D.wordSum_one]
  by_cases hcc : c = c'
  · simp [hcc]
  · simp [hcc, D.toLab.injective.ne hcc]

/-- The values of the normalized pump. -/
def vals : Finset ℂ :=
  (Finset.univ.image fun p : Fin L.order × Fin L.order => D.npump p.1 p.2).filter (· ≠ 0)

/-- The indicator of the value `λ` of the normalized pump. -/
def ind (lam : ℂ) : Matrix (Fin L.order) (Fin L.order) ℂ :=
  Matrix.of fun u v => if D.npump u v = lam then 1 else 0

/-- Every nonzero normalized pump entry is one of its values. -/
theorem mem_vals {u v : Fin L.order} (h : D.npump u v ≠ 0) : D.npump u v ∈ D.vals := by
  simp only [vals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨(u, v), rfl⟩, h⟩

/-- The `(a + 1)`-st entrywise power of the normalized pump is the sum over its values of their
    powers times their indicators. -/
theorem npow_expand (a : ℕ) : D.npow (a + 1) = ∑ lam ∈ D.vals, lam ^ (a + 1) • D.ind lam := by
  ext u v
  simp only [npow, ind, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have e : ∀ lam ∈ D.vals, (if D.npump u v = lam then lam ^ (a + 1) else 0) =
      if D.npump u v = lam then D.npump u v ^ (a + 1) else 0 := fun lam _ => by
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  by_cases h : D.npump u v = 0
  · rw [h, ite_f (by simp [vals])]; simp
  · rw [ite_t (D.mem_vals h)]

/-- The sum of the value indicators is the middle family of the support indicator. -/
theorem supp_expand : ∑ lam ∈ D.vals, (1 : ℂ) • D.ind lam = D.mmat D.supp := by
  ext u v
  simp only [ind, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
  rw [Finset.sum_ite_eq]
  have hs : D.mmat D.supp u v =
      if (D.label u).1 = (D.label v).1 ∧ (D.label u).2.1 = (D.label v).2.1 then 1 else 0 := by
    simp only [mmat, HiddenLaw.mof, HiddenLaw.supp]
    by_cases h1 : (D.label u).1 = (D.label v).1
    · by_cases h2 : (D.label u).2.1 = (D.label v).2.1
      · simp [toLab, h1, h2]
      · simp [toLab, h1, h2]
    · simp [toLab, h1]
  rw [hs]
  by_cases h : (D.label u).1 = (D.label v).1 ∧ (D.label u).2.1 = (D.label v).2.1
  · have hne : D.npump u v ≠ 0 := by
      rw [D.npump_eq, ite_t h]
      exact Complex.ofReal_ne_zero.mpr (D.ising_pos _ _ _).ne'
    rw [ite_t h, ite_t (D.mem_vals hne)]
  · have he : D.npump u v = 0 := by rw [D.npump_eq, ite_f h]; simp
    rw [ite_f h, ite_f (by simp [vals, he])]

/-- **The Vandermonde argument on the middle family**: if the word sums with the families
`N^{∘(a+1)}` on the middle edge are scalar at an entry for all large `a`, so
is the word sum with the support indicator of `N`. -/
theorem scalar_supp (A : Matrix (Fin L.order) (Fin L.order) ℂ) (u v w0 : Fin L.order) (K0 : ℕ)
    (h : ∀ a, K0 ≤ a → classWord L.core A (D.npow (a + 1)) u v =
      if u = v then classWord L.core A (D.npow (a + 1)) w0 w0 else 0) :
    classWord L.core A (D.mmat D.supp) u v =
      if u = v then classWord L.core A (D.mmat D.supp) w0 w0 else 0 := by
  have hsupp : ∀ x y, classWord L.core A (D.mmat D.supp) x y =
      ∑ lam ∈ D.vals, classWord L.core A (D.ind lam) x y := fun x y => by
    rw [← D.supp_expand, classWord_sum]; simp only [one_mul]
  have hexp : ∀ a x y, classWord L.core A (D.npow (a + 1)) x y =
      ∑ lam ∈ D.vals, classWord L.core A (D.ind lam) x y * lam ^ (a + 1) := fun a x y => by
    rw [D.npow_expand, classWord_sum]
    exact Finset.sum_congr rfl fun lam _ => mul_comm _ _
  have hnz : ∀ lam ∈ D.vals, lam ≠ 0 := fun lam hlam => (Finset.mem_filter.mp hlam).2
  by_cases huv : u = v
  · subst huv
    rw [ite_t rfl, hsupp, hsupp, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (coeff_eq_zero_of_eventually D.vals hnz _ (K0 + 1) fun n hn => ?_)
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    have ha := h a (by omega)
    rw [ite_t rfl, hexp, hexp, ← sub_eq_zero, ← Finset.sum_sub_distrib] at ha
    rw [← ha]
    exact Finset.sum_congr rfl fun lam _ => by ring
  · rw [ite_f huv, hsupp]
    refine Finset.sum_eq_zero (coeff_eq_zero_of_eventually D.vals hnz _ (K0 + 1) fun n hn => ?_)
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    have ha := h a (by omega)
    rw [ite_f huv, hexp] at ha
    exact ha

set_option maxHeartbeats 1000000 in
/-- The class words of the normalized pump powers against the support converge to that of the limit
    matrix. -/
theorem tendsto_supp (x y : Fin L.order) :
    Tendsto (fun k : ℕ => classWord L.core (D.npow (k + 1)) (D.mmat D.supp) x y) atTop
      (𝓝 (classWord L.core D.ainf (D.mmat D.supp) x y)) := by
  have hc := (continuous_classWord L.core x y).tendsto (D.ainf, D.mmat D.supp)
  have hp : Tendsto (fun k : ℕ => (D.npow (k + 1), D.mmat D.supp)) atTop
      (𝓝 (D.ainf, D.mmat D.supp)) :=
    D.tendsto_npow_mat.prodMk_nhds tendsto_const_nhds
  have := hc.comp hp
  simpa only [Function.comp_def] using this

/-- The limit `k → ∞` of the support coefficients. -/
theorem scalar_limit (w0 : Fin L.order) (K0 : ℕ)
    (hsupp : ∀ k, K0 ≤ k → ∀ u v, classWord L.core (D.npow (k + 1)) (D.mmat D.supp) u v =
      if u = v then classWord L.core (D.npow (k + 1)) (D.mmat D.supp) w0 w0 else 0)
    (u v : Fin L.order) :
    classWord L.core D.ainf (D.mmat D.supp) u v =
      if u = v then classWord L.core D.ainf (D.mmat D.supp) w0 w0 else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [ite_t rfl]
    refine tendsto_nhds_unique (D.tendsto_supp u u) ((D.tendsto_supp w0 w0).congr' ?_)
    filter_upwards [eventually_ge_atTop K0] with k hk
    rw [hsupp k hk u u, ite_t rfl]
  · rw [ite_f huv]
    refine tendsto_nhds_unique (D.tendsto_supp u v) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop K0] with k hk
    rw [hsupp k hk u v, ite_f huv]

end DiagonalHiddenLaw

/-- **(Lemma 35.8)**: at a nonhard lift with normalized diagonal and the
selected pump, the middle blocks of a diagonal hidden law are separated. The
nonhardness enters through `BinaryTorsion P` Lemma 31.4, which places
the invertible even class matrices on finitely many lines. -/
theorem separation_of (D : DiagonalHiddenLaw P L X) (hdiag : ∀ a, L.core a a = 1)
    (hX : IsExtremalPump P L X) (tors : BinaryTorsion P) : ColumnSeparation D := by
  obtain ⟨T, hT, c0, hc0, hres⟩ := hX.1.2
  set emb := P.field.complexEmbedding
  set t : ℂ := c0 * (D.scale : ℂ)
  have hs : (D.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.scale_pos.ne'
  have ht : t ≠ 0 := mul_ne_zero hc0 hs
  have hY : ∀ x y, emb (T x y) =
      (Matrix.of fun u v => t * D.npump u v) (L.rowClass x) (L.rowClass y) := by
    intro x y
    rw [eq_res_of_even hT.2.1 hT.2.2 x y]
    have := congrFun (congrFun hres (L.rowClass x)) (L.rowClass y)
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this]
    simp only [Matrix.of_apply, t, DiagonalHiddenLaw.npump, Complex.ofReal_div]
    field_simp
    rfl
  obtain ⟨κ, hκ0, hκ⟩ := res_loopedWord_image hdiag hY
  have himg : ∀ (k a : ℕ) (c c' : Fin L.order), emb (res P L (loopedWord P L T k a) c c') =
      κ * ((t ^ (k + 1)) ^ 2 * t ^ (a + 1)) *
        classWord L.core (D.npow (k + 1)) (D.npow (a + 1)) c c' := by
    intro k a c c'
    rw [hκ]
    have e : ∀ j : ℕ, (Matrix.of fun c d => (Matrix.of fun u v => t * D.npump u v) c d ^ j) =
        Matrix.of fun u v => t ^ j * D.npow j u v := by
      intro j; ext u v; simp [DiagonalHiddenLaw.npow, mul_pow]
    rw [e, e, classWord_smul]
    ring
  set Nn : ℂ := (D.h : ℂ) ^ 6 * ((D.s * 2 ^ D.e : ℕ) : ℂ) ^ 2
  have hNn : Nn ≠ 0 := by
    have hh : (D.h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.two_le_h; omega)
    have hn : ((D.s * 2 ^ D.e : ℕ) : ℂ) ≠ 0 := by
      have := D.s_pos; exact_mod_cast (by positivity : (0 : ℕ) < D.s * 2 ^ D.e).ne'
    exact mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ hn)
  set W : ℕ × ℕ → Matrix (Fin L.order) (Fin L.order) ℂ :=
    fun p => Matrix.of fun c c' => classWord L.core (D.npow (p.1 + 1)) (D.npow (p.2 + 1)) c c'
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_fst
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_snd
  have hWlim : Tendsto W atTop (𝓝 (Nn • (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) := by
    refine tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun c' => ?_
    have := ((continuous_classWord L.core c c').tendsto (D.ainf, D.ainf)).comp
      ((D.tendsto_npow_mat.comp hfst).prodMk_nhds (D.tendsto_npow_mat.comp hsnd))
    have hv : (Nn • (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) c c' =
        classWord L.core D.ainf D.ainf c c' := by
      rw [D.classWord_Ainf]
      by_cases hcc : c = c'
      · simp [hcc, Nn]
      · simp [hcc, Matrix.one_apply_ne hcc]
    rw [hv]
    exact this
  -- rigidity: late members are scalar
  obtain ⟨F, hF⟩ := (ordinary_item_two hdiag tors).2.1
  have hev := eventually_scalar_of_lines emb F (l := atTop)
    (fun p : ℕ × ℕ => res P L (loopedWord P L T p.1 p.2))
    (fun p hu => hF _ ⟨_, loopedWord_mem_lib hdiag hT hY p.1 p.2, 1, (one_smul _ _).symm⟩ hu)
    (fun p => (κ * ((t ^ (p.1 + 1)) ^ 2 * t ^ (p.2 + 1)) * Nn)⁻¹) (by
      have e : ∀ p : ℕ × ℕ, (κ * ((t ^ (p.1 + 1)) ^ 2 * t ^ (p.2 + 1)) * Nn)⁻¹ •
          (res P L (loopedWord P L T p.1 p.2)).map emb = Nn⁻¹ • W p := by
        intro p
        ext c c'
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, himg, W, Matrix.of_apply]
        have : κ * ((t ^ (p.1 + 1)) ^ 2 * t ^ (p.2 + 1)) ≠ 0 :=
          mul_ne_zero hκ0 (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht)) (pow_ne_zero _ ht))
        field_simp
      simp_rw [e]
      have := hWlim.const_smul Nn⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hNn, one_smul] at this)
  -- entrywise scalar form
  set w0 : Fin L.order := ⟨0, L.order_pos⟩
  have hscal : ∀ᶠ p in (atTop : Filter (ℕ × ℕ)), ∀ u v,
      W p u v = if u = v then W p w0 w0 else 0 := by
    filter_upwards [hev] with p ⟨c, hc⟩
    intro u v
    have hk : κ * ((t ^ (p.1 + 1)) ^ 2 * t ^ (p.2 + 1)) ≠ 0 :=
      mul_ne_zero hκ0 (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht)) (pow_ne_zero _ ht))
    have e : ∀ x y, W p x y = (κ * ((t ^ (p.1 + 1)) ^ 2 * t ^ (p.2 + 1)))⁻¹ *
        emb (res P L (loopedWord P L T p.1 p.2) x y) := by
      intro x y; rw [himg]; simp only [W, Matrix.of_apply]; field_simp
    rw [e, e]
    have h1 := congrFun (congrFun hc u) v
    have h2 := congrFun (congrFun hc w0) w0
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h1 h2
    rw [h1, h2]
    by_cases huv : u = v
    · simp [huv]
    · simp [huv]
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop_prod_self'.mp hscal
  -- the support coefficient is scalar for every late `k`
  have hsupp : ∀ k, K0 ≤ k → ∀ u v,
      classWord L.core (D.npow (k + 1)) (D.mmat D.supp) u v =
        if u = v then classWord L.core (D.npow (k + 1)) (D.mmat D.supp) w0 w0 else 0 := by
    intro k hk u v
    refine D.scalar_supp _ u v w0 K0 fun a ha => ?_
    have := hK0 k hk a ha u v
    simpa only [W, Matrix.of_apply] using this
  have hlimS := D.scalar_limit w0 K0 hsupp
  -- transport to the labels and conclude
  refine D.columnSeparation_of_scalar (classWord L.core D.ainf (D.mmat D.supp) w0 w0) fun x y => ?_
  have := hlimS (D.toLab.symm x) (D.toLab.symm y)
  rw [D.classWord_transport, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  rw [this]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, D.toLab.symm.injective.ne hxy]

end SymPlGH.Hardness.Ordinary.Chart
