module

public import SymPlGH.FiniteType.TraceGap
public import SymPlGH.FiniteType.ReturnExtractSheet
public import Mathlib.FieldTheory.Relrank

/-!
# The trace test on a family of tables

The trace test of Section 26, mode independent. Let `Ex` be a set of tables
over a field `K` with a complex embedding `ι`.

* `SerialClosed`: closure under serial joins `s t` up to complex scalars
  ("`𝒜` admits positive serial powers by neutral joins").
* `DiagClosed`: every row cap `x ↦ ∑_y s(x,y)` and every column cap of a
  table of `Ex`, attached at an end of the class equality, is realized:
  the matrix `u(x) [cl x = cl x']` ("every actual neutral unary `u` gives
  `diag(u)` up to scale by attaching it at an end of the class equality
  formed by `h` reset paths").
* `eigenRatiosTorsion_of_finiteRays`: with finitely many rays, two serial
  powers of a table are proportional, so its nonzero eigenvalues have
  torsion ratios.
* `pow_torsionExp_eq_of_eigenRatiosTorsion`: for a table with entries in a
  field `F` of degree at most `b`, constant on the classes of a map to a
  set of `q` classes, two nonzero eigenvalues lie in an extension of `F`
  of degree at most `q²`, so a torsion ratio has order dividing
  `T(q² b)`.
* `exactFlat_of_eigenRatiosTorsion`: the spectral condition makes every
  table of `Ex` flat. The caps are flat since the class indicator is an
  eigenvector of `u(x)[cl x = cl x']`; then Section 26 gives a pump
  among the candidates of a nonflat table, and a pump has two distinct
  positive eigenvalues whose ratio is not torsion.
* `eigenRatiosTorsion_iff_traceGap`: the spectral condition on `Ex` holds
  exactly when `L₁(A^m) = 0` on `Ex`, `m = T(q² b)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH Polynomial SymPlGH.Decision.Arithmetic
open scoped ComplexConjugate BigOperators Matrix

section Eigen

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem pow_mulVec_of_mulVec_eq {K : Type*} [Field K] {A : Matrix C C K} {v : C → K} {a : K}
    (hv : A *ᵥ v = a • v) (k : ℕ) : (A ^ k) *ᵥ v = a ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]

/-- **Two proportional powers give the spectral condition** (Section 26): if
`A^{p'} = d A^p` with `p < p'`, every nonzero root `a` satisfies
`a^{p'-p} = d` on an eigenvector. -/
theorem eigenRatiosTorsion_of_pow_eq_smul {A : Matrix C C ℂ} {p p' : ℕ} (hlt : p < p') {d : ℂ}
    (h : A ^ p' = d • A ^ p) : EigenRatiosTorsion A := by
  have key : ∀ a ∈ A.charpoly.roots, a ≠ 0 → a ^ (p' - p) = d := by
    intro a ha ha0
    obtain ⟨v, hv0, hv⟩ := (mem_roots_charpoly_iff A a).mp ha
    have e := congrArg (· *ᵥ v) h
    simp only [Matrix.smul_mulVec, pow_mulVec_of_mulVec_eq hv] at e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have ei := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ei hi
    have hp : a ^ p' = d * a ^ p := mul_right_cancel₀ hi (by rw [ei, mul_assoc])
    rw [show p' = (p' - p) + p by omega, pow_add] at hp
    exact mul_right_cancel₀ (pow_ne_zero p ha0) hp
  intro a ha b hb ha0 hb0
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p' - p, by omega, ?_⟩
  have hd : d ≠ 0 := by rw [← key a ha ha0]; exact pow_ne_zero _ ha0
  rw [div_pow, key a ha ha0, key b hb hb0, div_self hd]

theorem eigenRatiosTorsion_zero : EigenRatiosTorsion (0 : Matrix C C ℂ) := by
  intro a ha b _ ha0 _
  obtain ⟨v, hv0, hv⟩ := (mem_roots_charpoly_iff _ a).mp ha
  rw [Matrix.zero_mulVec] at hv
  rcases smul_eq_zero.mp hv.symm with h | h
  · exact absurd h ha0
  · exact absurd h hv0

/-- **A pump is never spectrally torsion**: its two distinct positive
eigenvalues are roots of the characteristic polynomial of its complex
image, and a positive real of finite order is one. -/
theorem not_isPump_of_eigenRatiosTorsion {P : Matrix C C ℝ}
    (spec : EigenRatiosTorsion (P.map (↑))) : ¬ IsPump P := by
  rintro ⟨-, psd, i, j, hi, hj, hne⟩
  have hroot : ∀ k, ((psd.isHermitian.eigenvalues k : ℝ) : ℂ) ∈ (P.map (↑)).charpoly.roots := by
    intro k
    rw [mem_roots (Matrix.charpoly_monic _).ne_zero]
    have h1 : P.charpoly.IsRoot (psd.isHermitian.eigenvalues k) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp (psd.isHermitian.eigenvalues_mem_spectrum_real k)
    have e : P.map (↑) = P.map Complex.ofRealHom := rfl
    rw [e, Matrix.charpoly_map]
    exact Polynomial.IsRoot.map (f := Complex.ofRealHom) h1
  have htor := spec _ (hroot i) _ (hroot j) (by exact_mod_cast hi.ne') (by exact_mod_cast hj.ne')
  obtain ⟨n, hn, hpow⟩ := htor.exists_pow_eq_one
  have hreal : (psd.isHermitian.eigenvalues i / psd.isHermitian.eigenvalues j) ^ n = 1 := by
    exact_mod_cast hpow
  have hone := (pow_eq_one_iff_of_nonneg (div_nonneg hi.le hj.le) hn.ne').mp hreal
  exact hne ((div_eq_one_iff_eq hj.ne').mp hone)

/-- The class indicator of `z` is an eigenvector of `u(x)[cl x = cl x']`
with eigenvalue `|class z| · u(z)`, for `u` constant on classes. -/
theorem card_mul_mem_roots_diag {κ : Type*} [DecidableEq κ] (cl : C → κ) (u : C → ℂ)
    (twin : ∀ x x', cl x = cl x' → u x = u x') (z : C) :
    ((Finset.univ.filter fun w => cl w = cl z).card * u z : ℂ) ∈
      (Matrix.of fun x x' => if cl x = cl x' then u x else 0).charpoly.roots := by
  refine (mem_roots_charpoly_iff _ _).mpr ⟨fun w => if cl w = cl z then 1 else 0, ?_, ?_⟩
  · intro h0
    have := congrFun h0 z
    simp at this
  · ext w
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hw : cl w = cl z
    · have e : ∀ w', (if cl w = cl w' then u w else 0) * (if cl w' = cl z then (1 : ℂ) else 0) =
          if cl w' = cl z then u z else 0 := by
        intro w'
        by_cases hw' : cl w' = cl z
        · rw [ite_eq_left (hw.trans hw'.symm), ite_eq_left hw', ite_eq_left hw', mul_one,
            twin w z hw]
        · rw [ite_eq_right hw', ite_eq_right hw', mul_zero]
      rw [Finset.sum_congr rfl fun w' _ => e w', ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, ite_eq_left hw, mul_one]
    · have e : ∀ w', (if cl w = cl w' then u w else 0) * (if cl w' = cl z then (1 : ℂ) else 0) = 0 := by
        intro w'
        by_cases hw' : cl w' = cl z
        · rw [ite_eq_right (fun h => hw (h.trans hw')), zero_mul]
        · rw [ite_eq_right hw', mul_zero]
      rw [Finset.sum_congr rfl fun w' _ => e w', Finset.sum_const_zero, ite_eq_right hw, mul_zero]

/-- **The caps are flat under the spectral condition** (Section 26): for `u`
constant on classes of equal size, torsion ratios of the nonzero
eigenvalues of `u(x)[cl x = cl x']` give torsion ratios of `u`. -/
theorem hasTorsionRatios_of_diag {κ : Type*} [DecidableEq κ] (cl : C → κ) (u : C → ℂ)
    (twin : ∀ x x', cl x = cl x' → u x = u x')
    (size : ∀ a b : κ, (Finset.univ.filter fun x => cl x = a).card =
      (Finset.univ.filter fun x => cl x = b).card)
    (spec : EigenRatiosTorsion (Matrix.of fun x x' => if cl x = cl x' then u x else 0)) :
    HasTorsionRatios u := by
  intro x y hx hy
  have hcard : ∀ z, ((Finset.univ.filter fun w => cl w = cl z).card : ℂ) ≠ 0 := fun z =>
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have h := spec _ (card_mul_mem_roots_diag cl u twin x) _ (card_mul_mem_roots_diag cl u twin y)
    (mul_ne_zero (hcard x) hx) (mul_ne_zero (hcard y) hy)
  rwa [size (cl x) (cl y), mul_div_mul_left _ _ (hcard y)] at h

end Eigen

section Family

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K] (ι : K →+* ℂ)
  (Ex : Set (Matrix C C K))

/-- **Closure under serial joins** (Section 26): the product of two tables of `Ex` is
realized by `Ex` up to a complex scalar. -/
def SerialClosed : Prop :=
  ∀ s ∈ Ex, ∀ t ∈ Ex, RealizedBy ι Ex (s.map ι * t.map ι)

/-- **The caps attached at the class equality** (Section 26): for every table of
`Ex`, the row cap and the column cap, each times the class equality
`[cl x = cl x']`, are realized by `Ex` up to complex scalars. -/
def DiagClosed {κ : Type*} [DecidableEq κ] (cl : C → κ) : Prop :=
  ∀ s ∈ Ex, RealizedBy ι Ex (Matrix.of fun x x' => if cl x = cl x' then ι (∑ y, s x y) else 0) ∧
    RealizedBy ι Ex (Matrix.of fun y y' => if cl y = cl y' then ι (∑ x, s x y) else 0)

variable {ι Ex}

/-- The spectral condition holds for every array realized by `Ex` when it
holds on `Ex`. -/
theorem EigenRatiosTorsion.of_realizedBy {T : Matrix C C ℂ} (hT : RealizedBy ι Ex T)
    (spec : ∀ t ∈ Ex, EigenRatiosTorsion (t.map ι)) : EigenRatiosTorsion T := by
  obtain ⟨t, ht, c, rfl⟩ := hT
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact eigenRatiosTorsion_zero
  · exact (spec t ht).smul hc

/-- Positive serial powers are realized. -/
theorem realizedBy_pow (hS : SerialClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex) :
    ∀ r : ℕ, RealizedBy ι Ex ((t.map ι) ^ (r + 1))
  | 0 => ⟨t, ht, 1, by rw [zero_add, pow_one, one_smul]⟩
  | r + 1 => by
    obtain ⟨s, hs, c, hc⟩ := realizedBy_pow hS ht r
    obtain ⟨s', hs', c', hc'⟩ := hS s hs t ht
    refine ⟨s', hs', c * c', ?_⟩
    rw [pow_succ, hc, Matrix.smul_mul, hc', smul_smul]

/-- **FRT gives the spectral condition** (Section 26): if the tables of a family
closed under serial joins have finitely many rays as two-mark tensors,
every table has torsion ratios of its nonzero eigenvalues. -/
theorem eigenRatiosTorsion_of_finiteRays (hS : SerialClosed ι Ex)
    (fin : (projectiveRay K ''
      ((fun t : Matrix C C K => fun x : Fin 2 → C => t (x 0) (x 1)) '' Ex)).Finite)
    {t : Matrix C C K} (ht : t ∈ Ex) : EigenRatiosTorsion (t.map ι) := by
  classical
  set τ : Matrix C C K → (Fin 2 → C) → K := fun t x => t (x 0) (x 1) with hτ
  have hτinj : ∀ s s' : Matrix C C K, τ s = τ s' → s = s' := by
    intro s s' h
    ext x y
    exact congrFun h ![x, y]
  choose s hs c hc using fun r : ℕ => realizedBy_pow hS ht r
  have : Finite (projectiveRay K '' (τ '' Ex)) := fin.to_subtype
  let g : ℕ → projectiveRay K '' (τ '' Ex) :=
    fun r => ⟨projectiveRay K (τ (s r)), ⟨_, ⟨s r, hs r, rfl⟩, rfl⟩⟩
  obtain ⟨n, n', hnn', heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have proportional : ∀ n n', n < n' → projectiveRay K (τ (s n)) = projectiveRay K (τ (s n')) →
      EigenRatiosTorsion (t.map ι) := by
    intro n n' hlt hray
    by_cases hz : (t.map ι) ^ (n + 1) = 0
    · apply eigenRatiosTorsion_of_pow_eq_smul (p := n + 1) (p' := n' + 1) (by omega) (d := 1)
      rw [one_smul, hz, show n' + 1 = (n' - n) + (n + 1) by omega, pow_add, hz, mul_zero]
    · have hcn : c n ≠ 0 := fun h0 => hz (by rw [hc n, h0, zero_smul])
      obtain ⟨u, hu⟩ := (projectiveRay_eq_iff K _ _).mp hray
      have hs' : s n' = (u : K) • s n := by
        apply hτinj
        rw [← hu]
        rfl
      apply eigenRatiosTorsion_of_pow_eq_smul (p := n + 1) (p' := n' + 1) (by omega)
        (d := c n' * ι u * (c n)⁻¹)
      rw [hc n', hc n, hs']
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      field_simp
  rcases lt_or_gt_of_ne hnn' with h | h
  · exact proportional n n' h (congrArg Subtype.val heq)
  · exact proportional n' n h (congrArg Subtype.val heq).symm

omit [Fintype C] [DecidableEq C] in
theorem hasTorsionRatios_of_comp_map {I : Type*} {f : I → K}
    (h : HasTorsionRatios fun i => ι (f i)) : HasTorsionRatios f := by
  intro a b ha hb
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (h a b ((map_ne_zero ι).mpr ha) ((map_ne_zero ι).mpr hb))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ι.injective ?_⟩
  rw [map_pow, map_div₀, hpow, map_one]

omit [Fintype C] [DecidableEq C] [Field K] in
theorem hasTorsionRatios_const_mul {I : Type*} {u : I → ℂ} (h : HasTorsionRatios u) (c : ℂ) :
    HasTorsionRatios fun i => c * u i := by
  intro a b ha hb
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  have := h a b (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)
  rwa [mul_div_mul_left _ _ hc]

/-- **The unary tests of Section 26 from the spectral condition**: the
row and column sums of all positive entrywise powers of the tables of
`Ex` have torsion ratios. -/
theorem rowColTest_of_eigenRatiosTorsion {κ : Type*} [Fintype κ] [DecidableEq κ] (cl : C → κ)
    (hD : DiagClosed ι Ex cl) (hP : PowClosed ι Ex)
    (twin : ∀ t ∈ Ex, ∀ x x' y y', cl x = cl x' → cl y = cl y' → ι (t x y) = ι (t x' y'))
    (size : ∀ a b : κ, Fintype.card {x // cl x = a} = Fintype.card {x // cl x = b})
    (spec : ∀ t ∈ Ex, EigenRatiosTorsion (t.map ι)) : RowColTest Ex := by
  have size' : ∀ a b : κ, (Finset.univ.filter fun x => cl x = a).card =
      (Finset.univ.filter fun x => cl x = b).card := by
    intro a b
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact size a b
  intro t ht k hk
  obtain ⟨s, hs, c, hc⟩ := hP t ht k hk
  have hent : ∀ x y, ι (t x y) ^ k = c * ι (s x y) := fun x y => by
    have := congrFun (congrFun hc x) y
    simpa only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using this
  obtain ⟨hrow, hcol⟩ := hD s hs
  have trow : ∀ x x', cl x = cl x' → ι (∑ y, s x y) = ι (∑ y, s x' y) := by
    intro x x' hx
    simp only [map_sum]
    exact Finset.sum_congr rfl fun y _ => twin s hs x x' y y hx rfl
  have tcol : ∀ y y', cl y = cl y' → ι (∑ x, s x y) = ι (∑ x, s x y') := by
    intro y y' hy
    simp only [map_sum]
    exact Finset.sum_congr rfl fun x _ => twin s hs x x y y' rfl hy
  have urow := hasTorsionRatios_of_diag cl (fun x => ι (∑ y, s x y)) trow size'
    (EigenRatiosTorsion.of_realizedBy hrow spec)
  have ucol := hasTorsionRatios_of_diag cl (fun y => ι (∑ x, s x y)) tcol size'
    (EigenRatiosTorsion.of_realizedBy hcol spec)
  constructor
  · apply hasTorsionRatios_of_comp_map (ι := ι)
    have e : (fun x => ι (∑ y, t x y ^ k)) = fun x => c * ι (∑ y, s x y) := by
      funext x
      simp only [map_sum, map_pow, hent, Finset.mul_sum]
    rw [e]
    exact hasTorsionRatios_const_mul urow c
  · apply hasTorsionRatios_of_comp_map (ι := ι)
    have e : (fun y => ι (∑ x, t x y ^ k)) = fun y => c * ι (∑ x, s x y) := by
      funext y
      simp only [map_sum, map_pow, hent, Finset.mul_sum]
    rw [e]
    exact hasTorsionRatios_const_mul ucol c

/-- **The spectral condition makes the family flat** (Section 26): under closure under positive entrywise powers, the
complex Gram, `t ↦ t ∘ t̄` and the caps at the class equality, for tables constant on classes of equal size, the
spectral condition on `Ex` makes every table of `Ex` flat. A nonflat table would give a candidate `P_k` of
Section 26 that is a pump realized by `Ex`, with two distinct positive
eigenvalues; their ratio would be positive torsion. -/
theorem exactFlat_of_eigenRatiosTorsion {κ : Type*} [Fintype κ] [DecidableEq κ] (cl : C → κ)
    (hD : DiagClosed ι Ex cl) (hP : PowClosed ι Ex) (hG : ConjGramClosed ι Ex)
    (hS : SchurClosed ι Ex)
    (twin : ∀ t ∈ Ex, ∀ x x' y y', cl x = cl x' → cl y = cl y' → ι (t x y) = ι (t x' y'))
    (size : ∀ a b : κ, Fintype.card {x // cl x = a} = Fintype.card {x // cl x = b})
    (spec : ∀ t ∈ Ex, EigenRatiosTorsion (t.map ι)) :
    ∀ t ∈ Ex, HasTorsionRatios (fun p : C × C => t p.1 p.2) := by
  have hU := rowColTest_of_eigenRatiosTorsion cl hD hP twin size spec
  intro t ht
  by_contra bad
  obtain ⟨k, -, -, hpump, hreal, -⟩ := pumpCandidate_of_nonflat cl hU hP hG hS ht (twin t ht) bad
  exact not_isPump_of_eigenRatiosTorsion (EigenRatiosTorsion.of_realizedBy hreal spec) hpump

end Family

section Degree

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **Class reduction** (Section 26). Let `A` have entries in `F`
and be constant on the classes of `cl : C → κ` in both indices. Every
nonzero root `a` of its characteristic polynomial is a root of the
characteristic polynomial of the `κ × κ` matrix `M` over `F` with entries
`|α| · A(x, y)`, `x ∈ α`, `y ∈ β`: for an eigenvector `v`, the class sums
`w_α = ∑_{x ∈ α} v_x` satisfy `M w = a w`, and `w ≠ 0` since
`a w_{cl x} = |cl x| (A v)_x`. -/
theorem exists_classMatrix_aeval (F : IntermediateField ℚ ℂ) {A : Matrix C C ℂ}
    (hF : ∀ x y, A x y ∈ F) {κ : Type*} [Fintype κ] [DecidableEq κ] (cl : C → κ)
    (twin : ∀ x x' y y', cl x = cl x' → cl y = cl y' → A x y = A x' y') :
    ∃ M : Matrix κ κ F, ∀ a ∈ A.charpoly.roots, a ≠ 0 → aeval a M.charpoly = 0 := by
  classical
  let cnt : κ → ℕ := fun α => (Finset.univ.filter fun x => cl x = α).card
  let rep : κ → κ → F := fun α β =>
    if h : (∃ x, cl x = α) ∧ (∃ y, cl y = β) then ⟨A h.1.choose h.2.choose, hF _ _⟩ else 0
  have hrep : ∀ x y, ((rep (cl x) (cl y) : F) : ℂ) = A x y := by
    intro x y
    have h : (∃ x', cl x' = cl x) ∧ (∃ y', cl y' = cl y) := ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    simp only [rep, dite_eq_left h]
    exact twin _ _ _ _ h.1.choose_spec h.2.choose_spec
  let M : Matrix κ κ F := Matrix.of fun α β => (cnt α : F) * rep α β
  refine ⟨M, fun a ha ha0 => ?_⟩
  obtain ⟨v, hv0, hv⟩ := (mem_roots_charpoly_iff A a).mp ha
  have hAv : ∀ x x', cl x = cl x' → (A *ᵥ v) x = (A *ᵥ v) x' := by
    intro x x' hxx'
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ => by rw [twin x x' y y hxx' rfl]
  let w : κ → ℂ := fun α => ∑ x, if cl x = α then v x else 0
  have hrhs : ∀ x₀, a * w (cl x₀) = (cnt (cl x₀) : ℂ) * (A *ᵥ v) x₀ := by
    intro x₀
    have e : ∀ x, a * (if cl x = cl x₀ then v x else 0) =
        if cl x = cl x₀ then (A *ᵥ v) x₀ else 0 := by
      intro x
      by_cases hx : cl x = cl x₀
      · rw [ite_eq_left hx, ite_eq_left hx, ← hAv x x₀ hx, hv]
        rfl
      · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hMw : (M.map (algebraMap F ℂ)) *ᵥ w = a • w := by
    ext α
    by_cases hα : ∃ x₀, cl x₀ = α
    · obtain ⟨x₀, rfl⟩ := hα
      rw [Pi.smul_apply, smul_eq_mul, hrhs x₀]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, Matrix.of_apply, w,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, map_natCast, IntermediateField.algebraMap_apply, hrep x₀ x, mul_assoc]
    · have hw : w α = 0 := Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hα ⟨x, h⟩
      have hc : cnt α = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun x _ h => hα ⟨x, h⟩)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, Matrix.of_apply, hc,
        Nat.cast_zero, zero_mul, map_zero, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul, hw,
        mul_zero]
  have hw0 : w ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv0
    intro h0
    have h1 := hrhs x₀
    rw [h0, Pi.zero_apply, mul_zero] at h1
    have h2 : (A *ᵥ v) x₀ = a * v x₀ := by rw [hv]; rfl
    have hcnt : (cnt (cl x₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    rw [h2] at h1
    exact mul_ne_zero hcnt (mul_ne_zero ha0 hx₀) h1.symm
  have hroot := (mem_roots_charpoly_iff _ a).mpr ⟨w, hw0, hMw⟩
  rw [Matrix.charpoly_map, mem_roots ((Matrix.charpoly_monic M).map _).ne_zero, IsRoot.def,
    eval_map, ← aeval_def] at hroot
  exact hroot

/-- **The order bound** (Section 26). For a table with entries in a subfield `F` of `ℂ`
of degree at most `b`, constant on the classes of a map to `q` classes,
two nonzero eigenvalues lie in `F(a) ⊔ F(c)`, of degree at most `q²` over
`F` by the class reduction, hence of degree at most `q² b` over `ℚ`;
under the spectral condition their `T(q² b)`-th powers agree. -/
theorem pow_torsionExp_eq_of_eigenRatiosTorsion (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] {b : ℕ} (hb : Module.finrank ℚ F ≤ b) {A : Matrix C C ℂ}
    (hF : ∀ x y, A x y ∈ F) {κ : Type*} [Fintype κ] (cl : C → κ)
    (twin : ∀ x x' y y', cl x = cl x' → cl y = cl y' → A x y = A x' y')
    (spec : EigenRatiosTorsion A) :
    ∀ a ∈ A.charpoly.roots, ∀ c ∈ A.charpoly.roots, a ≠ 0 → c ≠ 0 →
      a ^ torsionExp (Fintype.card κ ^ 2 * b) = c ^ torsionExp (Fintype.card κ ^ 2 * b) := by
  classical
  obtain ⟨M, hM⟩ := exists_classMatrix_aeval F hF cl twin
  intro a ha c hc ha0 hc0
  have hint : ∀ z ∈ A.charpoly.roots, z ≠ 0 →
      IsIntegral F z ∧ (minpoly F z).natDegree ≤ Fintype.card κ := by
    intro z hz hz0
    have hroot := hM z hz hz0
    have hi : IsIntegral F z := ⟨M.charpoly, M.charpoly_monic, by rwa [← aeval_def]⟩
    refine ⟨hi, ?_⟩
    calc (minpoly F z).natDegree ≤ M.charpoly.natDegree :=
          natDegree_le_of_dvd (minpoly.dvd F z hroot) M.charpoly_monic.ne_zero
      _ = Fintype.card κ := M.charpoly_natDegree_eq_dim
  obtain ⟨hia, hda⟩ := hint a ha ha0
  obtain ⟨hic, hdc⟩ := hint c hc hc0
  let K₁ : IntermediateField F ℂ := IntermediateField.adjoin F {a}
  let K₂ : IntermediateField F ℂ := IntermediateField.adjoin F {c}
  have : FiniteDimensional F K₁ := IntermediateField.adjoin.finiteDimensional hia
  have : FiniteDimensional F K₂ := IntermediateField.adjoin.finiteDimensional hic
  let E₀ : IntermediateField ℚ ℂ := (K₁ ⊔ K₂).restrictScalars ℚ
  have hFE : F ≤ E₀ := fun x hx => (K₁ ⊔ K₂).algebraMap_mem ⟨x, hx⟩
  have hext : IntermediateField.extendScalars hFE = K₁ ⊔ K₂ :=
    IntermediateField.ext fun x => Iff.rfl
  have hrank : Module.finrank ℚ E₀ = Module.finrank ℚ F * Module.finrank F ↥(K₁ ⊔ K₂) := by
    rw [← IntermediateField.finrank_bot_mul_relfinrank hFE,
      IntermediateField.relfinrank_eq_finrank_of_le hFE, hext]
  have hsup : Module.finrank F ↥(K₁ ⊔ K₂) ≤ Fintype.card κ ^ 2 := by
    calc Module.finrank F ↥(K₁ ⊔ K₂) ≤ Module.finrank F K₁ * Module.finrank F K₂ :=
          IntermediateField.finrank_sup_le K₁ K₂
      _ ≤ Fintype.card κ * Fintype.card κ := by
          rw [IntermediateField.adjoin.finrank hia, IntermediateField.adjoin.finrank hic]
          exact Nat.mul_le_mul hda hdc
      _ = Fintype.card κ ^ 2 := (sq _).symm
  have hle : Module.finrank ℚ E₀ ≤ Fintype.card κ ^ 2 * b := by
    rw [hrank, mul_comm]
    exact Nat.mul_le_mul hsup hb
  have hpos : 0 < Module.finrank ℚ E₀ := by
    rw [hrank]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  have : FiniteDimensional ℚ E₀ := Module.finite_of_finrank_pos hpos
  have haE : a ∈ E₀ :=
    (le_sup_left : K₁ ≤ K₁ ⊔ K₂) (IntermediateField.mem_adjoin_simple_self F a)
  have hcE : c ∈ E₀ :=
    (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (IntermediateField.mem_adjoin_simple_self F c)
  have key := pow_torsionExp_div_eq_one E₀ hle haE hcE (spec a ha c hc ha0 hc0)
  rw [div_pow] at key
  exact (div_eq_one_iff_eq (pow_ne_zero _ hc0)).mp key

end Degree

section TraceTest

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K] {ι : K →+* ℂ}
  {Ex : Set (Matrix C C K)}

/-- **The spectral condition and the trace test on a family** (Section 26): for a family closed under serial joins,
with entries in a subfield `F` of `ℂ` of degree at most `b` and constant on the classes of a map to `q` classes, the
nonzero eigenvalues of every table have torsion ratios exactly when `L_m(A) = L₁(A^m) = 0` for every table,
`m = T(q² b)`. -/
theorem eigenRatiosTorsion_iff_traceGap (hS : SerialClosed ι Ex) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] {b : ℕ} (hb : Module.finrank ℚ F ≤ b)
    (hF : ∀ t ∈ Ex, ∀ x y, ι (t x y) ∈ F) {κ : Type*} [Fintype κ] (cl : C → κ)
    (twin : ∀ t ∈ Ex, ∀ x x' y y', cl x = cl x' → cl y = cl y' → ι (t x y) = ι (t x' y')) :
    (∀ t ∈ Ex, EigenRatiosTorsion (t.map ι)) ↔
      ∀ t ∈ Ex, traceGap ((t.map ι) ^ torsionExp (Fintype.card κ ^ 2 * b)) = 0 := by
  constructor
  · intro spec t ht
    exact traceGap_pow_eq_zero
      (pow_torsionExp_eq_of_eigenRatiosTorsion F hb (hF t ht) cl (twin t ht) (spec t ht))
  · intro test t ht
    apply eigenRatiosTorsion_of_traceGap_pow (torsionExp_pos (Fintype.card κ ^ 2 * b))
    intro r hr
    obtain ⟨s, hs, c, hc⟩ := realizedBy_pow hS ht (r - 1)
    rw [Nat.sub_add_cancel hr] at hc
    rw [mul_comm, pow_mul, hc, _root_.smul_pow, traceGap_smul, test s hs, mul_zero]

end TraceTest

end SymPlGH.FiniteType
