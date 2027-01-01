module

public import SymPlGH.Paper.AllGraphs.RootsOfUnityHardness
public import SymPlGH.Paper.OrderEight.PlanarValuesAllGraphs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Twins of opposite sign on all graphs

For a square matrix `H` on a set of indices `ι`, the matrix `H^± = H ⊗ [[1, -1], [-1, 1]]` has the
colours `(s, a)` of a sign and an index, and the entries
`H^±((s, a), (s', a')) = ε(s) ε(s') H(a, a')` with `ε(false) = 1`, `ε(true) = -1` (`twinMatrix`).

Let `H` be a Hadamard matrix whose entries are roots of unity of order dividing `N`, with three
rows `a`, `a'`, `c` such that `H_a ∘ conj H_{a'} ∘ H_c` is not a multiple of a row. The step
*Entries that are roots of unity* of Section 8.6 replaces every edge by a copy of `K_{4,4}` in
which half of the edges are bundles of `N - 1` parallel edges (`k44Bundle (N - 1)`). Every vertex
of this copy is joined to two vertices by single edges and to two by bundles, and has the degree
`2N`. So in the gadget matrix of `H^±` every sign occurs to an even power, and the sum over the
signs of the six inner vertices gives the factor `2⁶`: the gadget matrix of `H^±` at
`((s, a), (s', b))` is `64` times that of `H` at `(a, b)` (`k44Bundle_gadgetMatrix_twin`). This is
the step *Summing the signs* of Section 50.5, applied to the graphs of the reduction, whose degrees
are all even. The theorem of Bulatov and Grohe then applies to the gadget matrix of `H^±` as it
does to that of `H`.

This gives, on all graphs, loops and parallel edges allowed, under adaptive exact reductions:
* the problem of `H^±` (`rootHadamard_twinMatrix_graphMatrixHard`);
* the problem of `bip(H^±)`, of order `4m`, on all graphs and on bipartite multigraphs
  (`rootHadamard_bipTwin_graphMatrixHard`, `rootHadamard_bipTwin_bipartiteGraphMatrixHard`), when
  three rows or three columns of `H` fail as above;
* the same for a complex matrix and every exact presentation of its entries
  (`isAllGraphsHard_twinMatrix_of_complex`, `isAllGraphsHard_bipMatrix_of_complex`,
  `isAllGraphsHard_bipTwin_of_complex`).
-/

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.OrderEight
open scoped BigOperators ComplexConjugate

/-! ## The matrix with twins -/

/-- The sign `ε(s)` of a twin: `1` for `false` and `-1` for `true`. -/
def twinSgn {R : Type*} [Ring R] (s : Bool) : R := if s then -1 else 1

theorem twinSgn_mul_self {R : Type*} [Ring R] (s : Bool) : (twinSgn s : R) * twinSgn s = 1 := by
  cases s <;> simp [twinSgn]

theorem map_twinSgn {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (s : Bool) :
    f (twinSgn s) = twinSgn s := by
  cases s <;> simp [twinSgn]

/-- **The matrix with twins of opposite sign** `H^± = H ⊗ [[1, -1], [-1, 1]]`:
`H^±((s, a), (s', a')) = ε(s) ε(s') H(a, a')`. -/
def twinMatrix {R ι : Type*} [Ring R] (H : ι → ι → R) : Bool × ι → Bool × ι → R :=
  fun x y => twinSgn x.1 * twinSgn y.1 * H x.2 y.2

theorem map_twinMatrix {R S ι : Type*} [Ring R] [Ring S] (f : R →+* S) (H : ι → ι → R)
    (x y : Bool × ι) : f (twinMatrix H x y) = twinMatrix (fun a b => f (H a b)) x y := by
  simp [twinMatrix, map_twinSgn]

/-! ## The gadget matrix with twins -/

/-- A sum over the colours of `H^±`, numbered by `κ`, of a function of the index: twice the sum
over the indices. -/
theorem sum_twin_index {R : Type*} [AddCommMonoid R] {n d : ℕ} (κ : Fin n ≃ Bool × Fin d)
    (f : Fin d → R) : ∑ i, f (κ i).2 = 2 • ∑ u, f u := by
  rw [κ.sum_comp (fun p => f p.2), Fintype.sum_prod_type, Fintype.sum_bool, two_nsmul]

/-- **Summing the signs in the bundled `K_{4,4}`.** Every vertex of `k44Bundle k` has even degree,
so the gadget matrix of the matrix with twins is `2⁶` times that of the matrix:
`gadget(H^±)((s, a), (s', b)) = 64 gadget(H)(a, b)`. -/
theorem k44Bundle_gadgetMatrix_twin {R : Type*} [CommRing R] {n d : ℕ} (B : Fin d → Fin d → R)
    (κ : Fin n ≃ Bool × Fin d) (k : ℕ) (a b : Fin n) :
    gadgetMatrix (fun i i' => twinMatrix B (κ i) (κ i')) (k44Bundle k) a b =
      64 * gadgetMatrix B (k44Bundle k) (κ a).2 (κ b).2 := by
  set σ : Fin n → R := fun i => twinSgn (κ i).1 with hσdef
  have hσ : ∀ i, σ i * σ i = 1 := fun i => twinSgn_mul_self _
  set q : Fin n → Fin d := fun i => (κ i).2 with hq
  have hA : ∀ i i', twinMatrix B (κ i) (κ i') = σ i * σ i' * B (q i) (q i') := fun _ _ => rfl
  rw [k44Bundle_gadgetMatrix, k44Bundle_gadgetMatrix]
  simp only [hA]
  -- the first inner sum
  have h1 : ∀ x y : Fin n, ∑ c, σ a * σ c * B (q a) (q c) * (σ b * σ c * B (q b) (q c)) ^ k *
      (σ x * σ c * B (q x) (q c)) * (σ y * σ c * B (q y) (q c)) ^ k =
      (σ a * σ b ^ k * σ x * σ y ^ k) * (2 • ∑ c, B (q a) c * B (q b) c ^ k * B (q x) c *
        B (q y) c ^ k) := by
    intro x y
    rw [← sum_twin_index κ (fun c => B (q a) c * B (q b) c ^ k * B (q x) c * B (q y) c ^ k),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc σ a * σ c * B (q a) (q c) * (σ b * σ c * B (q b) (q c)) ^ k *
          (σ x * σ c * B (q x) (q c)) * (σ y * σ c * B (q y) (q c)) ^ k =
        (σ a * σ b ^ k * σ x * σ y ^ k) * (B (q a) (q c) * B (q b) (q c) ^ k * B (q x) (q c) *
          B (q y) (q c) ^ k) * (σ c * σ c) ^ (k + 1) := by ring
      _ = _ := by rw [hσ, one_pow, mul_one]
  have h2 : ∀ x y : Fin n, ∑ c, (σ a * σ c * B (q a) (q c)) ^ k * (σ b * σ c * B (q b) (q c)) *
      (σ x * σ c * B (q x) (q c)) ^ k * (σ y * σ c * B (q y) (q c)) =
      (σ a ^ k * σ b * σ x ^ k * σ y) * (2 • ∑ c, B (q a) c ^ k * B (q b) c * B (q x) c ^ k *
        B (q y) c) := by
    intro x y
    rw [← sum_twin_index κ (fun c => B (q a) c ^ k * B (q b) c * B (q x) c ^ k * B (q y) c),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc (σ a * σ c * B (q a) (q c)) ^ k * (σ b * σ c * B (q b) (q c)) *
          (σ x * σ c * B (q x) (q c)) ^ k * (σ y * σ c * B (q y) (q c)) =
        (σ a ^ k * σ b * σ x ^ k * σ y) * (B (q a) (q c) ^ k * B (q b) (q c) * B (q x) (q c) ^ k *
          B (q y) (q c)) * (σ c * σ c) ^ (k + 1) := by ring
      _ = _ := by rw [hσ, one_pow, mul_one]
  simp only [h1, h2]
  set Φ : Fin d → Fin d → R := fun u v =>
    (∑ c, B (q a) c * B (q b) c ^ k * B u c * B v c ^ k) ^ 2 *
      (∑ c, B (q a) c ^ k * B (q b) c * B u c ^ k * B v c) ^ 2 with hΦ
  have hterm : ∀ x y : Fin n,
      ((σ a * σ b ^ k * σ x * σ y ^ k) * (2 • ∑ c, B (q a) c * B (q b) c ^ k * B (q x) c *
        B (q y) c ^ k)) ^ 2 * ((σ a ^ k * σ b * σ x ^ k * σ y) * (2 • ∑ c, B (q a) c ^ k *
          B (q b) c * B (q x) c ^ k * B (q y) c)) ^ 2 = 16 * Φ (q x) (q y) := by
    intro x y
    simp only [hΦ, two_nsmul]
    calc _ = (σ a * σ a) ^ (k + 1) * (σ b * σ b) ^ (k + 1) * (σ x * σ x) ^ (k + 1) *
          (σ y * σ y) ^ (k + 1) * (16 * ((∑ c, B (q a) c * B (q b) c ^ k * B (q x) c *
            B (q y) c ^ k) ^ 2 * (∑ c, B (q a) c ^ k * B (q b) c * B (q x) c ^ k *
              B (q y) c) ^ 2)) := by ring
      _ = _ := by rw [hσ, hσ, hσ, hσ]; ring
  simp only [hterm]
  have hy : ∀ x : Fin n, ∑ y, 16 * Φ (q x) (q y) = 2 • ∑ v, 16 * Φ (q x) v :=
    fun x => sum_twin_index κ (fun v => 16 * Φ (q x) v)
  simp only [hy]
  rw [sum_twin_index κ (fun u => 2 • ∑ v, 16 * Φ u v)]
  simp only [two_nsmul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ## Real minors -/

/-- A matrix over an exact presented field **has a real minor** if under some embedding in `ℂ` it
is a symmetric nonnegative real matrix with a positive entry `F(r, s)`, a positive diagonal entry
`F(r, r)` and `F(r, s) F(s, r) < F(r, r) F(s, s)`: the hypothesis of the theorem of Bulatov and
Grohe in the form used here. -/
def HasRealMinor {d n : ℕ} (P : Presentation d) (G : Fin n → Fin n → P.K) : Prop :=
  ∃ (j : P.K →+* ℂ) (F : Fin n → Fin n → ℝ), (∀ a b, j (G a b) = F a b) ∧
    (∀ a b, F a b = F b a) ∧ (∀ a b, 0 ≤ F a b) ∧
    ∃ r s, 0 < F r r ∧ 0 < F r s ∧ F r s * F s r < F r r * F s s

theorem HasRealMinor.graphMatrixHard {d n : ℕ} {P : Presentation d} {G : Fin n → Fin n → P.K}
    (h : HasRealMinor P G) : GraphMatrixStructuredTuringHard (P.graphDomain n) G := by
  obtain ⟨j, F, hG, hsymm, hnonneg, r, s, hrr, hrs, hminor⟩ := h
  exact graphMatrixStructuredTuringHard_of_real_minor P G j F hG hsymm hnonneg r s hrr hrs hminor

/-- **A real minor survives the twins**: if the gadget matrix of `B` has a real minor, so has the
gadget matrix of `B^±`, in every numbering of its colours. -/
theorem HasRealMinor.twin {d d' n : ℕ} {P : Presentation d'} {B : Fin d → Fin d → P.K} {k : ℕ}
    (h : HasRealMinor P (gadgetMatrix B (k44Bundle k))) (κ : Fin n ≃ Bool × Fin d) :
    HasRealMinor P (gadgetMatrix (fun i i' => twinMatrix B (κ i) (κ i')) (k44Bundle k)) := by
  obtain ⟨j, F, hG, hsymm, hnonneg, r, s, hrr, hrs, hminor⟩ := h
  refine ⟨j, fun a b => 64 * F (κ a).2 (κ b).2, fun a b => ?_, fun a b => by dsimp only; rw [hsymm],
    fun a b => by have := hnonneg (κ a).2 (κ b).2; positivity,
    κ.symm (false, r), κ.symm (false, s), ?_, ?_, ?_⟩
  · rw [k44Bundle_gadgetMatrix_twin, map_mul, hG, map_ofNat]; push_cast; ring
  · simp only [Equiv.apply_symm_apply]; positivity
  · simp only [Equiv.apply_symm_apply]; positivity
  · simp only [Equiv.apply_symm_apply]; nlinarith

/-! ## The real minors of the step on roots of unity -/

/-- The gadget matrix of a Hadamard matrix of roots of unity with three failing rows has a real
minor (the proof of `rootHadamard_graphMatrixHard`). -/
theorem hasRealMinor_rootHadamard_gadget {m N d : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
      ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) :
    HasRealMinor P (gadgetMatrix H (k44Bundle (N - 1))) := by
  obtain ⟨a, b, x, hw⟩ := hfail
  set j := presentationComplexEmbedding P
  set h : Fin m → Fin m → ℂ := fun u v => j (H u v)
  have hh : IsUnimodularHadamard h := isUnimodularHadamard_of_roots H j hN hroot hhad
  have hwC := complex_rowFailure H j hN hroot a b x hw
  have hconj : ∀ u v, j (H u v) ^ (N - 1) = conj (j (H u v)) :=
    fun u v => (complex_root_conj (by rw [← map_pow, hroot, map_one]) hN).1
  have hself : ∀ u, fourMoment h u u = (m : ℝ) ^ 5 := fun u => by
    simpa only [Fintype.card_fin] using fourMoment_self hh u
  have hlt : fourMoment h a b < (m : ℝ) ^ 5 := by
    simpa only [Fintype.card_fin] using fourMoment_lt hh a b x hwC
  have hpos := fourMoment_pos hh a b
  have hd : (0 : ℝ) < (m : ℝ) ^ 5 := by rw [← hself a]; exact fourMoment_pos hh a a
  refine ⟨j, fourMoment h, k44Bundle_gadgetMatrix_embedding H j (N - 1) hconj,
    fourMoment_comm h, fourMoment_nonneg h, a, b, fourMoment_pos hh a a, hpos, ?_⟩
  rw [hself, hself, fourMoment_comm h b a]
  nlinarith

/-- The gadget matrix of the bipartisation of a Hadamard matrix of roots of unity with three
failing rows or columns has a real minor (the proof of `rootHadamard_bipMatrix_gadget_hard`). -/
theorem hasRealMinor_rootHadamard_bipMatrix_gadget {m N d n : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (e : Fin n ≃ Bool × Fin m) :
    HasRealMinor P (gadgetMatrix (fun i i' => bipMatrix H (e i) (e i')) (k44Bundle (N - 1))) := by
  set j := presentationComplexEmbedding P
  set h : Fin m → Fin m → ℂ := fun u v => j (H u v)
  have hN1 : N ≠ 1 := by
    rintro rfl
    have h1 : ∀ u v, H u v = 1 := fun u v => by simpa using hroot u v
    rcases hfail with ⟨a, b, x, hw⟩ | ⟨a, b, x, hw⟩
    · exact hw a 1 fun c => by simp [h1]
    · exact hw a 1 fun c => by simp [h1]
  have hN2 : N - 1 ≠ 0 := by omega
  have hc : ∀ u v, j (H u v) ^ (N - 1) = conj (j (H u v)) :=
    fun u v => (complex_root_conj (by rw [← map_pow, hroot, map_one]) hN).1
  have hconj : ∀ c c' : Fin n, j (bipMatrix H (e c) (e c')) ^ (N - 1) =
      conj (j (bipMatrix H (e c) (e c'))) := by
    intro c c'
    unfold bipMatrix
    split_ifs
    · simp [zero_pow hN2]
    · exact hc _ _
    · exact hc _ _
  have hF : ∀ c c', fourMoment (fun u v => j (bipMatrix H (e u) (e v))) c c' =
      fourMoment (bipMatrix h) (e c) (e c') := by
    intro c c'
    have hfun : (fun u v => j (bipMatrix H (e u) (e v))) =
        fun u v => bipMatrix h (e u) (e v) := by
      funext u v; exact bipMatrix_map j H (e u) (e v)
    rw [hfun]
    exact fourMoment_equiv (bipMatrix h) e c c'
  have hhH : IsUnimodularHadamard h := isUnimodularHadamard_of_roots H j hN hroot hhad
  set F := fourMoment (fun u v => j (bipMatrix H (e u) (e v)))
  have hG := k44Bundle_gadgetMatrix_embedding (fun i i' => bipMatrix H (e i) (e i')) j (N - 1)
    hconj
  have key : ∃ r s : Fin n, ∃ g : Fin m → Fin m → ℂ, IsUnimodularHadamard g ∧
      F r r = fourMoment g (e r).2 (e r).2 ∧ F s s = fourMoment g (e s).2 (e s).2 ∧
      F r s = fourMoment g (e r).2 (e s).2 ∧
      ∃ x, ∀ (y : Fin m) (l : ℂ),
        ¬ ∀ c, g (e r).2 c * conj (g (e s).2 c) * g x c = l * g y c := by
    rcases hfail with ⟨a, b, x, hw⟩ | ⟨a, b, x, hw⟩
    · refine ⟨e.symm (false, a), e.symm (false, b), h, hhH, ?_, ?_, ?_, x, ?_⟩
      · simp only [F, hF, Equiv.apply_symm_apply, fourMoment_bipMatrix_false]
      · simp only [F, hF, Equiv.apply_symm_apply, fourMoment_bipMatrix_false]
      · simp only [F, hF, Equiv.apply_symm_apply, fourMoment_bipMatrix_false]
      · simpa only [Equiv.apply_symm_apply] using complex_rowFailure H j hN hroot a b x hw
    · refine ⟨e.symm (true, a), e.symm (true, b), fun u v => h v u, hhH.transpose, ?_, ?_, ?_,
        x, ?_⟩
      · simp only [F, hF, Equiv.apply_symm_apply, fourMoment_bipMatrix_true]
      · simp only [F, hF, Equiv.apply_symm_apply, fourMoment_bipMatrix_true]
      · simp only [F, hF, Equiv.apply_symm_apply, fourMoment_bipMatrix_true]
      · simpa only [Equiv.apply_symm_apply] using
          complex_rowFailure (fun u v => H v u) j hN (fun u v => hroot v u) a b x hw
  obtain ⟨r, s, g, hg, hrr, hss, hrs, x, hw⟩ := key
  have hself : ∀ u, fourMoment g u u = (m : ℝ) ^ 5 := fun u => by
    simpa only [Fintype.card_fin] using fourMoment_self hg u
  have hlt : F r s < (m : ℝ) ^ 5 := by
    rw [hrs]; simpa only [Fintype.card_fin] using fourMoment_lt hg _ _ x hw
  have hpos : 0 < F r s := by rw [hrs]; exact fourMoment_pos hg _ _
  have hd : (0 : ℝ) < (m : ℝ) ^ 5 := by rw [← hself (e r).2]; exact fourMoment_pos hg _ _
  refine ⟨j, F, hG, fun c c' => fourMoment_comm _ c c', fun c c' => fourMoment_nonneg _ c c', r, s,
    by rw [hrr, hself]; exact hd, hpos, ?_⟩
  rw [hrr, hss, hself, hself, show F s r = F r s from fourMoment_comm _ s r]
  nlinarith

/-! ## The bipartisation of the matrix with twins -/

/-- The numbering of the colours of `bip(H^±)` as a sign and a colour of `bip(H)`: the colour
`(s, w)` with `ν w = (t, a)` becomes the sign `t` and the colour `e₀⁻¹ (s, a)` of `bip(H)`. -/
def bipTwinNumbering {n m m₀ m' : ℕ} (e : Fin n ≃ Bool × Fin m) (ν : Fin m ≃ Bool × Fin m₀)
    (e₀ : Fin m' ≃ Bool × Fin m₀) : Fin n ≃ Bool × Fin m' where
  toFun i := ((ν (e i).2).1, e₀.symm ((e i).1, (ν (e i).2).2))
  invFun p := e.symm ((e₀ p.2).1, ν.symm (p.1, (e₀ p.2).2))
  left_inv i := by simp
  right_inv p := by simp

/-- `bip(H^±)` is the matrix with twins of `bip(H)`, in the numbering `bipTwinNumbering`. -/
theorem bipMatrix_twinMatrix {R : Type*} [CommRing R] {n m m₀ m' : ℕ} (H : Fin m₀ → Fin m₀ → R)
    (e : Fin n ≃ Bool × Fin m) (ν : Fin m ≃ Bool × Fin m₀) (e₀ : Fin m' ≃ Bool × Fin m₀)
    (i i' : Fin n) :
    bipMatrix (fun u v => twinMatrix H (ν u) (ν v)) (e i) (e i') =
      twinMatrix (fun u v => bipMatrix H (e₀ u) (e₀ v)) (bipTwinNumbering e ν e₀ i)
        (bipTwinNumbering e ν e₀ i') := by
  simp only [bipTwinNumbering, Equiv.coe_fn_mk, twinMatrix, Equiv.apply_symm_apply, bipMatrix]
  split_ifs <;> ring

/-- A fixed numbering of the colours of `bip(H)`. -/
noncomputable def bipNumbering (m₀ : ℕ) : Fin (Fintype.card (Bool × Fin m₀)) ≃ Bool × Fin m₀ :=
  (Fintype.equivFin (Bool × Fin m₀)).symm

/-! ## Hardness of `H^±` and of `bip(H^±)` -/

/-- **`H^±` is hard on all graphs.** Let `H` be a matrix of order `m` over an exact presented field
with `H(a,b)^N = 1` (`N > 0`) and `Σ_c H(a,c) H(b,c)^{N-1} = m [a = b]`, such that for some rows
`a`, `b`, `x` the product `H_a ∘ H_b^{N-1} ∘ H_x` is not a multiple of a row. Then for every
numbering `κ` of the `2m` colours of `H^±` the problem of `H^±` on all graphs is hard under
adaptive exact reductions. -/
theorem rootHadamard_twinMatrix_graphMatrixHard {m N d n : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
      ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c)
    (κ : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) (fun i i' => twinMatrix H (κ i) (κ i')) :=
  graphMatrixStructuredTuringHard_of_gadget (P.graphDomain n) _ (k44Bundle (N - 1))
    ((hasRealMinor_rootHadamard_gadget P H hN hroot hhad hfail).twin κ).graphMatrixHard

theorem hasRealMinor_bipTwin_gadget {m N d n m₀ : ℕ} (P : Presentation d)
    (H : Matrix (Fin m₀) (Fin m₀) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m₀ : P.K) else 0)
    (hfail : (∃ a b x : Fin m₀, ∀ (y : Fin m₀) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m₀, ∀ (y : Fin m₀) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (ν : Fin m ≃ Bool × Fin m₀) (e : Fin n ≃ Bool × Fin m) :
    HasRealMinor P (gadgetMatrix
      (fun i i' => bipMatrix (fun u v => twinMatrix H (ν u) (ν v)) (e i) (e i'))
      (k44Bundle (N - 1))) := by
  have heq : (fun i i' => bipMatrix (fun u v => twinMatrix H (ν u) (ν v)) (e i) (e i')) =
      fun i i' => twinMatrix (fun u v => bipMatrix H (bipNumbering m₀ u) (bipNumbering m₀ v))
        (bipTwinNumbering e ν (bipNumbering m₀) i) (bipTwinNumbering e ν (bipNumbering m₀) i') := by
    funext i i'; exact bipMatrix_twinMatrix H e ν _ i i'
  rw [heq]
  exact (hasRealMinor_rootHadamard_bipMatrix_gadget P H hN hroot hhad hfail
    (bipNumbering m₀)).twin _

/-- **`bip(H^±)` is hard on all graphs.** For `H` as in `rootHadamard_bipMatrix_graphMatrixHard`
(entries roots of unity of order dividing `N`, orthogonal rows, and three rows or three columns
whose product is not a multiple of a row or a column), any numbering `ν` of the `2m` colours of
`H^±` and any numbering `e` of the `4m` colours of `bip(H^±)`, the problem of `bip(H^±)` on all
graphs is hard under adaptive exact reductions. -/
theorem rootHadamard_bipTwin_graphMatrixHard {m N d n m₀ : ℕ} (P : Presentation d)
    (H : Matrix (Fin m₀) (Fin m₀) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m₀ : P.K) else 0)
    (hfail : (∃ a b x : Fin m₀, ∀ (y : Fin m₀) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m₀, ∀ (y : Fin m₀) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (ν : Fin m ≃ Bool × Fin m₀) (e : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix (fun u v => twinMatrix H (ν u) (ν v)) (e i) (e i')) :=
  graphMatrixStructuredTuringHard_of_gadget (P.graphDomain n) _ (k44Bundle (N - 1))
    (hasRealMinor_bipTwin_gadget P H hN hroot hhad hfail ν e).graphMatrixHard

/-- **`bip(H^±)` is hard on bipartite multigraphs**, under the hypotheses of
`rootHadamard_bipTwin_graphMatrixHard`. -/
theorem rootHadamard_bipTwin_bipartiteGraphMatrixHard {m N d n m₀ : ℕ} (P : Presentation d)
    (H : Matrix (Fin m₀) (Fin m₀) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m₀ : P.K) else 0)
    (hfail : (∃ a b x : Fin m₀, ∀ (y : Fin m₀) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m₀, ∀ (y : Fin m₀) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (ν : Fin m ≃ Bool × Fin m₀) (e : Fin n ≃ Bool × Fin m) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix (fun u v => twinMatrix H (ν u) (ν v)) (e i) (e i')) :=
  bipartiteGraphMatrixHard_of_gadget (P.graphDomain n) _ (k44Bundle (N - 1)) k44Side
    (by decide) (by decide) (k44Bundle_bipartite (N - 1))
    (hasRealMinor_bipTwin_gadget P H hN hroot hhad hfail ν e).graphMatrixHard

/-! ## Complex matrices and all their exact presentations -/

section Complex

variable {K : Type} [Field K]

/-- The hypotheses of the step on roots of unity pass from a complex matrix to every matrix over a
field that an embedding maps to it. -/
theorem rootHyps_of_complex {m N : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hN : 0 < N)
    (hroot : ∀ a b, X a b ^ N = 1)
    (horth : ∀ a b, ∑ c, X a c * conj (X b c) = if a = b then (m : ℂ) else 0)
    (H : Matrix (Fin m) (Fin m) K) (φ : K →+* ℂ) (hφ : ∀ a b, φ (H a b) = X a b) :
    (∀ a b, H a b ^ N = 1) ∧
      ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : K) else 0 := by
  have hinj := φ.injective
  have hc : ∀ a b, X a b ^ (N - 1) = conj (X a b) := fun a b => (complex_root_conj (hroot a b) hN).1
  refine ⟨fun a b => hinj (by rw [map_pow, hφ, hroot, map_one]), fun a b => hinj ?_⟩
  rw [map_sum]
  simp only [map_mul, map_pow, hφ, hc]
  rw [horth, apply_ite φ, map_natCast, map_zero]

/-- A failure of three rows of the complex matrix is one over the field. -/
theorem rowFailure_of_complex {m N : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hN : 0 < N)
    (hroot : ∀ a b, X a b ^ N = 1) (H : Matrix (Fin m) (Fin m) K) (φ : K →+* ℂ)
    (hφ : ∀ a b, φ (H a b) = X a b)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : ℂ),
      ¬ ∀ c, X a c * conj (X b c) * X x c = l * X y c) :
    ∃ a b x : Fin m, ∀ (y : Fin m) (l : K), ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c := by
  obtain ⟨a, b, x, hw⟩ := hfail
  refine ⟨a, b, x, fun y l hl => hw y (φ l) fun c => ?_⟩
  have := congrArg φ (hl c)
  simp only [map_mul, map_pow, hφ, (complex_root_conj (hroot b c) hN).1] at this
  exact this

/-- **`X^±` is hard on all graphs, over every exact presentation.** Let `X` be a complex matrix of
order `m` whose entries are roots of unity of order dividing `N`, with orthogonal rows and some
rows `a`, `b`, `x` such that `X_a ∘ conj X_b ∘ X_x` is not a multiple of a row. Then for every
numbering `κ` of the colours of `X^±`, every exact presentation of the entries of `X^±` has a
problem on all graphs that is hard under adaptive exact reductions. -/
theorem isAllGraphsHard_twinMatrix_of_complex {m N n : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (hN : 0 < N) (hroot : ∀ a b, X a b ^ N = 1)
    (horth : ∀ a b, ∑ c, X a c * conj (X b c) = if a = b then (m : ℂ) else 0)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : ℂ),
      ¬ ∀ c, X a c * conj (X b c) * X x c = l * X y c)
    (κ : Fin n ≃ Bool × Fin m) :
    IsAllGraphsHard (fun i k => twinMatrix X (κ i) (κ k)) := by
  intro P M φ hφ
  set H : Matrix (Fin m) (Fin m) P.K := fun a b => M (κ.symm (false, a)) (κ.symm (false, b))
  have hH : ∀ a b, φ (H a b) = X a b := fun a b => by
    simp [H, hφ, twinMatrix, twinSgn]
  have hM : M = fun i k => twinMatrix H (κ i) (κ k) := by
    funext i k
    apply φ.injective
    rw [hφ, map_twinMatrix]
    exact congrArg (fun f => twinMatrix f (κ i) (κ k)) (funext fun a => funext fun b => (hH a b).symm)
  obtain ⟨hr, hh⟩ := rootHyps_of_complex X hN hroot horth H φ hH
  rw [hM]
  exact rootHadamard_twinMatrix_graphMatrixHard P H hN hr hh
    (rowFailure_of_complex X hN hroot H φ hH hfail) κ

/-- **`bip(X)` is hard on all graphs, over every exact presentation**, for `X` as in
`isAllGraphsHard_twinMatrix_of_complex` and every numbering `τ` of the colours of `bip(X)`. -/
theorem isAllGraphsHard_bipMatrix_of_complex {m N n : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (hN : 0 < N) (hroot : ∀ a b, X a b ^ N = 1)
    (horth : ∀ a b, ∑ c, X a c * conj (X b c) = if a = b then (m : ℂ) else 0)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : ℂ),
      ¬ ∀ c, X a c * conj (X b c) * X x c = l * X y c)
    (τ : Fin n ≃ Bool × Fin m) :
    IsAllGraphsHard (fun i k => bipMatrix X (τ i) (τ k)) := by
  intro P M φ hφ
  set H : Matrix (Fin m) (Fin m) P.K := fun a b => M (τ.symm (false, a)) (τ.symm (true, b))
  have hH : ∀ a b, φ (H a b) = X a b := fun a b => by
    simp [H, hφ, bipMatrix]
  have hM : M = fun i k => bipMatrix H (τ i) (τ k) := by
    funext i k
    apply φ.injective
    rw [hφ, bipMatrix_map]
    exact congrArg (fun f => bipMatrix f (τ i) (τ k)) (funext fun a => funext fun b => (hH a b).symm)
  obtain ⟨hr, hh⟩ := rootHyps_of_complex X hN hroot horth H φ hH
  rw [hM]
  exact rootHadamard_bipMatrix_graphMatrixHard P H hN hr hh
    (Or.inl (rowFailure_of_complex X hN hroot H φ hH hfail)) τ

/-- **`bip(X^±)` is hard on all graphs, over every exact presentation**, for `X` as in
`isAllGraphsHard_twinMatrix_of_complex`, every numbering `ν` of the colours of `X^±` and every
numbering `τ` of the colours of `bip(X^±)`. -/
theorem isAllGraphsHard_bipTwin_of_complex {m N n m' : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (hN : 0 < N) (hroot : ∀ a b, X a b ^ N = 1)
    (horth : ∀ a b, ∑ c, X a c * conj (X b c) = if a = b then (m : ℂ) else 0)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : ℂ),
      ¬ ∀ c, X a c * conj (X b c) * X x c = l * X y c)
    (ν : Fin m' ≃ Bool × Fin m) (τ : Fin n ≃ Bool × Fin m') :
    IsAllGraphsHard (fun i k => bipMatrix (fun u v => twinMatrix X (ν u) (ν v)) (τ i) (τ k)) := by
  intro P M φ hφ
  set H : Matrix (Fin m) (Fin m) P.K := fun a b =>
    M (τ.symm (false, ν.symm (false, a))) (τ.symm (true, ν.symm (false, b)))
  have hH : ∀ a b, φ (H a b) = X a b := fun a b => by
    simp [H, hφ, bipMatrix, twinMatrix, twinSgn]
  have hM : M = fun i k => bipMatrix (fun u v => twinMatrix H (ν u) (ν v)) (τ i) (τ k) := by
    funext i k
    apply φ.injective
    rw [hφ, bipMatrix_map]
    refine congrArg (fun f => bipMatrix f (τ i) (τ k)) (funext fun u => funext fun v => ?_)
    rw [map_twinMatrix]
    exact congrArg (fun f => twinMatrix f (ν u) (ν v)) (funext fun a => funext fun b => (hH a b).symm)
  obtain ⟨hr, hh⟩ := rootHyps_of_complex X hN hroot horth H φ hH
  rw [hM]
  exact rootHadamard_bipTwin_graphMatrixHard P H hN hr hh
    (Or.inl (rowFailure_of_complex X hN hroot H φ hH hfail)) ν τ

end Complex

end SymPlGH.Paper.AllGraphs
