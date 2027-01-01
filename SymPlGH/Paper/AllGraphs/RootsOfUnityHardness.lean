module

public import SymPlGH.Paper.AllGraphs.Bipartite
public import SymPlGH.Paper.AllGraphs.RealPartPresentation
public import SymPlGH.Paper.AllGraphs.UnimodularMoment

@[expose] public section

attribute [local simp] Function.swap

/-!
# Hadamard matrices of roots of unity and their bipartisations on all graphs

Let `H` be a Hadamard matrix of order `m`, not necessarily symmetric, over an
exact presented field, whose entries are roots of unity of order dividing `N`:
`H(a,b)^N = 1` and `Σ_c H(a,c) H(b,c)^{N-1} = m [a = b]`. Under any embedding of
the field in the complex numbers, `H(a,b)^{N-1}` is the complex conjugate of
`H(a,b)`. This is the setting of Cai, Chen and Lu.

The gadget is `K_{4,4}` with two terminals `a`, `b` and two inner vertices `x`,
`y` on one side; the edges at `b` and `y` towards two of the four other vertices,
and the edges at `a` and `x` towards the other two, are bundles of `N - 1`
parallel edges. Each vertex of the other side then contributes
`T = Σ_c H(a,c) conj H(b,c) H(x,c) conj H(y,c)` or its conjugate, and the gadget
matrix is `Σ_{x,y} |T|⁴`, a matrix with nonnegative real values. Its diagonal is
`m⁵`, and the entry at `(a, b)` lies strictly between `0` and `m⁵` when
`H_a ∘ conj H_b ∘ H_x` is not a multiple of a row for some `x`. So the theorem of
Bulatov and Grohe applies, in the subfield of real values.

This gives two statements on all graphs, loops and parallel edges allowed, under
adaptive exact reductions:
* the problem of `H` itself (`rootHadamard_graphMatrixHard`), with the theorem
  for fourth roots of unity as the case `N = 4`;
* the problem of the bipartisation `bip(H) = [[0, H], [Hᵀ, 0]]` of order `2m`
  (`rootHadamard_bipMatrix_graphMatrixHard`), when for some three rows, or for
  some three columns, the product is not a multiple of a row (of a column); it is
  already hard on bipartite multigraphs.
-/

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix
open scoped BigOperators ComplexConjugate

/-! ## The gadget -/

/-- The multiplicity of the edge from the vertex `l` of the terminal side to the
vertex `r` of the other side: `1` from `a`, `x` to the first two and from `b`, `y`
to the last two, `e` otherwise. -/
def k44BundleMult (e : ℕ) (l r : Fin 4) : ℕ := if (l.val % 2 = 0) = (r.val < 2) then 1 else e

/-- `K_{4,4}` with bundles of `e` parallel edges: terminals `0`, `1`, inner
vertices `2`, `3` on their side, and four vertices on the other side. -/
def k44Bundle (e : ℕ) : List (Fin (6 + 2) × Fin (6 + 2)) :=
  (List.ofFn fun l : Fin 4 => (List.ofFn fun r : Fin 4 =>
    List.replicate (k44BundleMult e l r)
      ((Fin.castAdd 4 l : Fin (4 + 4)), (Fin.natAdd 4 r : Fin (4 + 4)))).flatten).flatten

theorem k44Bundle_edgeWeight {R : Type*} [CommMonoid R] {d : ℕ} (A : Fin d → Fin d → R)
    (e : ℕ) (a b x y : Fin d) (c : Fin 4 → Fin d) :
    edgeWeight A (k44Bundle e) (Fin.cons a (Fin.cons b (Fin.cons x (Fin.cons y c)))) =
      ∏ l : Fin 4, ∏ r : Fin 4, A (![a, b, x, y] l) (c r) ^ k44BundleMult e l r := by
  set τ : Fin (6 + 2) → Fin d := Fin.cons a (Fin.cons b (Fin.cons x (Fin.cons y c))) with hτ
  have hL : ∀ l : Fin 4, τ (Fin.castAdd 4 l : Fin (4 + 4)) = ![a, b, x, y] l := by
    intro l; fin_cases l <;> rfl
  have hR : ∀ r : Fin 4, τ (Fin.natAdd 4 r : Fin (4 + 4)) = c r := by
    intro r; fin_cases r <;> rfl
  simp only [edgeWeight, k44Bundle, List.map_flatten, List.prod_flatten, List.map_ofFn,
    List.prod_ofFn, Function.comp_def, List.map_replicate, List.prod_replicate, hL, hR]

/-- **The gadget value.** `Σ_{x,y} (Σ_c A(a,c) A(b,c)^e A(x,c) A(y,c)^e)²
(Σ_c A(a,c)^e A(b,c) A(x,c)^e A(y,c))²`. -/
theorem k44Bundle_gadgetMatrix {R : Type*} [CommSemiring R] {d : ℕ} (A : Fin d → Fin d → R)
    (e : ℕ) (a b : Fin d) :
    gadgetMatrix A (k44Bundle e) a b = ∑ x, ∑ y,
      (∑ c, A a c * A b c ^ e * A x c * A y c ^ e) ^ 2 *
        (∑ c, A a c ^ e * A b c * A x c ^ e * A y c) ^ 2 := by
  unfold gadgetMatrix
  rw [sum_fun_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_fun_succ]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [k44Bundle_edgeWeight]
  rw [Finset.sum_congr rfl fun c _ => Finset.prod_comm]
  rw [← Fintype.prod_sum (fun (r : Fin 4) (c' : Fin d) =>
    ∏ l : Fin 4, A (![a, b, x, y] l) c' ^ k44BundleMult e l r)]
  simp only [Fin.prod_univ_four, k44BundleMult]
  norm_num
  ring

/-- The sides of `k44Bundle`: the vertices `0` to `3` and `4` to `7`. -/
theorem k44Bundle_bipartite (e : ℕ) : ∀ p ∈ k44Bundle e, k44Side p.1 ≠ k44Side p.2 := by
  intro p hp
  obtain ⟨L, hL, hpL⟩ := List.mem_flatten.mp hp
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
  obtain ⟨L', hL', hpL'⟩ := List.mem_flatten.mp hpL
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hL'
  rw [(List.mem_replicate.mp hpL').2]
  have hl := l.isLt
  simp only [k44Side, Fin.val_castAdd, Fin.val_natAdd]
  simp [hl]

/-! ## Values under a complex embedding -/

section Embedding

variable {K : Type*} [Field K]

/-- The complex value of the gadget matrix: if `j(A(c,d))^e` is the conjugate of
`j(A(c,d))` for all entries, the gadget matrix is sent to the four-row moment of
the complex matrix `j ∘ A`. -/
theorem k44Bundle_gadgetMatrix_embedding {d : ℕ} (A : Fin d → Fin d → K) (j : K →+* ℂ)
    (e : ℕ) (hconj : ∀ c c', j (A c c') ^ e = conj (j (A c c'))) (a b : Fin d) :
    j (gadgetMatrix A (k44Bundle e) a b) = fourMoment (fun c c' => j (A c c')) a b := by
  rw [k44Bundle_gadgetMatrix]
  unfold fourMoment
  push_cast
  simp only [map_sum, map_mul, map_pow, hconj]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h2 : ∑ c, conj (j (A a c)) * j (A b c) * conj (j (A x c)) * j (A y c) =
      conj (fourTerm (fun c c' => j (A c c')) a b x y) := by
    unfold fourTerm
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_mul, Complex.conj_conj]
  rw [h2, ← Complex.mul_conj]
  unfold fourTerm
  ring

/-- A complex root of unity has absolute value `1`, and its `(N-1)`-st power is its
conjugate. -/
theorem complex_root_conj {z : ℂ} {N : ℕ} (hz : z ^ N = 1) (hN : 0 < N) :
    z ^ (N - 1) = conj z ∧ z * conj z = 1 := by
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz hN.ne'
  have hunit : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  refine ⟨?_, hunit⟩
  calc z ^ (N - 1) = z ^ (N - 1) * (z * conj z) := by rw [hunit, mul_one]
    _ = z ^ (N - 1 + 1) * conj z := by ring
    _ = conj z := by rw [Nat.sub_add_cancel hN, hz, one_mul]

/-- The complex matrix of a Hadamard matrix of roots of unity is unimodular and
Hadamard. -/
theorem isUnimodularHadamard_of_roots {m N : ℕ} (H : Fin m → Fin m → K) (j : K →+* ℂ)
    (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : K) else 0) :
    IsUnimodularHadamard (fun a b => j (H a b)) := by
  have hc : ∀ a b, j (H a b) ^ (N - 1) = conj (j (H a b)) ∧ j (H a b) * conj (j (H a b)) = 1 :=
    fun a b => complex_root_conj (by rw [← map_pow, hroot, map_one]) hN
  have hrow : ∀ a b, ∑ c, j (H a c) * conj (j (H b c)) = if a = b then (m : ℂ) else 0 := by
    intro a b
    have := congrArg j (hhad a b)
    simp only [map_sum, map_mul, map_pow, (hc _ _).1] at this
    rw [this]
    split_ifs <;> simp
  refine ⟨fun a c => (hc a c).2, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hrow
  · simpa only [Fintype.card_fin] using col_of_row hrow

/-- The failure of the group condition, read in the complex numbers: if
`H_a ∘ H_b^{N-1} ∘ H_x` is not a multiple of a row over `K`, then
`h_a ∘ conj h_b ∘ h_x` is not a multiple of a row for `h = j ∘ H`. -/
theorem complex_rowFailure {m N : ℕ} (H : Fin m → Fin m → K) (j : K →+* ℂ)
    (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1) (a b x : Fin m)
    (hw : ∀ (y : Fin m) (l : K), ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) :
    ∀ (y : Fin m) (l : ℂ),
      ¬ ∀ c, j (H a c) * conj (j (H b c)) * j (H x c) = l * j (H y c) := by
  intro y l hl
  have hne : ∀ u v, H u v ≠ 0 := fun u v h0 => by
    have := hroot u v
    rw [h0, zero_pow hN.ne'] at this
    exact zero_ne_one this
  have hc : ∀ u v, j (H u v) ^ (N - 1) = conj (j (H u v)) :=
    fun u v => (complex_root_conj (by rw [← map_pow, hroot, map_one]) hN).1
  have hjrow : ∀ c, j (H a c * H b c ^ (N - 1) * H x c) = l * j (H y c) := by
    intro c
    rw [map_mul, map_mul, map_pow, hc, hl c]
  apply hw y (H a a * H b a ^ (N - 1) * H x a / H y a)
  intro c
  apply j.injective
  have hy : j (H y a) ≠ 0 := (map_ne_zero j).mpr (hne y a)
  rw [hjrow c, map_mul, map_div₀, hjrow a]
  field_simp

end Embedding

/-- A fixed embedding of an exact presented field in the complex numbers, through
its algebraic denotation. -/
noncomputable def presentationComplexEmbedding {d : ℕ} (P : Presentation d) : P.K →+* ℂ :=
  (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qbar)).toRingHom.comp P.intoQbar

/-! ## Hardness of the matrix itself -/

/-- **Hadamard matrices of roots of unity are hard on all graphs.** Let `M` be a
matrix of order `d` over an exact presented field with `M(a,b)^N = 1` (`N > 0`)
and `Σ_c M(a,c) M(b,c)^{N-1} = d [a = b]`. If for some rows `a`, `b`, `x` the
entrywise product `M_a ∘ M_b^{N-1} ∘ M_x` is not a multiple of any row, then the
problem of `M` on all graphs is hard under adaptive exact reductions. -/
theorem rootHadamard_graphMatrixHard {d N : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (hN : 0 < N) (hroot : ∀ a b, M a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ (N - 1) = if a = b then (d : P.K) else 0)
    (hfail : ∃ a b x : Fin d, ∀ (y : Fin d) (l : P.K),
      ¬ ∀ c, M a c * M b c ^ (N - 1) * M x c = l * M y c) :
    GraphMatrixStructuredTuringHard P M := by
  obtain ⟨a, b, x, hw⟩ := hfail
  set j := presentationComplexEmbedding P
  set h : Fin d → Fin d → ℂ := fun u v => j (M u v)
  have hh : IsUnimodularHadamard h := isUnimodularHadamard_of_roots M j hN hroot hhad
  have hwC := complex_rowFailure M j hN hroot a b x hw
  have hconj : ∀ u v, j (M u v) ^ (N - 1) = conj (j (M u v)) :=
    fun u v => (complex_root_conj (by rw [← map_pow, hroot, map_one]) hN).1
  have hself : ∀ u, fourMoment h u u = (d : ℝ) ^ 5 := fun u => by
    simpa only [Fintype.card_fin] using fourMoment_self hh u
  have hlt : fourMoment h a b < (d : ℝ) ^ 5 := by
    simpa only [Fintype.card_fin] using fourMoment_lt hh a b x hwC
  have hpos := fourMoment_pos hh a b
  apply graphMatrixStructuredTuringHard_of_gadget P M (k44Bundle (N - 1))
  refine graphMatrixStructuredTuringHard_of_real_minor P _ j (fourMoment h)
    (k44Bundle_gadgetMatrix_embedding M j (N - 1) hconj) (fourMoment_comm h)
    (fourMoment_nonneg h) a b (fourMoment_pos hh a a) hpos ?_
  rw [hself, hself, fourMoment_comm h b a]
  have hd : (0 : ℝ) < (d : ℝ) ^ 5 := by rw [← hself a]; exact (fourMoment_pos hh a a)
  nlinarith

/-- **The case `N = 4`: Hadamard matrices of fourth roots of unity.** With
`M(a,b)⁴ = 1`, `Σ_c M(a,c) M(b,c)³ = d [a = b]` and some product
`M_a ∘ M_b³ ∘ M_x` that is not a multiple of a row, the problem of `M` on all
graphs is hard (symmetry of `M` is not needed). -/
theorem fourthRootHadamard_graphMatrixHard_of_roots {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : P.K) else 0)
    (hfail : ∃ a b x : Fin d, ∀ (y : Fin d) (l : P.K),
      ¬ ∀ c, M a c * M b c ^ 3 * M x c = l * M y c) :
    GraphMatrixStructuredTuringHard P M :=
  rootHadamard_graphMatrixHard (N := 4) P M (by norm_num) hroot hhad hfail

/-! ## The bipartisation -/

/-- The bipartisation `bip(H) = [[0, H], [Hᵀ, 0]]` of a square matrix `H`: colours
are a shore and an index, with the index on the shore `false` read first. -/
def bipMatrix {R : Type*} [Zero R] {m : ℕ} (H : Fin m → Fin m → R) :
    Bool × Fin m → Bool × Fin m → R := fun x y =>
  if x.1 = y.1 then 0 else if x.1 = false then H x.2 y.2 else H y.2 x.2

/-- For an integer matrix, `bipMatrix` is the bipartisation `bipartisation`. -/
theorem bipMatrix_intCast {R : Type*} [Ring R] {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ)
    (x y : Bool × Fin m) :
    bipMatrix (fun a b => (H a b : R)) x y = (SymPlGH.Paper.RealHadamard.bipartisation H x y : R) := by
  unfold bipMatrix SymPlGH.Paper.RealHadamard.bipartisation
  split_ifs <;> simp

theorem bipMatrix_map {R S : Type*} [Zero R] [Zero S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] (f : F) {m : ℕ} (H : Fin m → Fin m → R) (x y : Bool × Fin m) :
    f (bipMatrix H x y) = bipMatrix (fun a b => f (H a b)) x y := by
  unfold bipMatrix
  split_ifs <;> simp

/-- Exchanging the two shores. -/
def bipColourSwap {m : ℕ} : Bool × Fin m ≃ Bool × Fin m where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem bipMatrix_swap {R : Type*} [Zero R] {m : ℕ} (H : Fin m → Fin m → R)
    (x y : Bool × Fin m) :
    bipMatrix H (bipColourSwap x) (bipColourSwap y) = bipMatrix (fun a b => H b a) x y := by
  obtain ⟨sx, ix⟩ := x
  obtain ⟨sy, iy⟩ := y
  cases sx <;> cases sy <;> simp [bipMatrix, bipColourSwap]

theorem fourTerm_bipMatrix_false {m : ℕ} (h : Fin m → Fin m → ℂ) (i i' : Fin m)
    (x y : Bool × Fin m) :
    fourTerm (bipMatrix h) (false, i) (false, i') x y =
      if x.1 = false ∧ y.1 = false then fourTerm h i i' x.2 y.2 else 0 := by
  obtain ⟨sx, ix⟩ := x
  obtain ⟨sy, iy⟩ := y
  unfold fourTerm
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases sx <;> cases sy <;> simp [bipMatrix]

theorem fourMoment_bipMatrix_false {m : ℕ} (h : Fin m → Fin m → ℂ) (i i' : Fin m) :
    fourMoment (bipMatrix h) (false, i) (false, i') = fourMoment h i i' := by
  unfold fourMoment
  simp only [fourTerm_bipMatrix_false, Fintype.sum_prod_type, Fintype.sum_bool]
  simp

theorem fourMoment_bipMatrix_true {m : ℕ} (h : Fin m → Fin m → ℂ) (i i' : Fin m) :
    fourMoment (bipMatrix h) (true, i) (true, i') = fourMoment (fun a b => h b a) i i' := by
  have := fourMoment_equiv (bipMatrix h) bipColourSwap (false, i) (false, i')
  have hfun : (fun u v => bipMatrix h (bipColourSwap u) (bipColourSwap v)) =
      bipMatrix (fun a b => h b a) := by
    funext u v; exact bipMatrix_swap h u v
  rw [hfun, fourMoment_bipMatrix_false] at this
  exact this.symm

/-- **The gadget matrix of the bipartisation is hard.** Let `H` be a matrix of
order `m` over an exact presented field with `H(a,b)^N = 1` (`N > 0`) and
`Σ_c H(a,c) H(b,c)^{N-1} = m [a = b]`. Suppose that for some rows `a`, `b`, `x`
the product `H_a ∘ H_b^{N-1} ∘ H_x` is not a multiple of a row, or that for some
columns `a`, `b`, `x` the product of the columns is not a multiple of a column.
Then, for any numbering `e` of the colours of `bip(H)`, the gadget matrix of
`k44Bundle (N - 1)` is hard on all graphs. -/
theorem rootHadamard_bipMatrix_gadget_hard {m N : ℕ} {d n : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (e : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (gadgetMatrix (fun i i' => bipMatrix H (e i) (e i')) (k44Bundle (N - 1))) := by
  set j := presentationComplexEmbedding P
  set h : Fin m → Fin m → ℂ := fun u v => j (H u v)
  -- `N ≠ 1`: for `N = 1` every product is the row of ones.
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
  -- The minor on the shore where the failure lives.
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
  refine graphMatrixStructuredTuringHard_of_real_minor P _ j F hG
    (fun c c' => fourMoment_comm _ c c') (fun c c' => fourMoment_nonneg _ c c') r s
    (by rw [hrr, hself]; exact hd) hpos ?_
  rw [hrr, hss, hself, hself, show F s r = F r s from fourMoment_comm _ s r]
  nlinarith

/-- **The bipartisation of a Hadamard matrix of roots of unity is hard on all
graphs.** For `H` as in `rootHadamard_bipMatrix_gadget_hard` (entries roots of
unity of order dividing `N`, orthogonal rows, and three rows or three columns
whose product is not a multiple of a row or column), and any numbering `e` of
the `2m` colours of `bip(H) = [[0, H], [Hᵀ, 0]]`, the problem of `bip(H)` on all
graphs is hard under adaptive exact reductions. -/
theorem rootHadamard_bipMatrix_graphMatrixHard {m N : ℕ} {d n : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (e : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix H (e i) (e i')) :=
  graphMatrixStructuredTuringHard_of_gadget (P.graphDomain n) _ (k44Bundle (N - 1))
    (rootHadamard_bipMatrix_gadget_hard P H hN hroot hhad hfail e)

/-- **The same on bipartite multigraphs.** Under the hypotheses of
`rootHadamard_bipMatrix_graphMatrixHard`, the problem of `bip(H)` on bipartite
multigraphs is hard under adaptive exact reductions. -/
theorem rootHadamard_bipMatrix_bipartiteGraphMatrixHard {m N : ℕ} {d n : ℕ}
    (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ∨
      (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ (N - 1) * H c x = l * H c y))
    (e : Fin n ≃ Bool × Fin m) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix H (e i) (e i')) :=
  bipartiteGraphMatrixHard_of_gadget (P.graphDomain n) _ (k44Bundle (N - 1)) k44Side
    (by decide) (by decide) (k44Bundle_bipartite (N - 1))
    (rootHadamard_bipMatrix_gadget_hard P H hN hroot hhad hfail e)

/-- **The case `N = 4` for the bipartisation.** For a Hadamard matrix `H` of
fourth roots of unity (`H(a,b)⁴ = 1`, `Σ_c H(a,c) H(b,c)³ = m [a = b]`), not
assumed symmetric, with three rows or three columns whose product
`H_a ∘ H_b³ ∘ H_x` is not a multiple of a row (of a column), the problem of
`bip(H)` on all graphs is hard under adaptive exact reductions. -/
theorem fourthRootHadamard_bipMatrix_graphMatrixHard {m d n : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hroot : ∀ a b, H a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ 3 = if a = b then (m : P.K) else 0)
    (hfail : (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ 3 * H x c = l * H y c) ∨
      (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ 3 * H c x = l * H c y))
    (e : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix H (e i) (e i')) :=
  rootHadamard_bipMatrix_graphMatrixHard (N := 4) P H (by norm_num) hroot hhad hfail e

/-- **The case `N = 4` for the bipartisation, on bipartite multigraphs.** -/
theorem fourthRootHadamard_bipMatrix_bipartiteGraphMatrixHard {m d n : ℕ} (P : Presentation d)
    (H : Matrix (Fin m) (Fin m) P.K) (hroot : ∀ a b, H a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ 3 = if a = b then (m : P.K) else 0)
    (hfail : (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ 3 * H x c = l * H y c) ∨
      (∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H c a * H c b ^ 3 * H c x = l * H c y))
    (e : Fin n ≃ Bool × Fin m) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix H (e i) (e i')) :=
  rootHadamard_bipMatrix_bipartiteGraphMatrixHard (N := 4) P H (by norm_num) hroot hhad hfail e

end SymPlGH.Paper.AllGraphs
