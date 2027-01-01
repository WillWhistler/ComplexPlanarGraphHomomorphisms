module

public import SymPlGH.Paper.AllGraphs.Hardness
public import SymPlGH.Paper.AllGraphs.FourthRoots

/-!
# Hadamard matrices of fourth roots of unity are hard on all graphs

Let `M` be a symmetric matrix of order `d` whose entries are fourth roots of
unity in an exact presented field (`1`, `-1`, `i`, `-i`), and which is Hadamard:
`Σ_c M(a,c) conj M(b,c) = d [a = b]`, with `conj z = z³`. Suppose some entrywise
product `M_a ∘ conj M_b ∘ M_x` of rows is not a multiple of a row. This is the
failure of the group condition of Cai, Chen and Lu, in the form that the
normalised matrix `F(x,y) = M(x,y) M(o,o) / (M(x,o) M(o,y))` has two rows whose
entrywise product is not a row (`fourthRootHadamard_graphMatrixHard_of_normalised`).
Then the problem of `M` on all graphs is hard under adaptive exact reductions.

The gadget is `K_{4,4}` with two terminals `a`, `b` on one side and inner vertices
`x`, `y` beside them; the edges at `b` and `y` are tripled towards two of the four
other vertices, and the edges at `a` and `x` towards the other two, so that each of
these vertices contributes `T = Σ_c M(a,c) conj M(b,c) M(x,c) conj M(y,c)` or its
conjugate. The gadget matrix is `Σ_{x,y} |T|⁴`, an integer matrix. Its diagonal
is `d⁵`, and the Parseval identity `Σ_y |T|² = d²` with `|T| ≤ d` makes the
entry at `(a, b)` lie strictly between `0` and `d⁵`. So the theorem of Bulatov and
Grohe applies.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix
open scoped BigOperators

/-! ## The gadget -/

/-- The multiplicity of the edge from the vertex `l` of the terminal side to the
vertex `r` of the other side: `1` from `a`, `x` to the first two and from `b`, `y`
to the last two, `3` otherwise. -/
def k44ConjMult (l r : Fin 4) : ℕ := if (l.val % 2 = 0) = (r.val < 2) then 1 else 3

/-- `K_{4,4}` with tripled edges: terminals `0`, `1`, inner vertices `2`, `3` on
their side, and four vertices on the other side. -/
def k44Conj : List (Fin (6 + 2) × Fin (6 + 2)) :=
  (List.ofFn fun l : Fin 4 => (List.ofFn fun r : Fin 4 =>
    List.replicate (k44ConjMult l r)
      ((Fin.castAdd 4 l : Fin (4 + 4)), (Fin.natAdd 4 r : Fin (4 + 4)))).flatten).flatten

theorem k44Conj_edgeWeight {R : Type*} [CommMonoid R] {d : ℕ} (A : Fin d → Fin d → R)
    (a b x y : Fin d) (c : Fin 4 → Fin d) :
    edgeWeight A k44Conj (Fin.cons a (Fin.cons b (Fin.cons x (Fin.cons y c)))) =
      ∏ l : Fin 4, ∏ r : Fin 4, A (![a, b, x, y] l) (c r) ^ k44ConjMult l r := by
  set τ : Fin (6 + 2) → Fin d := Fin.cons a (Fin.cons b (Fin.cons x (Fin.cons y c))) with hτ
  have hL : ∀ l : Fin 4, τ (Fin.castAdd 4 l : Fin (4 + 4)) = ![a, b, x, y] l := by
    intro l; fin_cases l <;> rfl
  have hR : ∀ r : Fin 4, τ (Fin.natAdd 4 r : Fin (4 + 4)) = c r := by
    intro r; fin_cases r <;> rfl
  simp only [edgeWeight, k44Conj, List.map_flatten, List.prod_flatten, List.map_ofFn,
    List.prod_ofFn, Function.comp_def, List.map_replicate, List.prod_replicate, hL, hR]

/-- **The gadget value.** `Σ_{x,y} (Σ_c A(a,c) A(b,c)³ A(x,c) A(y,c)³)²
(Σ_c A(a,c)³ A(b,c) A(x,c)³ A(y,c))²`. -/
theorem k44Conj_gadgetMatrix {R : Type*} [CommSemiring R] {d : ℕ} (A : Fin d → Fin d → R)
    (a b : Fin d) :
    gadgetMatrix A k44Conj a b = ∑ x, ∑ y,
      (∑ c, A a c * A b c ^ 3 * A x c * A y c ^ 3) ^ 2 *
        (∑ c, A a c ^ 3 * A b c * A x c ^ 3 * A y c) ^ 2 := by
  unfold gadgetMatrix
  rw [sum_fun_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_fun_succ]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [k44Conj_edgeWeight]
  rw [Finset.sum_congr rfl fun c _ => Finset.prod_comm]
  rw [← Fintype.prod_sum (fun (r : Fin 4) (c' : Fin d) =>
    ∏ l : Fin 4, A (![a, b, x, y] l) c' ^ k44ConjMult l r)]
  simp only [Fin.prod_univ_four, k44ConjMult]
  norm_num
  ring

/-! ## The integer gadget matrix -/

section Value

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- The terms `ζ_c = M(a,c) M(b,c)³ M(x,c) M(y,c)³`. -/
def conjTerm (M : Fin d → Fin d → K) (a b x y c : Fin d) : K :=
  M a c * M b c ^ 3 * M x c * M y c ^ 3

/-- `|T(a,b,x,y)|²` as an integer. -/
noncomputable def conjNorm (M : Fin d → Fin d → K) (a b x y : Fin d) : ℤ :=
  gaussNorm (conjTerm M a b x y)

/-- The integer gadget matrix `Σ_{x,y} |T(a,b,x,y)|⁴`. -/
noncomputable def conjMoment (M : Fin d → Fin d → K) (a b : Fin d) : ℤ :=
  ∑ x, ∑ y, conjNorm M a b x y ^ 2

variable {M : Fin d → Fin d → K}

omit [CharZero K] in
theorem pow_nine_of_pow_four {z : K} (h : z ^ 4 = 1) : z ^ 9 = z := by
  rw [show z ^ 9 = (z ^ 4) ^ 2 * z by ring, h]; ring

omit [CharZero K] in
theorem conjTerm_pow_four (hroot : ∀ a b, M a b ^ 4 = 1) (a b x y c : Fin d) :
    conjTerm M a b x y c ^ 4 = 1 := by
  unfold conjTerm
  rw [show (M a c * M b c ^ 3 * M x c * M y c ^ 3) ^ 4 =
    (M a c ^ 4) * (M b c ^ 4) ^ 3 * (M x c ^ 4) * (M y c ^ 4) ^ 3 by ring]
  simp [hroot]

omit [CharZero K] in
theorem conjTerm_cube (hroot : ∀ a b, M a b ^ 4 = 1) (a b x y c : Fin d) :
    conjTerm M a b x y c ^ 3 = M a c ^ 3 * M b c * M x c ^ 3 * M y c := by
  unfold conjTerm
  rw [show (M a c * M b c ^ 3 * M x c * M y c ^ 3) ^ 3 =
    M a c ^ 3 * M b c ^ 9 * M x c ^ 3 * M y c ^ 9 by ring,
    pow_nine_of_pow_four (hroot b c), pow_nine_of_pow_four (hroot y c)]

theorem conjNorm_cast (hroot : ∀ a b, M a b ^ 4 = 1) (a b x y : Fin d) :
    (conjNorm M a b x y : K) =
      (∑ c, M a c * M b c ^ 3 * M x c * M y c ^ 3) *
        ∑ c, M a c ^ 3 * M b c * M x c ^ 3 * M y c := by
  unfold conjNorm
  rw [gaussNorm_cast _ (conjTerm_pow_four hroot a b x y)]
  simp only [conjTerm_cube hroot]
  rfl

theorem gadgetMatrix_k44Conj_eq (hroot : ∀ a b, M a b ^ 4 = 1) (a b : Fin d) :
    gadgetMatrix M k44Conj a b = (conjMoment M a b : K) := by
  rw [k44Conj_gadgetMatrix]
  unfold conjMoment
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [conjNorm_cast hroot]
  ring

theorem conjNorm_self (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : K) else 0) (a x y : Fin d) :
    conjNorm M a a x y = if x = y then (d : ℤ) ^ 2 else 0 := by
  apply Int.cast_injective (α := K)
  rw [conjNorm_cast hroot]
  have h1 : ∑ c, M a c * M a c ^ 3 * M x c * M y c ^ 3 = ∑ c, M x c * M y c ^ 3 :=
    Finset.sum_congr rfl fun c _ => by
      rw [show M a c * M a c ^ 3 * M x c * M y c ^ 3 = M a c ^ 4 * (M x c * M y c ^ 3) by ring,
        hroot, one_mul]
  have h2 : ∑ c, M a c ^ 3 * M a c * M x c ^ 3 * M y c = ∑ c, M y c * M x c ^ 3 :=
    Finset.sum_congr rfl fun c _ => by
      rw [show M a c ^ 3 * M a c * M x c ^ 3 * M y c = M a c ^ 4 * (M y c * M x c ^ 3) by ring,
        hroot, one_mul]
  rw [h1, h2, hhad, hhad]
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · simp [hxy, Ne.symm hxy]

theorem conjMoment_self (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : K) else 0) (a : Fin d) :
    conjMoment M a a = (d : ℤ) ^ 5 := by
  unfold conjMoment
  simp only [conjNorm_self hroot hhad, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem conjNorm_swap (hroot : ∀ a b, M a b ^ 4 = 1) (a b x y : Fin d) :
    conjNorm M b a x y = conjNorm M a b y x := by
  unfold conjNorm
  rw [← gaussNorm_pow_three _ (conjTerm_pow_four hroot a b y x)]
  congr 1
  funext c
  rw [conjTerm_cube hroot]
  unfold conjTerm
  ring

theorem conjMoment_comm (hroot : ∀ a b, M a b ^ 4 = 1) (a b : Fin d) :
    conjMoment M a b = conjMoment M b a := by
  unfold conjMoment
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [conjNorm_swap hroot b a x y]

omit [CharZero K] in
theorem conjMoment_nonneg (a b : Fin d) : 0 ≤ conjMoment M a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The Parseval identity `Σ_y |T(a,b,x,y)|² = d²`. -/
theorem sum_conjNorm (hsymm : ∀ a b, M a b = M b a) (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : K) else 0) (a b x : Fin d) :
    ∑ y, conjNorm M a b x y = (d : ℤ) ^ 2 := by
  apply Int.cast_injective (α := K)
  push_cast
  simp only [conjNorm_cast hroot]
  set w : Fin d → K := fun c => M a c * M b c ^ 3 * M x c
  have hw : ∀ c, w c * w c ^ 3 = 1 := fun c => by
    simp only [w]
    rw [show M a c * M b c ^ 3 * M x c * (M a c * M b c ^ 3 * M x c) ^ 3 =
      M a c ^ 4 * (M b c ^ 4) ^ 3 * M x c ^ 4 by ring]
    simp [hroot]
  calc ∑ y, (∑ c, M a c * M b c ^ 3 * M x c * M y c ^ 3) *
        ∑ c, M a c ^ 3 * M b c * M x c ^ 3 * M y c
      = ∑ y, ∑ c, ∑ c', w c * w c' ^ 3 * (M c' y * M c y ^ 3) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        simp only [w]
        rw [hsymm c' y, hsymm c y, show (M a c' * M b c' ^ 3 * M x c') ^ 3 =
          M a c' ^ 3 * M b c' ^ 9 * M x c' ^ 3 by ring, pow_nine_of_pow_four (hroot b c')]
        ring
    _ = ∑ c, ∑ c', w c * w c' ^ 3 * ∑ y, M c' y * M c y ^ 3 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ _c : Fin d, (d : K) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hhad, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          hw, one_mul]
    _ = (d : K) ^ 2 := by simp; ring

theorem conjNorm_le (hroot : ∀ a b, M a b ^ 4 = 1) (a b x y : Fin d) :
    conjNorm M a b x y ≤ (d : ℤ) ^ 2 := by
  have := gaussNorm_le (conjTerm M a b x y) (conjTerm_pow_four hroot a b x y)
  simpa [conjNorm] using this

theorem conjNorm_lt (hroot : ∀ a b, M a b ^ 4 = 1) (a b x y : Fin d)
    (hw : ∀ l : K, ¬ ∀ c, M a c * M b c ^ 3 * M x c = l * M y c) :
    conjNorm M a b x y < (d : ℤ) ^ 2 := by
  refine lt_of_le_of_ne (conjNorm_le hroot a b x y) fun h => ?_
  obtain ⟨l, hl⟩ := eq_const_of_gaussNorm_eq (conjTerm M a b x y)
    (conjTerm_pow_four hroot a b x y) (by simpa [conjNorm] using h)
  apply hw l
  intro c
  have := hl c
  unfold conjTerm at this
  calc M a c * M b c ^ 3 * M x c = M a c * M b c ^ 3 * M x c * M y c ^ 3 * M y c := by
        rw [show M a c * M b c ^ 3 * M x c * M y c ^ 3 * M y c =
          M a c * M b c ^ 3 * M x c * M y c ^ 4 by ring, hroot, mul_one]
    _ = l * M y c := by rw [this]

theorem conjNorm_pos (hroot : ∀ a b, M a b ^ 4 = 1) (a b : Fin d) :
    conjNorm M a b b a = (d : ℤ) ^ 2 := by
  apply Int.cast_injective (α := K)
  rw [conjNorm_cast hroot]
  have h1 : ∀ c, M a c * M b c ^ 3 * M b c * M a c ^ 3 = 1 := fun c => by
    rw [show M a c * M b c ^ 3 * M b c * M a c ^ 3 = M a c ^ 4 * M b c ^ 4 by ring, hroot, hroot,
      one_mul]
  have h2 : ∀ c, M a c ^ 3 * M b c * M b c ^ 3 * M a c = 1 := fun c => by
    rw [show M a c ^ 3 * M b c * M b c ^ 3 * M a c = M a c ^ 4 * M b c ^ 4 by ring, hroot, hroot,
      one_mul]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **The integer gadget matrix has a nonzero minor.** If `M_a ∘ conj M_b ∘ M_x`
is not a multiple of a row, the entry at `(a, b)` lies strictly between `0` and
the diagonal value `d⁵`. -/
theorem conjMoment_minor (hsymm : ∀ a b, M a b = M b a) (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : K) else 0) (a b x : Fin d)
    (hw : ∀ (y : Fin d) (l : K), ¬ ∀ c, M a c * M b c ^ 3 * M x c = l * M y c) :
    0 < conjMoment M a b ∧ conjMoment M a b < (d : ℤ) ^ 5 := by
  have hd : 0 < d := Fin.pos a
  constructor
  · unfold conjMoment
    have hinner : ∀ x', 0 ≤ ∑ y, conjNorm M a b x' y ^ 2 := fun x' =>
      Finset.sum_nonneg fun y _ => by positivity
    calc (0 : ℤ) < ((d : ℤ) ^ 2) ^ 2 := by positivity
      _ = conjNorm M a b b a ^ 2 := by rw [conjNorm_pos hroot]
      _ ≤ ∑ y, conjNorm M a b b y ^ 2 :=
          Finset.single_le_sum (f := fun y => conjNorm M a b b y ^ 2)
            (fun y _ => by positivity) (Finset.mem_univ a)
      _ ≤ ∑ x', ∑ y, conjNorm M a b x' y ^ 2 :=
          Finset.single_le_sum (f := fun x' => ∑ y, conjNorm M a b x' y ^ 2)
            (fun x' _ => hinner x') (Finset.mem_univ b)
  · have hnn : ∀ x' y, 0 ≤ conjNorm M a b x' y := fun x' y => gaussNorm_nonneg _
    have hle : ∀ x', ∑ y, conjNorm M a b x' y ^ 2 ≤ (d : ℤ) ^ 4 := by
      intro x'
      calc ∑ y, conjNorm M a b x' y ^ 2 ≤ ∑ y, (d : ℤ) ^ 2 * conjNorm M a b x' y := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (conjNorm_le hroot a b x' y) (hnn x' y)
        _ = (d : ℤ) ^ 4 := by rw [← Finset.mul_sum, sum_conjNorm hsymm hroot hhad]; ring
    have hlt : ∑ y, conjNorm M a b x y ^ 2 < (d : ℤ) ^ 4 := by
      have hsome : ∃ y, 0 < conjNorm M a b x y := by
        by_contra h
        push Not at h
        have := sum_conjNorm hsymm hroot hhad a b x
        have hz : ∀ y, conjNorm M a b x y = 0 := fun y => le_antisymm (h y) (hnn x y)
        simp only [hz, Finset.sum_const_zero] at this
        have : (0 : ℤ) < (d : ℤ) ^ 2 := by positivity
        omega
      obtain ⟨y₀, hy₀⟩ := hsome
      calc ∑ y, conjNorm M a b x y ^ 2 < ∑ y, (d : ℤ) ^ 2 * conjNorm M a b x y := by
            apply Finset.sum_lt_sum
            · intro y _
              rw [sq]
              exact mul_le_mul_of_nonneg_right (conjNorm_le hroot a b x y) (hnn x y)
            · refine ⟨y₀, Finset.mem_univ _, ?_⟩
              rw [sq]
              exact mul_lt_mul_of_pos_right (conjNorm_lt hroot a b x y₀ (hw y₀)) hy₀
        _ = (d : ℤ) ^ 4 := by rw [← Finset.mul_sum, sum_conjNorm hsymm hroot hhad]; ring
    unfold conjMoment
    calc ∑ x', ∑ y, conjNorm M a b x' y ^ 2 < ∑ _x' : Fin d, (d : ℤ) ^ 4 :=
          Finset.sum_lt_sum (fun x' _ => hle x') ⟨x, Finset.mem_univ _, hlt⟩
      _ = (d : ℤ) ^ 5 := by simp; ring

end Value

/-! ## Hardness -/

/-- **Hadamard matrices of fourth roots of unity are hard on all graphs.** Let
`M` be a symmetric matrix of order `d` over an exact presented field, with
`M(a,b)⁴ = 1` and `Σ_c M(a,c) M(b,c)³ = d [a = b]`. If for some rows `a`, `b`, `x`
the entrywise product `M_a ∘ M_b³ ∘ M_x` is not a multiple of any row, then the
problem of `M` on all graphs is hard under adaptive exact reductions. -/
theorem fourthRootHadamard_graphMatrixHard {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (hsymm : ∀ a b, M a b = M b a)
    (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : P.K) else 0)
    (hfail : ∃ a b x : Fin d, ∀ (y : Fin d) (l : P.K),
      ¬ ∀ c, M a c * M b c ^ 3 * M x c = l * M y c) :
    GraphMatrixStructuredTuringHard P M := by
  have : CharZero P.K := algebraRat.charZero P.K
  obtain ⟨a, b, x, hw⟩ := hfail
  have hd : 0 < d := Fin.pos a
  obtain ⟨hpos, hlt⟩ := conjMoment_minor hsymm hroot hhad a b x hw
  have hself := conjMoment_self hroot hhad
  have hN := graphMatrixStructuredTuringHard_of_integer_minor P (conjMoment M)
    (conjMoment_comm hroot) conjMoment_nonneg a b
    (by rw [hself]; positivity) hpos.ne'
    (by
      rw [hself, hself, conjMoment_comm hroot b a]
      have : (0 : ℤ) < (d : ℤ) ^ 5 := by positivity
      nlinarith)
  apply graphMatrixStructuredTuringHard_of_gadget P M k44Conj
  have heq : (fun i j => (conjMoment M i j : P.K)) = gadgetMatrix M k44Conj := by
    funext i j
    exact (gadgetMatrix_k44Conj_eq hroot i j).symm
  exact graphMatrixStructuredTuringHard_congr P heq hN

/-- The normalised matrix `F(x,y) = M(x,y) M(o,o) / (M(x,o) M(o,y))` at a colour `o`. -/
noncomputable def normalisedAt {K : Type*} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (o x y : Fin d) : K :=
  M x y * M o o / (M x o * M o y)

/-- If every product `M_u ∘ M_o³ ∘ M_v` is a multiple of a row, the rows of the
normalised matrix at `o` are closed under entrywise products. -/
theorem normalisedAt_mul_of_rowMultiple {K : Type*} [Field K] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) K} (hroot : ∀ a b, M a b ^ 4 = 1) (o u v y : Fin d) (l : K)
    (hl : ∀ c, M u c * M o c ^ 3 * M v c = l * M y c) (c : Fin d) :
    normalisedAt M o u c * normalisedAt M o v c = normalisedAt M o y c := by
  have hne : ∀ a b, M a b ≠ 0 := fun a b h => by simpa [h] using hroot a b
  have e : ∀ c, M u c * M v c = l * M y c * M o c := fun c => by
    have := hl c
    calc M u c * M v c = M u c * M o c ^ 3 * M v c * M o c := by
          rw [show M u c * M o c ^ 3 * M v c * M o c = M u c * M v c * M o c ^ 4 by ring,
            hroot, mul_one]
      _ = l * M y c * M o c := by rw [this]
  unfold normalisedAt
  rw [div_mul_div_comm, div_eq_div_iff (by simp [hne]) (by simp [hne])]
  linear_combination (M o o ^ 2 * M y o * M o c) * e c -
    (M y c * M o o * M o c ^ 2) * e o

/-- **The same, with the group condition at a normalisation.** If at some colour
`o` the normalised matrix `F(x,y) = M(x,y) M(o,o) / (M(x,o) M(o,y))` has two rows
whose entrywise product is not a row, the problem of `M` on all graphs is hard. -/
theorem fourthRootHadamard_graphMatrixHard_of_normalised {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (hsymm : ∀ a b, M a b = M b a)
    (hroot : ∀ a b, M a b ^ 4 = 1)
    (hhad : ∀ a b, ∑ c, M a c * M b c ^ 3 = if a = b then (d : P.K) else 0)
    (hfail : ∃ o u v : Fin d, ∀ w : Fin d,
      (fun c => normalisedAt M o u c * normalisedAt M o v c) ≠ fun c => normalisedAt M o w c) :
    GraphMatrixStructuredTuringHard P M := by
  obtain ⟨o, u, v, huv⟩ := hfail
  refine fourthRootHadamard_graphMatrixHard P M hsymm hroot hhad ⟨u, o, v, fun y l hl => ?_⟩
  exact huv y (funext fun c => normalisedAt_mul_of_rowMultiple hroot o u v y l hl c)

end SymPlGH.Paper.AllGraphs
