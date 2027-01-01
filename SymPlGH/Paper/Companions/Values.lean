module

public import SymPlGH.Paper.Companions.Graphs
public import SymPlGH.Paper.Companions.CharacterTable

@[expose] public section

attribute [local simp] Function.swap

/-!
# Values of twinned Hadamard matrices on the witness multigraphs

Let `D` be a multiple of the orders of all phases and of all entries of the Hadamard factor of
a twinned Hadamard matrix. On a graph in which every degree is a multiple of `D` the phases
drop out. For the nonbipartite kind, `D` parallel edges have the value `q² c^D` with `q` the
number of colours. For the bipartite kind, with the block `B` on `l` rows and `r` columns, the
problem is that of `bip(B)`; `D` parallel edges have the value `2 l r c^D`, and if the Hadamard
factor is the character table of a group with `m'` elements, with `t` and `t'` twins in a class
on the two sides, the cycle with the multiplicities `j`, `D - j`, `j`, `D - j` has the value
`2 c^(2D) t² t'² m'² ∑_{χ₀, χ₁} [(χ₀ / χ₁)^j = 1]`.
-/

namespace SymPlGH.Paper.Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.OrderEight

/-! ### Common exponents -/

/-- Finitely many roots of unity have a common positive exponent. -/
theorem exists_pow_eq_one {ι : Type} [Fintype ι] (f : ι → Qbar) (hf : ∀ i, IsRootOfUnity (f i)) :
    ∃ N, 0 < N ∧ ∀ i, f i ^ N = 1 := by
  choose n hn hpow using hf
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => hn i, fun i => ?_⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [hd, pow_mul, hpow, one_pow]

theorem pow_eq_one_of_dvd {z : Qbar} {N D : ℕ} (hz : z ^ N = 1) (h : N ∣ D) : z ^ D = 1 := by
  obtain ⟨d, rfl⟩ := h
  rw [pow_mul, hz, one_pow]

/-- Summing over colours grouped in classes of `t` twins. -/
theorem sum_comp_class {R : Type} [AddCommMonoid R] {n N : ℕ} (cls : Fin n → Fin N) {t : ℕ}
    (hcard : ∀ k, Fintype.card {x // cls x = k} = t) (f : Fin N → R) :
    ∑ x, f (cls x) = t • ∑ k, f k := by
  rw [← Fintype.sum_fiberwise cls (fun x => f (cls x)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun x _ => congrArg f x.2), Finset.sum_const, Finset.card_univ,
    hcard]

theorem card_eq_of_class {n N : ℕ} (cls : Fin n → Fin N) {t : ℕ}
    (hcard : ∀ k, Fintype.card {x // cls x = k} = t) : n = t * N := by
  have h := sum_comp_class cls hcard (fun _ => (1 : ℕ))
  simpa [mul_comm] using h

/-- Summing a function of four classes over the colours: the factor `t² t'²`. -/
theorem sum_comp_class₄ {n N n' N' : ℕ} (cls : Fin n → Fin N) (cls' : Fin n' → Fin N')
    {t t' : ℕ} (hcard : ∀ k, Fintype.card {x // cls x = k} = t)
    (hcard' : ∀ k, Fintype.card {x // cls' x = k} = t')
    (F : Fin N → Fin N → Fin N' → Fin N' → Qbar) :
    ∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁, F (cls x₀) (cls x₁) (cls' y₀) (cls' y₁) =
      (t * t * t' * t' : Qbar) * ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, F a₀ a₁ b₀ b₁ := by
  have e : ∀ {n N : ℕ} (c : Fin n → Fin N) {t : ℕ}, (∀ k, Fintype.card {x // c x = k} = t) →
      ∀ f : Fin N → Qbar, ∑ x, f (c x) = (t : Qbar) * ∑ k, f k := by
    intro n N c t h f
    rw [sum_comp_class c h f, nsmul_eq_mul]
  have e4 : ∀ a₀ a₁ b₀, ∑ y₁, F a₀ a₁ b₀ (cls' y₁) = t' * ∑ b₁, F a₀ a₁ b₀ b₁ :=
    fun _ _ _ => e cls' hcard' _
  have e3 : ∀ a₀ a₁, ∑ y₀, ∑ b₁, F a₀ a₁ (cls' y₀) b₁ = t' * ∑ b₀, ∑ b₁, F a₀ a₁ b₀ b₁ :=
    fun _ _ => e cls' hcard' (fun b₀ => ∑ b₁, F _ _ b₀ b₁)
  have e2 : ∀ a₀, ∑ x₁, ∑ b₀, ∑ b₁, F a₀ (cls x₁) b₀ b₁ = t * ∑ a₁, ∑ b₀, ∑ b₁, F a₀ a₁ b₀ b₁ :=
    fun _ => e cls hcard (fun a₁ => ∑ b₀, ∑ b₁, F _ a₁ b₀ b₁)
  have e1 : ∑ x₀, ∑ a₁, ∑ b₀, ∑ b₁, F (cls x₀) a₁ b₀ b₁ =
      t * ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, F a₀ a₁ b₀ b₁ :=
    e cls hcard (fun a₀ => ∑ a₁, ∑ b₀, ∑ b₁, F a₀ a₁ b₀ b₁)
  simp_rw [e4, ← Finset.mul_sum, e3, ← Finset.mul_sum, e2, ← Finset.mul_sum, e1]
  ring

/-- Exchanging two double sums. -/
theorem sum_comm₂₂ {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → Qbar) :
    ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, f a₀ a₁ b₀ b₁ = ∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, f a₀ a₁ b₀ b₁ := by
  calc ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, f a₀ a₁ b₀ b₁ = ∑ a₀, ∑ b₀, ∑ a₁, ∑ b₁, f a₀ a₁ b₀ b₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₀, ∑ a₀, ∑ a₁, ∑ b₁, f a₀ a₁ b₀ b₁ := Finset.sum_comm
    _ = ∑ b₀, ∑ a₀, ∑ b₁, ∑ a₁, f a₀ a₁ b₀ b₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, f a₀ a₁ b₀ b₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! ### The value of `bip(B)` on the witness graphs -/

section Block

variable {L R : Type} [Fintype L] [Fintype R]

/-- `bip(B)` on `k ≥ 1` parallel edges: `2 ∑ B(x, y)^k`. -/
theorem partitionFunction_blockTable_bundleGraph (B : Matrix L R Qbar) {k : ℕ} (hk : k ≠ 0) :
    partitionFunction (bundleGraph k) (blockTable B) = 2 * ∑ x, ∑ y, B x y ^ k := by
  rw [partitionFunction_bundleGraph', Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, blockTable, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_pow hk, Finset.sum_const_zero, zero_add, add_zero,
    Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun y x => B x y ^ k)]
  ring

/-- `bip(B)` on the cycle with the multiplicities `j`, `D - j`, `j`, `D - j`: the two ways of
naming the sides. -/
theorem partitionFunction_blockTable_cycleGraph (B : Matrix L R Qbar) {j D : ℕ} (hj : j ≠ 0)
    (hjD : D - j ≠ 0) :
    partitionFunction (cycleGraph j D) (blockTable B) =
      (∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁,
        B x₀ y₀ ^ j * B x₁ y₀ ^ (D - j) * B x₁ y₁ ^ j * B x₀ y₁ ^ (D - j)) +
      ∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁,
        B y₀ x₀ ^ j * B y₀ x₁ ^ (D - j) * B y₁ x₁ ^ j * B y₁ x₀ ^ (D - j) := by
  rw [partitionFunction_cycleGraph]
  simp only [Fintype.sum_sum_type, blockTable, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_pow hj, zero_pow hjD, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, Matrix.transpose_apply]

end Block

/-! ### The phases drop out -/

/-- With `j + d = D`, the cycle's product of four entries of a twinned block. -/
theorem cycle_term (c α₀ α₁ β₀ β₁ h₀₀ h₁₀ h₁₁ h₀₁ : Qbar) (j d : ℕ) :
    (c * α₀ * β₀ * h₀₀) ^ j * (c * α₁ * β₀ * h₁₀) ^ d * (c * α₁ * β₁ * h₁₁) ^ j *
        (c * α₀ * β₁ * h₀₁) ^ d =
      (c ^ (j + d)) ^ 2 * α₀ ^ (j + d) * α₁ ^ (j + d) * β₀ ^ (j + d) * β₁ ^ (j + d) *
        (h₀₀ ^ j * h₁₀ ^ d * h₁₁ ^ j * h₀₁ ^ d) := by
  ring

/-- With `j + d = D`, the other naming of the sides. -/
theorem cycle_term' (c α₀ α₁ β₀ β₁ h₀₀ h₀₁ h₁₁ h₁₀ : Qbar) (j d : ℕ) :
    (c * α₀ * β₀ * h₀₀) ^ j * (c * α₀ * β₁ * h₀₁) ^ d * (c * α₁ * β₁ * h₁₁) ^ j *
        (c * α₁ * β₀ * h₁₀) ^ d =
      (c ^ (j + d)) ^ 2 * α₀ ^ (j + d) * α₁ ^ (j + d) * β₀ ^ (j + d) * β₁ ^ (j + d) *
        (h₀₀ ^ j * h₁₀ ^ d * h₁₁ ^ j * h₀₁ ^ d) := by
  ring

/-! ### Character sums on the cycle -/

/-- The product of the four entries of a Hadamard factor on the cycle:
`H(a₀, b₀)^j H(a₁, b₀)^d H(a₁, b₁)^j H(a₀, b₁)^d`. -/
noncomputable def cycleCore {n : ℕ} (H : Matrix (Fin n) (Fin n) Qbar) (j d : ℕ) (a₀ a₁ b₀ b₁ : Fin n) : Qbar :=
  H a₀ b₀ ^ j * H a₁ b₀ ^ d * H a₁ b₁ ^ j * H a₀ b₁ ^ d

section Characters

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) Qbar} {Ξ : Type} [CommGroup Ξ] {σ : Fin n ≃ Ξ}
  {χ : Fin n ≃ (Ξ →* Qbarˣ)}

/-- For a unit `v` with `v^(j + d) = 1`, `v^d` is the inverse of `v^j`. -/
theorem val_pow_eq_inv {v : Qbarˣ} {j d : ℕ} (hv : (v : Qbar) ^ (j + d) = 1) :
    (v : Qbar) ^ d = ((v ^ j)⁻¹ : Qbarˣ) := by
  have hv' : v ^ (j + d) = 1 := Units.ext (by simpa using hv)
  have : v ^ d = (v ^ j)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, add_comm, hv']
  rw [← this, Units.val_pow_eq_pow_val]

open Classical in
/-- The character sum of the cycle: for a Hadamard character table whose entries satisfy
`z^(j + d) = 1`,
`∑_{k₀, k₁} H(a₀, k₀)^j H(a₁, k₀)^d H(a₁, k₁)^j H(a₀, k₁)^d = n² [(χ_{a₀} / χ_{a₁})^j = 1]`. -/
theorem sum_cycle_characters (hH : IsButsonHadamard H) (hχ : ∀ i k, H i k = (χ i (σ k) : Qbar))
    {j d : ℕ} (hD : ∀ a b, H a b ^ (j + d) = 1) (a₀ a₁ : Fin n) :
    ∑ k₀, ∑ k₁, cycleCore H j d a₀ a₁ k₀ k₁ =
      if (χ a₀ / χ a₁) ^ j = 1 then (n : Qbar) ^ 2 else 0 := by
  unfold cycleCore
  have h1 : ∀ b₀ b₁ k, H b₀ k ^ j * H b₁ k ^ d = ((((χ b₀ / χ b₁) ^ j) (σ k) : Qbarˣ) : Qbar) := by
    intro b₀ b₁ k
    have hv : ((χ b₁ (σ k) : Qbarˣ) : Qbar) ^ (j + d) = 1 := by rw [← hχ]; exact hD _ _
    rw [hχ, hχ, val_pow_eq_inv hv, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp only [MonoidHom.pow_apply, MonoidHom.div_apply, Units.val_pow_eq_pow_val,
      Units.val_div_eq_div_val]
    rw [div_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, div_eq_mul_inv]
  have hsplit : ∀ k₀ k₁, H a₀ k₀ ^ j * H a₁ k₀ ^ d * H a₁ k₁ ^ j * H a₀ k₁ ^ d =
      ((((χ a₀ / χ a₁) ^ j) (σ k₀) : Qbarˣ) : Qbar) *
        ((((χ a₁ / χ a₀) ^ j) (σ k₁) : Qbarˣ) : Qbar) := by
    intro k₀ k₁
    rw [← h1, ← h1]
    ring
  simp_rw [hsplit]
  rw [← Finset.sum_mul_sum, sum_character_eq hH hχ, sum_character_eq hH hχ]
  have hswap : ∀ f g : Ξ →* Qbarˣ, (f / g) ^ j = 1 → (g / f) ^ j = 1 := by
    intro f g h
    refine MonoidHom.ext fun x => ?_
    have hx := DFunLike.congr_fun h x
    simp only [MonoidHom.pow_apply, MonoidHom.div_apply, MonoidHom.one_apply] at hx ⊢
    rw [← inv_div, inv_pow, hx, inv_one]
  have hinv : (χ a₁ / χ a₀) ^ j = 1 ↔ (χ a₀ / χ a₁) ^ j = 1 := ⟨hswap _ _, hswap _ _⟩
  rw [hinv]
  split_ifs <;> simp [sq]

open Classical in
/-- Counting the pairs of characters with `(χ₀ / χ₁)^j = 1`. -/
theorem sum_pairs_characters (j : ℕ) (w : Qbar) :
    (∑ a₀ : Fin n, ∑ a₁ : Fin n, if (χ a₀ / χ a₁) ^ j = 1 then w else 0) =
      n * ∑ a : Fin n, if χ a ^ j = 1 then w else 0 := by
  rw [Finset.sum_comm]
  have h : ∀ a₁ : Fin n, (∑ a₀ : Fin n, if (χ a₀ / χ a₁) ^ j = 1 then w else 0) =
      ∑ a : Fin n, if χ a ^ j = 1 then w else 0 := by
    intro a₁
    let e : Fin n ≃ Fin n := (χ.trans (Equiv.mulRight (χ a₁))).trans χ.symm
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    simp [e]
  rw [Finset.sum_congr rfl fun a₁ _ => h a₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end Characters

end SymPlGH.Paper.Companions
