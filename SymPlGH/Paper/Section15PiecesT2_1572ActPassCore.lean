module

public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces

/-!
# The passages of a lift commute with the action of `𝖠₀^♮` on a piece: the matrix identities

The relation (15.actpass) at the level of the bundles is the naturality of the slices `B_l` of the action of the lift
of `𝖠₀` for the passage `P = R̲_{X,Vᵛ V}` of a bundle through the doubled wire, with the line `c = R̲_{X,𝖠₀}`:
`P (1 ⊗ B_x) = Σ_{x'} (B_{x'} ⊗ 1) P (c_{x' x} ⊗ 1)` (`PassReaderNatural P c B`). This file reads the relation from the
right, and proves the step of Lemma 15.75 that uses it: for a map `g` from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′` passed by the lift of
`𝖠₀` (`c_{X′,𝖠₀} (g ⊗ 1) = (1 ⊗ g) c_{X,𝖠₀}`, with `1 ⊗ g` carried past `𝖠₀` by the passage `c_𝖠` of `𝒩`), the operator
`Φ = (1 ⊗ P′) (g ⊗ 1) (1 ⊗ P)^*` commutes with `T_l ⊗ 1` for every operator `T_l = Σ_{l'} Ĉ_{l' l} ⊗ B_{l'}` by which an
element `η ⊗ l` of `𝖠₀^♮` acts, `Ĉ_{l' l}` the blocks of `c_𝖠^*`.

* `passageBlock_isometry`, `passageBlock_coisometry`, `line_rows_orthonormal`: the block forms of unitarity.
* `natural_conj_block`: **the naturality read from the right**: `Σ_a P_{a b}^* B_x P_{a b'} = Σ_y c̄_{(x,b'),(b,y)} B_y`.
* `passageBlock_adj_mul_natural`: `P_{x b}^* B_l = Σ_{b₀, x₁} c̄_{(l,b₀),(b,x₁)} B_{x₁} P_{x b₀}^*`.
* `zSlice`: the operator `T_l`; `conj_kron_one_eq_zSlice`: `c_V^* (B_l ⊗ 1) c_V = T_l` for a passage `c_V` of `𝒩`
  natural with the line `c_𝖠`.
* `passConj_comm_zSlice`: **`Φ (T_l ⊗ 1) = (T_l ⊗ 1) Φ`** (Lemma 15.75, the proof, the display: `Ψ` commutes with the
  action of the algebra of the piece).

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*; (15.actpass); Lemma 15.73 (T0c).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable {Z S U : Type} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]

/-- Four finite sums in the order `c d a b`. -/
theorem actPass_sum4_swap {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h : ∑ p : α × β, ∑ r : γ × δ, f p.1 p.2 r.1 r.2 = ∑ r : γ × δ, ∑ p : α × β, f p.1 p.2 r.1 r.2 :=
    Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- Three finite sums in the order `c a b`. -/
theorem actPass_sum3_rot {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  have h : ∑ p : α × β, ∑ c : γ, f p.1 p.2 c = ∑ c : γ, ∑ p : α × β, f p.1 p.2 c := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- `P^* P = 1` in blocks: `Σ_a P_{a b}^* P_{a c} = δ_{b c}`. -/
theorem passageBlock_isometry (P : Matrix (S × U) (U × S) ℂ) (hP : Pᴴ * P = 1) (b c : U) :
    ∑ a, (passageBlock P a b)ᴴ * passageBlock P a c = if b = c then 1 else 0 := by
  ext s s'
  have h := congrFun (congrFun hP (b, s)) (c, s')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq] at h
  rw [Finset.sum_comm] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [h]
  by_cases hbc : b = c
  · subst hbc; simp [Matrix.one_apply]
  · simp [hbc]

/-- `P P^* = 1` in blocks: `Σ_b P_{a b} P_{x b}^* = δ_{a x}`. -/
theorem passageBlock_coisometry (P : Matrix (S × U) (U × S) ℂ) (hP : P * Pᴴ = 1) (a x : U) :
    ∑ b, passageBlock P a b * (passageBlock P x b)ᴴ = if a = x then 1 else 0 := by
  ext s s'
  have h := congrFun (congrFun hP (s, a)) (s', x)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [h]
  by_cases hax : a = x
  · subst hax; simp [Matrix.one_apply, and_comm]
  · simp [hax]

/-- `c c^* = 1` for a line: its rows are orthonormal. -/
theorem line_rows_orthonormal (cr : Matrix (Z × U) (U × Z) ℂ) (hcr : cr * crᴴ = 1) (x' x'' : Z) (b b'' : U) :
    ∑ c, ∑ x, cr (x', b) (c, x) * star (cr (x'', b'') (c, x)) = if x' = x'' ∧ b = b'' then 1 else 0 := by
  have h := congrFun (congrFun hcr (x', b)) (x'', b'')
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq] using h

/-- **The naturality of a reader read from the right**: from `P_{a c} B_x = Σ_{b, x'} c_{(x',b),(c,x)} B_{x'} P_{a b}`
and the unitarity of `P` and `c`, `Σ_a P_{a b₀}^* B_x P_{a b} = Σ_y c̄_{(x,b),(b₀,y)} B_y`. -/
theorem natural_conj_block (P : Matrix (S × U) (U × S) ℂ) (cr : Matrix (Z × U) (U × Z) ℂ) (B : Z → Matrix S S ℂ)
    (hnat : PassReaderNatural P cr B) (hP : Pᴴ * P = 1) (hcr : cr * crᴴ = 1) (b₀ b : U) (x : Z) :
    ∑ a, (passageBlock P a b₀)ᴴ * B x * passageBlock P a b = ∑ y, star (cr (x, b) (b₀, y)) • B y := by
  set Mb : U → Z → U → Matrix S S ℂ := fun b₀ x' b => ∑ a, (passageBlock P a b₀)ᴴ * B x' * passageBlock P a b
    with hMb
  have key : ∀ c y, (if b₀ = c then B y else 0) = ∑ b', ∑ x', cr (x', b') (c, y) • Mb b₀ x' b' := by
    intro c y
    have e1 : (∑ a, (passageBlock P a b₀)ᴴ * passageBlock P a c) * B y = if b₀ = c then B y else 0 := by
      rw [passageBlock_isometry P hP]
      split_ifs <;> simp
    rw [← e1, Finset.sum_mul]
    have e2 : ∀ a, (passageBlock P a b₀)ᴴ * passageBlock P a c * B y =
        ∑ b', ∑ x', cr (x', b') (c, y) • ((passageBlock P a b₀)ᴴ * B x' * passageBlock P a b') := by
      intro a
      rw [Matrix.mul_assoc, hnat a c y, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_assoc]
      rfl
    simp only [e2, hMb, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_comm]
  calc ∑ a, (passageBlock P a b₀)ᴴ * B x * passageBlock P a b = Mb b₀ x b := rfl
    _ = ∑ b', ∑ x', (if x' = x ∧ b' = b then (1 : ℂ) else 0) • Mb b₀ x' b' := by
        simp only [ite_smul, one_smul, zero_smul, ite_and]
        simp
    _ = ∑ b', ∑ x', (∑ c, ∑ y, cr (x', b') (c, y) * star (cr (x, b) (c, y))) • Mb b₀ x' b' := by
        simp only [line_rows_orthonormal cr hcr]
    _ = ∑ c, ∑ y, star (cr (x, b) (c, y)) • ∑ b', ∑ x', cr (x', b') (c, y) • Mb b₀ x' b' := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [actPass_sum4_swap]
        simp only [mul_comm]
    _ = ∑ c, ∑ y, star (cr (x, b) (c, y)) • (if b₀ = c then B y else 0) := by
        simp only [key]
    _ = ∑ y, star (cr (x, b) (b₀, y)) • B y := by
        simp only [smul_ite, smul_zero]
        rw [Finset.sum_comm]
        simp

/-- **The adjoint block of the passage carried past a slice**: `P_{x b}^* B_l = Σ_{b₀, x₁} c̄_{(l,b₀),(b,x₁)} B_{x₁}
P_{x b₀}^*`. -/
theorem passageBlock_adj_mul_natural (P : Matrix (S × U) (U × S) ℂ) (cr : Matrix (Z × U) (U × Z) ℂ)
    (B : Z → Matrix S S ℂ) (hnat : PassReaderNatural P cr B) (hP : Pᴴ * P = 1) (hP' : P * Pᴴ = 1)
    (hcr : cr * crᴴ = 1) (x b : U) (l : Z) :
    (passageBlock P x b)ᴴ * B l =
      ∑ b₀, ∑ x₁, star (cr (l, b₀) (b, x₁)) • (B x₁ * (passageBlock P x b₀)ᴴ) := by
  have e1 : (passageBlock P x b)ᴴ * B l =
      ∑ a, (passageBlock P a b)ᴴ * B l * ∑ b₀, passageBlock P a b₀ * (passageBlock P x b₀)ᴴ := by
    simp only [passageBlock_coisometry P hP', mul_ite, Matrix.mul_one, Matrix.mul_zero]
    simp
  rw [e1]
  simp only [Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  have e2 := natural_conj_block P cr B hnat hP hcr b b₀ l
  calc ∑ a, (passageBlock P a b)ᴴ * B l * (passageBlock P a b₀ * (passageBlock P x b₀)ᴴ)
      = (∑ a, (passageBlock P a b)ᴴ * B l * passageBlock P a b₀) * (passageBlock P x b₀)ᴴ := by
        rw [Finset.sum_mul]
        simp only [Matrix.mul_assoc]
    _ = ∑ x₁, star (cr (l, b₀) (b, x₁)) • (B x₁ * (passageBlock P x b₀)ᴴ) := by
        rw [e2, Finset.sum_mul]
        simp only [Matrix.smul_mul]

end Blocks

section Slices

variable {N Z S X X' : Type} [Fintype N] [DecidableEq N] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

theorem kron_finsum {A B C D ι : Type} [Fintype ι] (M : Matrix A B ℂ) (f : ι → Matrix C D ℂ) :
    M ⊗ₖ (∑ i, f i) = ∑ i, M ⊗ₖ f i := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem finsum_kron {A B C D ι : Type} [Fintype ι] (f : ι → Matrix A B ℂ) (M : Matrix C D ℂ) :
    (∑ i, f i) ⊗ₖ M = ∑ i, f i ⊗ₖ M := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The blocks of `c_𝖠^*`: `Ĉ_{l' l} (n, m) = c̄_{(l,m),(n,l')}`. -/
def zCoeff (c : Matrix (Z × N) (N × Z) ℂ) (l' l : Z) : Matrix N N ℂ :=
  Matrix.of fun n m => star (c (l, m) (n, l'))

/-- **The operator by which `η ⊗ l` of `𝖠₀^♮` acts on `𝒩 ⊗ Vᵛ V`**: `T_l = Σ_{l'} Ĉ_{l' l} ⊗ B_{l'}`, the slice `B_l`
with the numbering moved across the lift of `𝖠₀` by `c_𝖠^*`. -/
def zSlice (c : Matrix (Z × N) (N × Z) ℂ) (B : Z → Matrix S S ℂ) (l : Z) : Matrix (N × S) (N × S) ℂ :=
  ∑ l', zCoeff c l' l ⊗ₖ B l'

/-- **The slice passed through the numbering is `T_l`**: for a passage `c_V` of `𝒩` through the doubled wire natural
with the passage `c_𝖠` of `𝒩` through the lift of `𝖠₀`, `c_V^* (B_l ⊗ 1) c_V = T_l`. -/
theorem conj_kron_one_eq_zSlice (cV : Matrix (S × N) (N × S) ℂ) (cZ : Matrix (Z × N) (N × Z) ℂ)
    (B : Z → Matrix S S ℂ) (hnat : PassReaderNatural cV cZ B) (hV : cVᴴ * cV = 1) (hZ : cZ * cZᴴ = 1) (l : Z) :
    cVᴴ * (B l ⊗ₖ (1 : Matrix N N ℂ)) * cV = zSlice cZ B l := by
  ext ⟨n, s⟩ ⟨m, s₀⟩
  have h := congrFun (congrFun (natural_conj_block cV cZ B hnat hV hZ n m l) s) s₀
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [zSlice, zCoeff, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h]
  rw [Finset.sum_comm]

/-- The block `(y, x)` of an operator on `W ⊗ X` to `W ⊗ X′`. -/
def xBlock {W : Type} (Φ : Matrix (W × X') (W × X) ℂ) (y : X') (x : X) : Matrix W W ℂ :=
  Matrix.of fun p q => Φ (p, y) (q, x)

/-- The block `(y, x)` of a map from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′`, a matrix on `𝒩`. -/
def nBlock (g : Matrix (N × X') (N × X) ℂ) (y : X') (x : X) : Matrix N N ℂ :=
  Matrix.of fun n m => g (n, y) (m, x)

theorem xBlock_mul_kron_one_apply {W : Type} [Fintype W] [DecidableEq W] (Φ : Matrix (W × X') (W × X) ℂ)
    (T : Matrix W W ℂ) (p q : W) (y : X') (x : X) :
    (Φ * (T ⊗ₖ (1 : Matrix X X ℂ))) (p, y) (q, x) = (xBlock Φ y x * T) p q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, xBlock, Matrix.of_apply]

theorem xBlock_kron_one_mul_apply {W : Type} [Fintype W] [DecidableEq W] (Φ : Matrix (W × X') (W × X) ℂ)
    (T : Matrix W W ℂ) (p q : W) (y : X') (x : X) :
    ((T ⊗ₖ (1 : Matrix X' X' ℂ)) * Φ) (p, y) (q, x) = (T * xBlock Φ y x) p q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, xBlock, Matrix.of_apply]

theorem comm_kron_one_of_xBlock {W : Type} [Fintype W] [DecidableEq W] (Φ : Matrix (W × X') (W × X) ℂ)
    (T : Matrix W W ℂ) (h : ∀ y x, xBlock Φ y x * T = T * xBlock Φ y x) :
    Φ * (T ⊗ₖ (1 : Matrix X X ℂ)) = (T ⊗ₖ (1 : Matrix X' X' ℂ)) * Φ := by
  ext ⟨p, y⟩ ⟨q, x⟩
  rw [xBlock_mul_kron_one_apply, xBlock_kron_one_mul_apply, h]

/-- **The passage of `g` through the doubled wire, in blocks**: the block `(y, x)` of
`Φ = (1 ⊗ P′) (g ⊗ 1) (1 ⊗ P)^*` is `Σ_{b', b} g_{b' b} ⊗ P′_{y b'} P_{x b}^*`. -/
theorem xBlock_passConj (P : Matrix (S × X) (X × S) ℂ) (P' : Matrix (S × X') (X' × S) ℂ)
    (g : Matrix (N × X') (N × X) ℂ) (y : X') (x : X) :
    xBlock (((1 : Matrix N N ℂ) ⊗ₖ P').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (g ⊗ₖ (1 : Matrix S S ℂ)) *
        (((1 : Matrix N N ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))ᴴ) y x =
      ∑ b', ∑ b, nBlock g b' b ⊗ₖ (passageBlock P' y b' * (passageBlock P x b)ᴴ) := by
  ext ⟨n, s⟩ ⟨n₁, s₁⟩
  simp only [xBlock, nBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply,
    passageBlock, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, star_ite, star_one, star_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [actPass_sum3_rot]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- One finite sum moved past four. -/
theorem sum14_swap {α β γ δ ε M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    [AddCommMonoid M] (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  have h : ∑ a : α, ∑ r : β × γ × δ × ε, f a r.1 r.2.1 r.2.2.1 r.2.2.2 =
      ∑ r : β × γ × δ × ε, ∑ a : α, f a r.1 r.2.1 r.2.2.1 r.2.2.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- Two finite sums moved past three. -/
theorem sum23_swap {α β γ δ ε M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    [AddCommMonoid M] (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by
  have h : ∑ p : α × β, ∑ r : γ × δ × ε, f p.1 p.2 r.1 r.2.1 r.2.2 =
      ∑ r : γ × δ × ε, ∑ p : α × β, f p.1 p.2 r.1 r.2.1 r.2.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- Three finite sums moved past three. -/
theorem sum33_swap {α β γ δ ε ζ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    [Fintype ζ] [AddCommMonoid M] (f : α → β → γ → δ → ε → ζ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, f a b c d e z = ∑ d, ∑ e, ∑ z, ∑ a, ∑ b, ∑ c, f a b c d e z := by
  have h : ∑ p : α × β × γ, ∑ r : δ × ε × ζ, f p.1 p.2.1 p.2.2 r.1 r.2.1 r.2.2 =
      ∑ r : δ × ε × ζ, ∑ p : α × β × γ, f p.1 p.2.1 p.2.2 r.1 r.2.1 r.2.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- The map `g` carried past the lift of `𝖠₀`, entrywise: `Σ_{z₂, m, m₀} c̄_{(z₂,m),(n,z)} g_{(m,y),(m₀,b)}
c_{(z₂,m₀),(n₀,z₁)}`. -/
def slotConj (cZ : Matrix (Z × N) (N × Z) ℂ) (g : Matrix (N × X') (N × X) ℂ) (n : N) (z : Z) (y : X') (n₀ : N)
    (z₁ : Z) (b : X) : ℂ :=
  ∑ z₂, ∑ m, ∑ m₀, star (cZ (z₂, m) (n, z)) * g (m, y) (m₀, b) * cZ (z₂, m₀) (n₀, z₁)

/-- **The lift of `𝖠₀` passes `g`, entrywise**: `c_{X′,𝖠₀} (g ⊗ 1) = (1_𝖠 ⊗ g) c_{X,𝖠₀}`, `1_𝖠 ⊗ g` carried past the
lift by the passage `c_𝖠` of `𝒩`. -/
theorem liftPass_slot (cr : Matrix (Z × X) (X × Z) ℂ) (cr' : Matrix (Z × X') (X' × Z) ℂ)
    (cZ : Matrix (Z × N) (N × Z) ℂ) (g : Matrix (N × X') (N × X) ℂ)
    (h4 : ((1 : Matrix N N ℂ) ⊗ₖ cr').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (g ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((cZᴴ ⊗ₖ (1 : Matrix X' X' ℂ)) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (cZ ⊗ₖ (1 : Matrix X X ℂ))) *
        ((1 : Matrix N N ℂ) ⊗ₖ cr).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (n n₀ : N) (z z₀ : Z) (y : X') (x : X) :
    ∑ b', cr' (z, y) (b', z₀) * g (n, b') (n₀, x) =
      ∑ z₁, ∑ b, slotConj cZ g n z y n₀ z₁ b * cr (z₁, b) (x, z₀) := by
  have h := congrFun (congrFun h4 ((n, z), y)) ((n₀, x), z₀)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [slotConj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Finset.sum_comm]

/-- The coefficient of `B_{x₂} P′_{y b₁} P_{x b₀}^*` in `P′_{y b'} P_{x b}^* B_{l'}`. -/
def apCoeff (cr : Matrix (Z × X) (X × Z) ℂ) (cr' : Matrix (Z × X') (X' × Z) ℂ) (b' : X') (b : X) (l' x₂ : Z)
    (b₁ : X') (b₀ : X) : ℂ :=
  ∑ x₁, star (cr (l', b₀) (b, x₁)) * cr' (x₂, b₁) (b', x₁)

/-- **The slots of a map passed by the lift of `𝖠₀` move across the action** (the step "`g` passes" of the proof of
Lemma 15.75): `Σ_{b', b, l'} a_{b' b l'} g_{b' b} Ĉ_{l' l} = Ĉ_{x₂ l} g_{b₁ b₀}`. -/
theorem slot_transport (cr : Matrix (Z × X) (X × Z) ℂ) (cr' : Matrix (Z × X') (X' × Z) ℂ)
    (cZ : Matrix (Z × N) (N × Z) ℂ) (g : Matrix (N × X') (N × X) ℂ) (hcr : cr * crᴴ = 1) (hZ : cZ * cZᴴ = 1)
    (hslot : ∀ (n n₀ : N) (z z₀ : Z) (y : X') (x : X), ∑ b', cr' (z, y) (b', z₀) * g (n, b') (n₀, x) =
      ∑ z₁, ∑ b, slotConj cZ g n z y n₀ z₁ b * cr (z₁, b) (x, z₀))
    (x₂ l : Z) (b₁ : X') (b₀ : X) :
    ∑ b', ∑ b, ∑ l', apCoeff cr cr' b' b l' x₂ b₁ b₀ • (nBlock g b' b * zCoeff cZ l' l) =
      zCoeff cZ x₂ l * nBlock g b₁ b₀ := by
  ext n m
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, nBlock, zCoeff, Matrix.of_apply,
    apCoeff]
  calc ∑ b', ∑ b, ∑ l', (∑ x₁, star (cr (l', b₀) (b, x₁)) * cr' (x₂, b₁) (b', x₁)) *
        ∑ n₁, g (n, b') (n₁, b) * star (cZ (l, m) (n₁, l'))
      = ∑ b, ∑ l', ∑ x₁, ∑ n₁, star (cr (l', b₀) (b, x₁)) * star (cZ (l, m) (n₁, l')) *
          ∑ b', cr' (x₂, b₁) (b', x₁) * g (n, b') (n₁, b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum14_swap]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun b' _ => by
          ring
    _ = ∑ b, ∑ l', ∑ x₁, ∑ n₁, star (cr (l', b₀) (b, x₁)) * star (cZ (l, m) (n₁, l')) *
          ∑ z₁, ∑ b'', slotConj cZ g n x₂ b₁ n₁ z₁ b'' * cr (z₁, b'') (b, x₁) := by
        simp only [hslot]
    _ = ∑ l', ∑ n₁, star (cZ (l, m) (n₁, l')) * ∑ z₁, ∑ b'', slotConj cZ g n x₂ b₁ n₁ z₁ b'' *
          ∑ b, ∑ x₁, cr (z₁, b'') (b, x₁) * star (cr (l', b₀) (b, x₁)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        simp only [Finset.mul_sum]
        rw [sum23_swap]
        refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun z₁ _ =>
          Finset.sum_congr rfl fun b'' _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x₁ _ => by ring
    _ = ∑ l', ∑ n₁, star (cZ (l, m) (n₁, l')) * slotConj cZ g n x₂ b₁ n₁ l' b₀ := by
        simp only [line_rows_orthonormal cr hcr, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        simp
    _ = ∑ z₂, ∑ m', ∑ m₀, star (cZ (z₂, m') (n, x₂)) * g (m', b₁) (m₀, b₀) *
          ∑ n₁, ∑ l', cZ (z₂, m₀) (n₁, l') * star (cZ (l, m) (n₁, l')) := by
        simp only [slotConj, Finset.mul_sum]
        rw [sum23_swap]
        refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun l' _ => by ring
    _ = ∑ m', star (cZ (l, m') (n, x₂)) * g (m', b₁) (m, b₀) := by
        simp only [line_rows_orthonormal cZ hZ, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        simp

/-- **`P′_{y b'} P_{x b}^* B_{l'}` with the slice moved to the left**: by the naturality of the slices for `P` read
from the right and for `P′`. -/
theorem passBlocks_mul_slice (P : Matrix (S × X) (X × S) ℂ) (P' : Matrix (S × X') (X' × S) ℂ)
    (cr : Matrix (Z × X) (X × Z) ℂ) (cr' : Matrix (Z × X') (X' × Z) ℂ) (B : Z → Matrix S S ℂ)
    (hP : PassReaderNatural P cr B) (hP' : PassReaderNatural P' cr' B) (hPu : Pᴴ * P = 1) (hPu' : P * Pᴴ = 1)
    (hcr : cr * crᴴ = 1) (y : X') (x : X) (b' : X') (b : X) (l' : Z) :
    passageBlock P' y b' * (passageBlock P x b)ᴴ * B l' =
      ∑ x₂, ∑ b₁, ∑ b₀, apCoeff cr cr' b' b l' x₂ b₁ b₀ •
        (B x₂ * (passageBlock P' y b₁ * (passageBlock P x b₀)ᴴ)) := by
  rw [Matrix.mul_assoc, passageBlock_adj_mul_natural P cr B hP hPu hPu' hcr x b l', Matrix.mul_sum]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, hP' y b', Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul, apCoeff, Finset.sum_smul, passageBlock]
  rw [actPass_sum4_swap]
  rw [Finset.sum_comm]

/-- **The passage of `g` through the doubled wire commutes with the action of `𝖠₀^♮`** (Lemma 15.75, the proof: by
(15.actpass) read from the right, `g` passing the lift of `𝖠₀`, and (15.actpass) for `X′`,
`Ψ (act ⊗ 1_X) = (act ⊗ 1_{X′}) (1 ⊗ Ψ)`): for `Φ = (1 ⊗ P′) (g ⊗ 1) (1 ⊗ P)^*`, `Φ (T_l ⊗ 1) = (T_l ⊗ 1) Φ`. -/
theorem passConj_comm_zSlice (P : Matrix (S × X) (X × S) ℂ) (P' : Matrix (S × X') (X' × S) ℂ)
    (cr : Matrix (Z × X) (X × Z) ℂ) (cr' : Matrix (Z × X') (X' × Z) ℂ) (cZ : Matrix (Z × N) (N × Z) ℂ)
    (B : Z → Matrix S S ℂ) (g : Matrix (N × X') (N × X) ℂ)
    (hP : PassReaderNatural P cr B) (hP' : PassReaderNatural P' cr' B) (hPu : Pᴴ * P = 1) (hPu' : P * Pᴴ = 1)
    (hcr : cr * crᴴ = 1) (hZ : cZ * cZᴴ = 1)
    (h4 : ((1 : Matrix N N ℂ) ⊗ₖ cr').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (g ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((cZᴴ ⊗ₖ (1 : Matrix X' X' ℂ)) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (cZ ⊗ₖ (1 : Matrix X X ℂ))) *
        ((1 : Matrix N N ℂ) ⊗ₖ cr).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (l : Z) :
    (((1 : Matrix N N ℂ) ⊗ₖ P').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (g ⊗ₖ (1 : Matrix S S ℂ)) *
        (((1 : Matrix N N ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))ᴴ) *
        (zSlice cZ B l ⊗ₖ (1 : Matrix X X ℂ)) =
      (zSlice cZ B l ⊗ₖ (1 : Matrix X' X' ℂ)) *
        (((1 : Matrix N N ℂ) ⊗ₖ P').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (g ⊗ₖ (1 : Matrix S S ℂ)) *
          (((1 : Matrix N N ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))ᴴ) := by
  have hslot := liftPass_slot cr cr' cZ g h4
  apply comm_kron_one_of_xBlock
  intro y x
  rw [xBlock_passConj]
  unfold zSlice
  calc (∑ b', ∑ b, nBlock g b' b ⊗ₖ (passageBlock P' y b' * (passageBlock P x b)ᴴ)) *
        ∑ l', zCoeff cZ l' l ⊗ₖ B l'
      = ∑ b', ∑ b, ∑ l', (nBlock g b' b * zCoeff cZ l' l) ⊗ₖ
          (passageBlock P' y b' * (passageBlock P x b)ᴴ * B l') := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul]
        exact (actPass_sum3_rot _).symm
    _ = ∑ b', ∑ b, ∑ l', ∑ x₂, ∑ b₁, ∑ b₀, apCoeff cr cr' b' b l' x₂ b₁ b₀ •
          ((nBlock g b' b * zCoeff cZ l' l) ⊗ₖ (B x₂ * (passageBlock P' y b₁ * (passageBlock P x b₀)ᴴ))) := by
        simp only [passBlocks_mul_slice P P' cr cr' B hP hP' hPu hPu' hcr, kron_finsum, Matrix.kronecker_smul]
    _ = ∑ x₂, ∑ b₁, ∑ b₀, (∑ b', ∑ b, ∑ l', apCoeff cr cr' b' b l' x₂ b₁ b₀ • (nBlock g b' b * zCoeff cZ l' l)) ⊗ₖ
          (B x₂ * (passageBlock P' y b₁ * (passageBlock P x b₀)ᴴ)) := by
        rw [sum33_swap]
        simp only [finsum_kron, Matrix.smul_kronecker]
    _ = ∑ x₂, ∑ b₁, ∑ b₀, (zCoeff cZ x₂ l * nBlock g b₁ b₀) ⊗ₖ
          (B x₂ * (passageBlock P' y b₁ * (passageBlock P x b₀)ᴴ)) := by
        simp only [slot_transport cr cr' cZ g hcr hZ hslot]
    _ = (∑ l', zCoeff cZ l' l ⊗ₖ B l') * ∑ b', ∑ b, nBlock g b' b ⊗ₖ
          (passageBlock P' y b' * (passageBlock P x b)ᴴ) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul]
        exact (actPass_sum3_rot _).symm

/-- **(15.actpass) for the passage of a lift through a strand**, from the naturality of the slices:
`(1 ⊗ P) (1 ⊗ B_l) = Σ_{l'} (1 ⊗ B_{l'} ⊗ 1) (1 ⊗ P) (1 ⊗ c_{l' l} ⊗ 1)`. -/
theorem liftStrand_actPass (P : Matrix (S × X) (X × S) ℂ) (cr : Matrix (Z × X) (X × Z) ℂ) (B : Z → Matrix S S ℂ)
    (hnat : PassReaderNatural P cr B) (l : Z) :
    ((1 : Matrix N N ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix (N × X) (N × X) ℂ) ⊗ₖ B l) =
      ∑ l', (((1 : Matrix N N ℂ) ⊗ₖ B l') ⊗ₖ (1 : Matrix X X ℂ)) *
        ((1 : Matrix N N ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (((1 : Matrix N N ℂ) ⊗ₖ (Matrix.of fun b c => cr (l', b) (c, l) : Matrix X X ℂ)) ⊗ₖ (1 : Matrix S S ℂ)) := by
  ext ⟨⟨n, s⟩, b⟩ ⟨⟨n₀, c⟩, s₀⟩
  have h := congrFun (congrFun (hnat b c l) s) s₀
  simp only [passageBlock, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]
  split_ifs
  · rw [h, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rfl

end Slices

/-! ### A right-linear map passes the projection of a piece placed after the lift -/

section RightLinear

variable {N S X X' : Type} [Fintype N] [DecidableEq N] [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X']

/-- **`g ⊗ 1` passes an operator placed after the lift**: if `g` commutes with the right actions
`c^* (1 ⊗ R_z) c` of the two lifts and `G` commutes with `M ⊗ 1` for every `M` commuting with the right
multiplications, then `(g ⊗ 1) (c^* ⊗ 1) (1 ⊗ G) (c ⊗ 1) = (c′^* ⊗ 1) (1 ⊗ G) (c′ ⊗ 1) (g ⊗ 1)`. -/
theorem kron_one_comm_afterLift (c : Matrix (X × N) (N × X) ℂ) (c' : Matrix (X' × N) (N × X') ℂ)
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hc' : c'ᴴ * c' = 1 ∧ c' * c'ᴴ = 1) (Rz : (N → ℂ) → Matrix N N ℂ)
    (g : Matrix (N × X') (N × X) ℂ)
    (hg : ∀ z, g * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Rz z) * c) = (c'ᴴ * ((1 : Matrix X' X' ℂ) ⊗ₖ Rz z) * c') * g)
    (G : Matrix (N × S) (N × S) ℂ)
    (hG : ∀ Mt : Matrix N N ℂ, (∀ z, Mt * Rz z = Rz z * Mt) →
      (Mt ⊗ₖ (1 : Matrix S S ℂ)) * G = G * (Mt ⊗ₖ (1 : Matrix S S ℂ))) :
    (g ⊗ₖ (1 : Matrix S S ℂ)) * ((cᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix S S ℂ))) =
      ((c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        ((1 : Matrix X' X' ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c' ⊗ₖ (1 : Matrix S S ℂ))) * (g ⊗ₖ (1 : Matrix S S ℂ)) := by
  set gh := c' * g * cᴴ with hgh
  have hgg : g = c'ᴴ * gh * c := by
    rw [hgh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc'.1, Matrix.one_mul, Matrix.mul_assoc, hc.1,
      Matrix.mul_one]
  have hcomm : ∀ z, gh * ((1 : Matrix X X ℂ) ⊗ₖ Rz z) = ((1 : Matrix X' X' ℂ) ⊗ₖ Rz z) * gh := by
    intro z
    have h := hg z
    calc gh * ((1 : Matrix X X ℂ) ⊗ₖ Rz z) = c' * (g * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Rz z) * c)) * cᴴ := by
          rw [hgh]; simp only [Matrix.mul_assoc]; rw [hc.2, Matrix.mul_one]
      _ = ((1 : Matrix X' X' ℂ) ⊗ₖ Rz z) * gh := by
          rw [h, hgh]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc c' c'ᴴ, hc'.2, Matrix.one_mul]
  have hblk : ∀ y x, (Matrix.of fun n m => gh (y, n) (x, m) : Matrix N N ℂ) ⊗ₖ (1 : Matrix S S ℂ) * G =
      G * ((Matrix.of fun n m => gh (y, n) (x, m) : Matrix N N ℂ) ⊗ₖ (1 : Matrix S S ℂ)) := by
    intro y x
    refine hG _ fun z => ?_
    ext n m
    have h := congrFun (congrFun (hcomm z) (y, n)) (x, m)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  have hcore : (gh ⊗ₖ (1 : Matrix S S ℂ)) *
      ((1 : Matrix X X ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix X' X' ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (gh ⊗ₖ (1 : Matrix S S ℂ)) := by
    ext ⟨⟨y, n⟩, s⟩ ⟨⟨x, m⟩, s₀⟩
    have h := congrFun (congrFun (hblk y x) (n, s)) (m, s₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact h
  have hk : g ⊗ₖ (1 : Matrix S S ℂ) = (c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * (gh ⊗ₖ (1 : Matrix S S ℂ)) *
      (c ⊗ₖ (1 : Matrix S S ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, ← hgg]
  have hcu : (c ⊗ₖ (1 : Matrix S S ℂ)) * (cᴴ ⊗ₖ (1 : Matrix S S ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc.2, Matrix.mul_one, Matrix.one_kronecker_one]
  have hcu' : (c' ⊗ₖ (1 : Matrix S S ℂ)) * (c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc'.2, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [hk]
  calc (c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * (gh ⊗ₖ (1 : Matrix S S ℂ)) * (c ⊗ₖ (1 : Matrix S S ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
          ((1 : Matrix X X ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c ⊗ₖ (1 : Matrix S S ℂ)))
      = (c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * ((gh ⊗ₖ (1 : Matrix S S ℂ)) *
          ((1 : Matrix X X ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
          (c ⊗ₖ (1 : Matrix S S ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (c ⊗ₖ (1 : Matrix S S ℂ)), hcu, Matrix.one_mul]
    _ = (c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
          ((1 : Matrix X' X' ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c' ⊗ₖ (1 : Matrix S S ℂ)) *
        ((c'ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * (gh ⊗ₖ (1 : Matrix S S ℂ)) * (c ⊗ₖ (1 : Matrix S S ℂ))) := by
        rw [hcore]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (c' ⊗ₖ (1 : Matrix S S ℂ)), hcu', Matrix.one_mul]

end RightLinear

/-! ### The closure over the piece from the left -/

section Closure

variable {N S X X' : Type} [Fintype N] [DecidableEq N] [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X']

/-- **The closure from the left over the doubled wire** of an operator on `(𝒩 ⊗ Vᵛ V) ⊗ X̲` to `(𝒩 ⊗ Vᵛ V) ⊗ X̲′`:
the numbering is carried past the doubled wire by `c` and the doubled wire is traced out, an operator from `𝒩 ⊗ X̲`
to `𝒩 ⊗ X̲′` ((15.tpt)). -/
def closeLeftBeside (c : Matrix (S × N) (N × S) ℂ) (Ξ : Matrix ((N × S) × X') ((N × S) × X) ℂ) :
    Matrix (N × X') (N × X) ℂ :=
  Matrix.of fun p r => ∑ s, ((c ⊗ₖ (1 : Matrix X' X' ℂ)) * Ξ * (cᴴ ⊗ₖ (1 : Matrix X X ℂ))) ((s, p.1), p.2) ((s, r.1), r.2)

theorem closeLeftBeside_add (c : Matrix (S × N) (N × S) ℂ) (Ξ Ξ' : Matrix ((N × S) × X') ((N × S) × X) ℂ) :
    closeLeftBeside c (Ξ + Ξ') = closeLeftBeside c Ξ + closeLeftBeside c Ξ' := by
  ext p r
  simp only [closeLeftBeside, Matrix.mul_add, Matrix.add_mul, Matrix.of_apply, Matrix.add_apply,
    Finset.sum_add_distrib]

theorem closeLeftBeside_sum {ι : Type} (c : Matrix (S × N) (N × S) ℂ) (s : Finset ι)
    (Ξ : ι → Matrix ((N × S) × X') ((N × S) × X) ℂ) :
    closeLeftBeside c (∑ i ∈ s, Ξ i) = ∑ i ∈ s, closeLeftBeside c (Ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p r
    simp [closeLeftBeside]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, closeLeftBeside_add, ih]

theorem closeLeftBeside_kron_single (c : Matrix (S × N) (N × S) ℂ) (A : Matrix (N × S) (N × S) ℂ) (y : X')
    (x : X) :
    closeLeftBeside c (A ⊗ₖ Matrix.single y x (1 : ℂ)) =
      SymPlGH.Evaluation.Odd.Codes.ptrL (c * A * cᴴ) ⊗ₖ Matrix.single y x (1 : ℂ) := by
  have e : (c ⊗ₖ (1 : Matrix X' X' ℂ)) * (A ⊗ₖ Matrix.single y x (1 : ℂ)) * (cᴴ ⊗ₖ (1 : Matrix X X ℂ)) =
      (c * A * cᴴ) ⊗ₖ Matrix.single y x (1 : ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨n, y'⟩ ⟨m, x'⟩
  simp only [closeLeftBeside, Matrix.of_apply, e, Matrix.kroneckerMap_apply, SymPlGH.Evaluation.Odd.Codes.ptrL,
    Finset.sum_mul]

/-- **The closure from the left of `Σ A_{x' x} ⊗ E_{x' x}`** is `Σ tr_L(c A_{x' x} c^*) ⊗ E_{x' x}`. -/
theorem closeLeftBeside_blocks (c : Matrix (S × N) (N × S) ℂ) (A : X' → X → Matrix (N × S) (N × S) ℂ) :
    closeLeftBeside c (∑ y, ∑ x, A y x ⊗ₖ Matrix.single y x (1 : ℂ)) =
      ∑ y, ∑ x, SymPlGH.Evaluation.Odd.Codes.ptrL (c * A y x * cᴴ) ⊗ₖ Matrix.single y x (1 : ℂ) := by
  rw [closeLeftBeside_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [closeLeftBeside_sum]
  exact Finset.sum_congr rfl fun x _ => closeLeftBeside_kron_single c (A y x) y x

end Closure

end SymPlGH.Paper.Section15Steps
