module

public import SymPlGH.Structure.Cross.Defs
public import SymPlGH.Structure.Characters.Walsh

@[expose] public section

attribute [local simp] Function.swap

/-!
# Alignment of the two labellings and descent to a symmetric grid

Section 24. Everything here holds at every
datum; nonhardness enters only through the hypotheses.

* `spanTable_eq_grid`: a tensor binary `⊗ (α_j I + β_j J)` with nonzero
  diagonal is a scalar times a grid table in the same coordinates.
* `gridFactor_lt_max`: a positive grid table with parameters `≠ 1` has, in every
  row `s`, the unique maximizing column `s + b` with `b_j = [ρ_j > 1]`.
* `exists_translation_of_grid`: if a permuted grid `c T_z(s, π u)` equals a grid
  `U₀ T_ρ(s,u)` in given coordinates, then `π` is a translation, `π u = u + b₀`.
  This is the step `π(s + b) = s + b'` of Lemma 24.1.
* `gridFactor_add`: translating the column words by `b₀` replaces `κ_ν` by its
  reciprocal on the translated coordinates and moves `κ_ν` to the scalar.
* `symmetricGrid_of_aligned`: **(Section 24)**. A symmetric matrix with a cross grid
  whose column words are the row words translated by `b₀` has a symmetric grid:
  the two core labellings agree up to a permutation, the column gauges are the
  row gauges times a function of the core label, and the absorbed core is a
  symmetric root-of-unity Hadamard matrix. The moment law is the row law.
-/

noncomputable section

namespace SymPlGH.Structure.Grid

open SymPlGH.Structure SymPlGH.Structure.Characters
open scoped BigOperators ComplexConjugate

section Tensor

variable {K : Type} [Field K]

/-- A tensor binary with nonzero local diagonal is a grid table. -/
theorem spanTable_eq_grid {e : ℕ} (α β : Fin e → K) (h : ∀ j, α j + β j ≠ 0)
    (s u : Word e) :
    spanTable α β s u =
      (∏ j, (α j + β j)) * gridFactor (fun j => β j / (α j + β j)) s u := by
  unfold spanTable gridFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hs : s j = u j
  · simp [hs]
  · simp only [hs, ite_false, zero_add]
    field_simp [h j]

/-- The grid factor is symmetric. -/
theorem gridFactor_symm {e : ℕ} (κ : Fin e → K) (s u : Word e) :
    gridFactor κ s u = gridFactor κ u s := by
  unfold gridFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eq_comm]

/-- With nonzero parameters, the grid factor is nonzero. -/
theorem gridFactor_ne_zero {e : ℕ} {κ : Fin e → K} (hκ : ∀ j, κ j ≠ 0) (s u : Word e) :
    gridFactor κ s u ≠ 0 := by
  unfold gridFactor
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact one_ne_zero
  · exact hκ j

/-- Reciprocals on the translated coordinates. -/
def flipCoupling {e : ℕ} (κ : Fin e → K) (b : Word e) : Fin e → K :=
  fun j => if b j = 1 then (κ j)⁻¹ else κ j

/-- The scalar moved out by a translation. -/
def flipScale {e : ℕ} (κ : Fin e → K) (b : Word e) : K :=
  ∏ j, if b j = 1 then κ j else 1

private theorem local_flip (k : K) (hk : k ≠ 0) (x y z : Fin 2) :
    (if x = y + z then 1 else k) =
      (if z = 1 then k else 1) * (if x = y then 1 else if z = 1 then k⁻¹ else k) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hk]

/-- For nonzero parameters, translating the second word by `b` multiplies the grid factor by the
    flip scale of `b` and flips the coupling. -/
theorem gridFactor_add {e : ℕ} (κ : Fin e → K) (hκ : ∀ j, κ j ≠ 0) (b s u : Word e) :
    gridFactor κ s (u + b) = flipScale κ b * gridFactor (flipCoupling κ b) s u := by
  unfold gridFactor flipScale flipCoupling
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  exact local_flip (κ j) (hκ j) (s j) (u j) (b j)

/-- With nonzero parameters, the flip scale is nonzero. -/
theorem flipScale_ne_zero {e : ℕ} {κ : Fin e → K} (hκ : ∀ j, κ j ≠ 0) (b : Word e) :
    flipScale κ b ≠ 0 := by
  unfold flipScale
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hκ j
  · exact one_ne_zero

end Tensor

section Maximum

/-- The bits of the maximizing translation: `b_j = [ρ_j > 1]`. -/
def maxBits {e : ℕ} (ρ : Fin e → ℝ) : Word e := fun j => if 1 < ρ j then 1 else 0

private theorem local_max (ρ : ℝ) (c d : Fin 2) :
    (if c = d then (1 : ℝ) else ρ) ≤
      (if c = c + (if 1 < ρ then 1 else 0) then 1 else ρ) := by
  by_cases h : 1 < ρ
  · simp only [h, ite_true]
    fin_cases c <;> fin_cases d <;> simp <;> linarith
  · simp only [h, ite_false, add_zero, ite_true]
    push Not at h
    split_ifs <;> linarith

private theorem local_strict (ρ : ℝ) (ne : ρ ≠ 1) (c d : Fin 2)
    (hd : d ≠ c + (if 1 < ρ then 1 else 0)) :
    (if c = d then (1 : ℝ) else ρ) <
      (if c = c + (if 1 < ρ then 1 else 0) then 1 else ρ) := by
  by_cases h : 1 < ρ
  · simp only [h, ite_true] at hd ⊢
    fin_cases c <;> fin_cases d <;> simp_all
  · simp only [h, ite_false, add_zero, ite_true] at hd ⊢
    have hlt : ρ < 1 := lt_of_le_of_ne (not_lt.mp h) ne
    simp [Ne.symm hd, hlt]

/-- The grid factor is largest at the maximal disagreement. -/
theorem gridFactor_le_max {e : ℕ} (ρ : Fin e → ℝ) (pos : ∀ j, 0 < ρ j) (s u : Word e) :
    gridFactor ρ s u ≤ gridFactor ρ s (s + maxBits ρ) := by
  unfold gridFactor
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => local_max (ρ j) (s j) (u j))
  split_ifs
  · exact zero_le_one
  · exact (pos j).le

/-- **(Lemma 24.1).** The unique maximizing column of a positive grid row. -/
theorem gridFactor_lt_max {e : ℕ} (ρ : Fin e → ℝ) (pos : ∀ j, 0 < ρ j) (ne : ∀ j, ρ j ≠ 1)
    (s u : Word e) (hu : u ≠ s + maxBits ρ) :
    gridFactor ρ s u < gridFactor ρ s (s + maxBits ρ) := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ (s + maxBits ρ) j := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  unfold gridFactor
  refine Finset.prod_lt_prod₀ (fun i _ => ?_)
    (fun i _ => local_max (ρ i) (s i) (u i))
    ⟨j, Finset.mem_univ j, local_strict (ρ j) (ne j) (s j) (u j) hj⟩
  split_ifs
  · exact one_pos
  · exact pos i

/-- Adding a word twice cancels. -/
theorem word_add_add_cancel {e : ℕ} (u b : Word e) : u + b + b = u := by
  funext j
  simp only [Pi.add_apply]
  generalize u j = x, b j = y
  fin_cases x <;> fin_cases y <;> rfl

/-- **(Lemma 24.1).** A permuted grid equal to a grid in given coordinates
forces a translation. -/
theorem exists_translation_of_grid {e : ℕ} (π : Word e ≃ Word e) {c U₀ : ℝ} (hc : 0 < c)
    (hU₀ : 0 < U₀) (z ρ : Fin e → ℝ) (zpos : ∀ j, 0 < z j)
    (ρpos : ∀ j, 0 < ρ j) (ρne : ∀ j, ρ j ≠ 1)
    (same : ∀ s u, c * gridFactor z s (π u) = U₀ * gridFactor ρ s u) :
    ∃ b₀ : Word e, ∀ u, π u = u + b₀ := by
  have key (s : Word e) : π (s + maxBits ρ) = s + maxBits z := by
    by_contra hne
    obtain ⟨u, hu⟩ : ∃ u, π u = s + maxBits z := ⟨π.symm _, π.apply_symm_apply _⟩
    have hu' : u ≠ s + maxBits ρ := by
      intro h
      apply hne
      rw [← h, hu]
    have lt := gridFactor_lt_max ρ ρpos ρne s u hu'
    have le := gridFactor_le_max z zpos s (π (s + maxBits ρ))
    have e1 := same s u
    have e2 := same s (s + maxBits ρ)
    rw [hu] at e1
    have : U₀ * gridFactor ρ s u < U₀ * gridFactor ρ s (s + maxBits ρ) :=
      mul_lt_mul_of_pos_left lt hU₀
    rw [← e1, ← e2] at this
    have := (mul_lt_mul_iff_of_pos_left hc).mp this
    linarith
  refine ⟨maxBits ρ + maxBits z, fun u => ?_⟩
  have := key (u + maxBits ρ)
  rw [word_add_add_cancel] at this
  rw [this, add_assoc]

end Maximum

section Descent

private theorem hadamard_comm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A * A.conjTranspose = (m : ℂ) • 1) (hm : (m : ℂ) ≠ 0) :
    A.conjTranspose * A = (m : ℂ) • 1 := by
  have h1 : A * ((m : ℂ)⁻¹ • A.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc A.conjTranspose * A = (m : ℂ) • ((m : ℂ)⁻¹ • (A.conjTranspose * A)) := by
        rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
    _ = (m : ℂ) • 1 := by rw [h2]

/-- Distinct rows of a Hadamard matrix are not proportional. -/
private theorem row_eq_of_proportional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A * A.conjTranspose = (m : ℂ) • 1) (hm : (m : ℂ) ≠ 0) {a a' : Fin m} {c : ℂ}
    (h : ∀ b, A a b = c * A a' b) : a = a' := by
  by_contra hne
  have orth := congrFun (congrFun hA a) a'
  have self := congrFun (congrFun hA a') a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, hne, ite_false, ite_true, smul_eq_mul, mul_zero, mul_one,
    RCLike.star_def] at orth self
  simp_rw [h, mul_assoc, ← Finset.mul_sum, self] at orth
  have hc : c = 0 := (mul_eq_zero.mp orth).resolve_right hm
  have selfa := congrFun (congrFun hA a) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, ite_true, smul_eq_mul, mul_one, RCLike.star_def] at selfa
  simp_rw [h, hc, zero_mul, Finset.sum_const_zero] at selfa
  exact hm selfa.symm

/-- Distinct columns of a Hadamard matrix are not proportional. -/
private theorem col_eq_of_proportional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A * A.conjTranspose = (m : ℂ) • 1) (hm : (m : ℂ) ≠ 0) {b b' : Fin m} {c : ℂ}
    (h : ∀ a, A a b = c * A a b') : b = b' := by
  have hT : A.transpose * A.transpose.conjTranspose = (m : ℂ) • 1 := by
    have := congrArg Matrix.transpose (hadamard_comm A hA hm)
    rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] at this
    rw [← this, Matrix.conjTranspose_transpose]
    rfl
  exact row_eq_of_proportional A.transpose hT hm (c := c) fun a => h a

/-- **(Theorem 24.2), the descent.** A symmetric matrix with a cross grid whose column
words are the row words translated by a fixed `b₀`, and with the moment law of
Characters on the rows, has a symmetric grid with the same row labels, row
words and row phases. -/
theorem symmetricGrid_of_aligned {q : ℕ} {D : Fin q → Fin q → ℂ}
    (symm : ∀ x y, D x y = D y x) (G : CrossGrid D) (b₀ : Word G.bits)
    (align : ∀ x, G.rightWord x = G.leftWord x + b₀)
    {left right : ℕ → Fin G.bits → Bool} (law : G.MomentLaw left right) :
    Nonempty (SymmetricGrid D) := by
  classical
  -- notation
  set m := G.classes
  set aL := G.leftLabel
  set aR := G.rightLabel
  set θ := G.leftPhase
  set θ' := G.rightPhase
  set A := G.core
  set κ := G.coupling
  have κne : ∀ ν, κ ν ≠ 0 := G.coupling_ne_zero
  have θne : ∀ x, θ x ≠ 0 := fun x => IsTorsion.ne_zero (G.leftPhase_torsion x)
  have θ'ne : ∀ x, θ' x ≠ 0 := fun x => IsTorsion.ne_zero (G.rightPhase_torsion x)
  have Ane : ∀ a b, A a b ≠ 0 := fun a b => IsTorsion.ne_zero (G.core_torsion a b)
  -- surjectivity of the labels
  have surjL : ∀ a, ∃ x, aL x = a := by
    intro a
    have hc := G.left_card a 0
    have : Nonempty {x // G.leftLabel x = a ∧ G.leftWord x = 0} :=
      Fintype.card_pos_iff.mp (hc ▸ G.leftSize_pos)
    obtain ⟨⟨x, hx, _⟩⟩ := this
    exact ⟨x, hx⟩
  have surjR : ∀ b, ∃ y, aR y = b := by
    intro b
    have hc := G.right_card b 0
    have : Nonempty {y // G.rightLabel y = b ∧ G.rightWord y = 0} :=
      Fintype.card_pos_iff.mp (hc ▸ G.rightSize_pos)
    obtain ⟨⟨y, hy, _⟩⟩ := this
    exact ⟨y, hy⟩
  have hmOf : Fin m → (m : ℂ) ≠ 0 := fun a => Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  -- the translated grid
  set κ' := flipCoupling κ b₀ with hκ'
  set c := G.scale * flipScale κ b₀ with hc
  have hcne : c ≠ 0 := mul_ne_zero G.scale_ne_zero (flipScale_ne_zero κne b₀)
  have κ'ne : ∀ ν, κ' ν ≠ 0 := by
    intro ν
    simp only [hκ', flipCoupling]
    split_ifs
    · exact inv_ne_zero (κne ν)
    · exact κne ν
  have entry' : ∀ x y, D x y = c * θ x * θ' y * A (aL x) (aR y) *
      gridFactor κ' (G.leftWord x) (G.leftWord y) := by
    intro x y
    rw [G.entry, align y, gridFactor_add κ κne]
    ring
  -- the remaining factor is symmetric
  have Rsymm : ∀ x y, θ x * θ' y * A (aL x) (aR y) = θ y * θ' x * A (aL y) (aR x) := by
    intro x y
    have h := symm x y
    rw [entry' x y, entry' y x, gridFactor_symm κ' (G.leftWord y)] at h
    have hT := gridFactor_ne_zero κ'ne (G.leftWord x) (G.leftWord y)
    have h' : c * (θ x * θ' y * A (aL x) (aR y)) * gridFactor κ' (G.leftWord x) (G.leftWord y) =
        c * (θ y * θ' x * A (aL y) (aR x)) * gridFactor κ' (G.leftWord x) (G.leftWord y) := by
      linear_combination h
    exact mul_left_cancel₀ hcne (mul_right_cancel₀ hT h')
  -- equal row labels give equal column labels
  have P1 : ∀ x x', aL x = aL x' → aR x' = aR x := by
    intro x x' hxx'
    refine col_eq_of_proportional A G.hadamard (hmOf (aR x))
      (c := θ x' * θ' x / (θ x * θ' x')) fun a => ?_
    obtain ⟨y, hy⟩ := surjL a
    have e1 := Rsymm x y
    have e2 := Rsymm x' y
    rw [hxx'] at e1
    rw [hy] at e1 e2
    have key : θ y * (A a (aR x') * (θ x * θ' x')) = θ y * (θ x' * θ' x * A a (aR x)) := by
      linear_combination (θ x') * e1 - (θ x) * e2
    have key' := mul_left_cancel₀ (θne y) key
    field_simp [θne x, θ'ne x', θ'ne x, θne x']
    linear_combination key'
  -- equal column labels give equal row labels
  have P2 : ∀ x x', aR x = aR x' → aL x' = aL x := by
    intro x x' hxx'
    refine row_eq_of_proportional A G.hadamard (hmOf (aL x))
      (c := θ x * θ' x' / (θ' x * θ x')) fun b => ?_
    obtain ⟨y, hy⟩ := surjR b
    have e1 := Rsymm y x
    have e2 := Rsymm y x'
    rw [← hxx'] at e2
    rw [hy] at e1 e2
    have key : θ' y * (A (aL x') b * (θ' x * θ x')) = θ' y * (θ x * θ' x' * A (aL x) b) := by
      linear_combination (θ' x') * e1 - (θ' x) * e2
    have key' := mul_left_cancel₀ (θ'ne y) key
    field_simp [θne x, θ'ne x', θ'ne x, θne x']
    linear_combination key'
  -- the label permutation
  choose xOf hxOf using surjL
  let σ : Fin m → Fin m := fun a => aR (xOf a)
  have hσ : ∀ x, aR x = σ (aL x) := fun x => P1 (xOf (aL x)) x (hxOf (aL x))
  have σinj : Function.Injective σ := by
    intro a a' h
    have := P2 (xOf a) (xOf a') h
    rw [hxOf, hxOf] at this
    exact this.symm
  let σe : Fin m ≃ Fin m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp σinj)
  -- the column gauge is the row gauge times a function of the core label
  let φ : Fin m → ℂ := fun b => θ' (xOf b) / θ (xOf b)
  have hφ : ∀ y, θ' y = θ y * φ (aL y) := by
    intro y
    have e := Rsymm y (xOf (aL y))
    rw [hxOf, hσ y, hσ (xOf (aL y)), hxOf] at e
    have e' := mul_right_cancel₀ (Ane _ _) e
    simp only [φ]
    field_simp [θne (xOf (aL y))]
    linear_combination -e'
  let H : Fin m → Fin m → ℂ := fun a b => A a (σ b) * φ b
  have Rdec : ∀ x y, θ x * θ' y * A (aL x) (aR y) = θ x * θ y * H (aL x) (aL y) := by
    intro x y
    simp only [H]
    rw [hφ y, hσ y]
    ring
  have Hsymm : ∀ a b, H a b = H b a := by
    intro a b
    have e := Rsymm (xOf a) (xOf b)
    rw [Rdec, Rdec, hxOf, hxOf] at e
    have hne : θ (xOf a) * θ (xOf b) ≠ 0 := mul_ne_zero (θne _) (θne _)
    exact mul_left_cancel₀ hne (by linear_combination e)
  have φtors : ∀ b, IsTorsion (φ b) := fun b =>
    (G.rightPhase_torsion (xOf b)).mul (G.leftPhase_torsion (xOf b)).inv
  have Htors : ∀ a b, IsTorsion (H a b) := fun a b => (G.core_torsion a (σ b)).mul (φtors b)
  have Hhad : Matrix.of H * (Matrix.of H).conjTranspose =
      (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [← G.hadamard]
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      H, map_mul]
    have : ∀ b, A a (σ b) * φ b * ((starRingEnd ℂ) (A a' (σ b)) * (starRingEnd ℂ) (φ b)) =
        A a (σ b) * (starRingEnd ℂ) (A a' (σ b)) := by
      intro b
      have := (φtors b).mul_conj
      linear_combination (A a (σ b) * (starRingEnd ℂ) (A a' (σ b))) * this
    simp_rw [this]
    exact Fintype.sum_equiv σe _ _ fun b => rfl
  have κ'ne1 : ∀ ν, κ' ν ≠ 1 := by
    intro ν
    simp only [hκ', flipCoupling]
    split_ifs
    · rw [Ne, inv_eq_one]
      exact G.coupling_ne_one ν
    · exact G.coupling_ne_one ν
  have κ'neg : ∀ ν, κ' ν ≠ -1 := by
    intro ν
    simp only [hκ', flipCoupling]
    split_ifs
    · intro h
      have h2 : κ ν = -1 := by
        rw [inv_eq_iff_eq_inv] at h
        rw [h]
        norm_num
      exact G.coupling_ne_neg_one ν h2
    · exact G.coupling_ne_neg_one ν
  refine ⟨{
    classes := m
    bits := G.bits
    label := aL
    word := G.leftWord
    size := G.leftSize
    size_pos := G.leftSize_pos
    card := G.left_card
    scale := c
    scale_ne_zero := hcne
    phase := θ
    phase_torsion := G.leftPhase_torsion
    core := Matrix.of H
    core_torsion := Htors
    core_symmetric := by
      ext a b
      exact Hsymm b a
    hadamard := Hhad
    coupling := κ'
    coupling_ne_zero := κ'ne
    coupling_ne_one := κ'ne1
    coupling_ne_neg_one := κ'neg
    entry := fun x y => by
      rw [entry' x y]
      have := Rdec x y
      simp only [Matrix.of_apply]
      linear_combination (c * gridFactor κ' (G.leftWord x) (G.leftWord y)) * this
    character := left
    moment_law := fun l a s => law.1 l a s }⟩

end Descent

end SymPlGH.Structure.Grid
