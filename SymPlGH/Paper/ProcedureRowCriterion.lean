module

public import SymPlGH.Paper.ProcedureQuotient
public import SymPlGH.Paper.ProcedureCounterexample

/-!
# The row criterion for bit vectors

Let `A` be a block with a bipartite normal form `F`, and let `K` be the block
on one chosen colour of each class (bit vector, index) on each side, all the
chosen rows of one magnitude and all the chosen columns of one magnitude
(`ClassChoice`, `classTable`). Let `U = (K K^* K)/K`. Then

  two classes lie on one bit vector if and only if their rows of `|K|` are
  proportional and their rows of `U` are proportional

(`rowCriterion`), and likewise for the columns (apply it to the transposed
form). No purification and no hypothesis on the couplings beyond the normal
form is used. The proof: `|K|` is a constant times `∏_j |κ_j|^{[s_j ≠ u_j]}`
and `U` a constant times `∏_j c_j(s_j, u_j)` (`classPath_eq`); at two classes
whose bit vectors differ in the bit `j`, proportional rows of `|K|` force
`|κ_j| = 1` and proportional rows of `U` force `(c_j(1)/c_j(0))² = 1`, and the
two together force `κ_j ∈ {±1, ±i}` (`flipRatio_sq_ne_one`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- On the unit circle, away from `±1, ±i`, the ratio of the two factors of
`U` is not `±1`. -/
theorem flipRatio_sq_ne_one {κ : ℂ} (hn : ‖κ‖ = 1) (h4 : κ ^ 4 ≠ 1) : flipRatio κ ^ 2 ≠ 1 := by
  intro h
  have hk0 : κ ≠ 0 := ne_zero_of_norm hn
  set z := κ ^ 2 with hz
  have hzn : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, norm_pow, hn]; norm_num
  have hz0 : z ≠ 0 := pow_ne_zero 2 hk0
  have h3 : 3 + z ≠ 0 := three_add_ne_zero z (by rw [hz, norm_pow, hn, one_pow])
  have hconj : z⁻¹ = conj z := by
    have : z * conj z = 1 := by rw [Complex.mul_conj, hzn, Complex.ofReal_one]
    exact (eq_inv_of_mul_eq_one_right this).symm
  rw [flipRatio_eq hn, ← hz, hconj] at h
  have hw : ((3 + conj z) / (3 + z) - 1) * ((3 + conj z) / (3 + z) + 1) = 0 := by
    linear_combination h
  have hre := Complex.normSq_apply z
  rcases mul_eq_zero.mp hw with e | e
  · have e' : conj z = z := by
      field_simp at e; linear_combination e
    have him : z.im = 0 := by
      have := congrArg Complex.im e'
      simp at this; linarith
    have hr2 : z.re ^ 2 = 1 := by rw [hzn, him] at hre; nlinarith
    apply h4
    have hz' : z = z.re := Complex.ext rfl (by simp [him])
    have : κ ^ 4 = z ^ 2 := by rw [hz]; ring
    rw [this, hz', ← Complex.ofReal_pow, hr2, Complex.ofReal_one]
  · have e' : 3 + conj z = -(3 + z) := by
      field_simp at e; linear_combination e
    have := congrArg Complex.re e'
    simp at this
    have hb : z.re ^ 2 ≤ 1 := by rw [hzn] at hre; nlinarith [sq_nonneg z.im]
    nlinarith

/-- **A choice of one colour in each class**, all chosen rows of one
magnitude and all chosen columns of one magnitude. -/
structure ClassChoice (F : BipartiteNormalForm A) where
  row : (Fin F.bits → Bool) × Fin F.order → Fin l
  col : (Fin F.bits → Bool) × Fin F.order → Fin r
  row_label : ∀ p, rw F (row p) = p.1 ∧ ri F (row p) = p.2
  col_label : ∀ p, cw F (col p) = p.1 ∧ ci F (col p) = p.2
  rowMag : ℂ
  colMag : ℂ
  row_mag : ∀ p, rm F (row p) = rowMag
  col_mag : ∀ p, cm F (col p) = colMag

variable {F : BipartiteNormalForm A} (C : ClassChoice F)

/-- The block `K` on the chosen colours. -/
def classTable (p q : (Fin F.bits → Bool) × Fin F.order) : ℂ := A (C.row p) (C.col q)

/-- `U = (K K^* K)/K` on the classes. -/
def classPath (p q : (Fin F.bits → Bool) × Fin F.order) : ℂ :=
  (∑ q₂, ∑ p₁, classTable C p q₂ * conj (classTable C p₁ q₂) * classTable C p₁ q) /
    classTable C p q

theorem classTable_eq (p q) : classTable C p q =
    (F.scale * C.rowMag * C.colMag) * wordFactor F.coupling p.1 q.1 * F.hadamard p.2 q.2 *
      rp F (C.row p) * cp F (C.col q) := by
  unfold classTable
  rw [entry_colour F, (C.row_label p).1, (C.row_label p).2, (C.col_label q).1, (C.col_label q).2,
    C.row_mag, C.col_mag]
  ring

theorem classTable_ne_zero (p q) : classTable C p q ≠ 0 := by
  rw [classTable_eq]
  have := F.scale_ne_zero
  have := rm_ne_zero F (C.row p); rw [C.row_mag] at this
  have := cm_ne_zero F (C.col q); rw [C.col_mag] at this
  have := wordFactor_ne_zero F.coupling_ne_zero p.1 q.1
  have := (F.hadamard_isRootHadamard.1 p.2 q.2).isUnit.ne_zero
  have := (rp_torsion F (C.row p)).isUnit.ne_zero
  have := (cp_torsion F (C.col q)).isUnit.ne_zero
  positivity

/-- The Hadamard sum of the path of length three: `H H^* H = m H`. -/
theorem hadamard_path {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : IsRootHadamard H) (a c : Fin m) :
    ∑ c', ∑ a', H a c' * conj (H a' c') * H a' c = (m : ℂ) * H a c := by
  rw [Finset.sum_comm]
  have row : ∀ a', ∑ c', H a c' * conj (H a' c') = if a = a' then (m : ℂ) else 0 := by
    intro a'
    rw [← hH.2 a a']
    exact Finset.sum_congr rfl fun c' _ => by
      rw [eq_inv_of_mul_eq_one_right (mul_conj_tors (hH.1 a' c'))]
  simp_rw [← Finset.sum_mul, row, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The Ising sum of the path of length three. -/
theorem word_path {e : ℕ} (κ : Fin e → ℂ) (hκ : ∀ j, κ j ≠ 0) (s u : Fin e → Bool) :
    ∑ u' : Fin e → Bool, ∑ s' : Fin e → Bool,
        wordFactor κ s u' * conj (wordFactor κ s' u') * wordFactor κ s' u =
      wordFactor κ s u * prodTable (fun j => cubicFactor (κ j)) s u := by
  have term : ∀ u' s' : Fin e → Bool,
      wordFactor κ s u' * conj (wordFactor κ s' u') * wordFactor κ s' u =
        ∏ j, ((if s j = u' j then 1 else κ j) * conj (if s' j = u' j then 1 else κ j) *
            (if s' j = u j then 1 else κ j)) := by
    intro u' s'
    unfold wordFactor
    rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [term]
  rw [sum_sum_prod (fun j a b => (if s j = a then 1 else κ j) *
      conj (if b = a then 1 else κ j) * (if b = u j then 1 else κ j))]
  simp_rw [axis_sum _ (hκ _)]
  unfold wordFactor prodTable
  rw [Finset.prod_mul_distrib]

theorem sum_prod_split {P Q : Type} [Fintype P] [Fintype Q] (X : P → P → ℂ) (Y : Q → Q → ℂ) :
    (∑ q₂ : P × Q, ∑ p₁ : P × Q, X q₂.1 p₁.1 * Y q₂.2 p₁.2) =
      (∑ u : P, ∑ s : P, X u s) * (∑ b : Q, ∑ a : Q, Y b a) := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- **`U` on the classes** is a nonzero constant times `∏_j c_j(s_j, u_j)`. -/
theorem classPath_eq (p q) : classPath C p q =
    (Complex.normSq (F.scale * C.rowMag * C.colMag) * F.order) *
      prodTable (fun j => cubicFactor (F.coupling j)) p.1 q.1 := by
  have unitR : ∀ p₁, rp F (C.row p₁) * conj (rp F (C.row p₁)) = 1 := fun p₁ =>
    mul_conj_tors (rp_torsion F _)
  have unitC : ∀ q₂, cp F (C.col q₂) * conj (cp F (C.col q₂)) = 1 := fun q₂ =>
    mul_conj_tors (cp_torsion F _)
  have term : ∀ q₂ p₁, classTable C p q₂ * conj (classTable C p₁ q₂) * classTable C p₁ q =
      ((F.scale * C.rowMag * C.colMag) * (Complex.normSq (F.scale * C.rowMag * C.colMag) : ℂ) * rp F
        (C.row p) * cp F (C.col q)) *
        ((wordFactor F.coupling p.1 q₂.1 * conj (wordFactor F.coupling p₁.1 q₂.1) *
            wordFactor F.coupling p₁.1 q.1) *
          (F.hadamard p.2 q₂.2 * conj (F.hadamard p₁.2 q₂.2) * F.hadamard p₁.2 q.2)) := by
    intro q₂ p₁
    rw [classTable_eq, classTable_eq, classTable_eq]
    have e1 := unitR p₁
    have e2 := unitC q₂
    generalize F.scale * C.rowMag * C.colMag = N
    rw [← Complex.mul_conj]
    simp only [map_mul]
    linear_combination (N * conj N * N * rp F (C.row p) * cp F (C.col q) *
      (wordFactor F.coupling p.1 q₂.1 * conj (wordFactor F.coupling p₁.1 q₂.1) *
        wordFactor F.coupling p₁.1 q.1) *
      (F.hadamard p.2 q₂.2 * conj (F.hadamard p₁.2 q₂.2) * F.hadamard p₁.2 q.2)) *
      (cp F (C.col q₂) * conj (cp F (C.col q₂)) * e1 + e2)
  unfold classPath
  simp_rw [term, ← Finset.mul_sum]
  have split : (∑ q₂ : (Fin F.bits → Bool) × Fin F.order, ∑ p₁ : (Fin F.bits → Bool) × Fin F.order,
      (wordFactor F.coupling p.1 q₂.1 * conj (wordFactor F.coupling p₁.1 q₂.1) *
          wordFactor F.coupling p₁.1 q.1) *
        (F.hadamard p.2 q₂.2 * conj (F.hadamard p₁.2 q₂.2) * F.hadamard p₁.2 q.2)) =
      (∑ u₂ : Fin F.bits → Bool, ∑ s₁ : Fin F.bits → Bool, wordFactor F.coupling p.1 u₂ *
          conj (wordFactor F.coupling s₁ u₂) * wordFactor F.coupling s₁ q.1) *
        (∑ b₂, ∑ a₁, F.hadamard p.2 b₂ * conj (F.hadamard a₁ b₂) * F.hadamard a₁ q.2) := by
    exact sum_prod_split (fun u₂ s₁ => wordFactor F.coupling p.1 u₂ *
          conj (wordFactor F.coupling s₁ u₂) * wordFactor F.coupling s₁ q.1)
      (fun b₂ a₁ => F.hadamard p.2 b₂ * conj (F.hadamard a₁ b₂) * F.hadamard a₁ q.2)
  rw [split, word_path F.coupling F.coupling_ne_zero, hadamard_path F.hadamard_isRootHadamard,
    classTable_eq]
  have h1 := F.scale_ne_zero
  have h2 : C.rowMag ≠ 0 := by rw [← C.row_mag p]; exact rm_ne_zero F _
  have h3 : C.colMag ≠ 0 := by rw [← C.col_mag q]; exact cm_ne_zero F _
  have h4 := wordFactor_ne_zero F.coupling_ne_zero p.1 q.1
  have h5 := (F.hadamard_isRootHadamard.1 p.2 q.2).isUnit.ne_zero
  have h6 := (rp_torsion F (C.row p)).isUnit.ne_zero
  have h7 := (cp_torsion F (C.col q)).isUnit.ne_zero
  field_simp

/-- The absolute value of `K`: a constant times `∏_j |κ_j|^{[s_j ≠ u_j]}`. -/
theorem norm_classTable (p q) : ‖classTable C p q‖ =
    ‖F.scale * C.rowMag * C.colMag‖ * ‖wordFactor F.coupling p.1 q.1‖ := by
  rw [classTable_eq, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_tors (F.hadamard_isRootHadamard.1 _ _), norm_tors (rp_torsion F _),
    norm_tors (cp_torsion F _)]
  ring

/-- Proportional rows have vanishing minors. -/
theorem minor_of_proportional {P Q : Type} {f : P → Q → ℂ} {p p' : P}
    (h : ∃ c, ∀ q, f p q = c * f p' q) (q q' : Q) : f p q * f p' q' = f p q' * f p' q := by
  obtain ⟨c, hc⟩ := h
  rw [hc q, hc q']; ring

/-- **The row criterion.** Two classes lie on one bit vector if and only if
their rows of `|K|` are proportional and their rows of `U = (K K^* K)/K` are
proportional. -/
theorem rowCriterion (p p' : (Fin F.bits → Bool) × Fin F.order) :
    ((∃ c : ℂ, ∀ q, (‖classTable C p q‖ : ℂ) = c * ‖classTable C p' q‖) ∧
      ∃ c : ℂ, ∀ q, classPath C p q = c * classPath C p' q) ↔ p.1 = p'.1 := by
  constructor
  · rintro ⟨hK, hU⟩
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hj' : p'.1 j = !p.1 j := by
      cases a : p.1 j <;> cases b : p'.1 j <;> simp_all
    obtain ⟨b⟩ : Nonempty (Fin F.order) := ⟨p.2⟩
    set u : Fin F.bits → Bool := fun _ => false
    set u' := Function.update u j (!u j)
    have hκ := F.coupling_ne_zero j
    have h4 := F.coupling_pow_four_ne_one j
    -- the absolute values force `|κ_j| = 1`
    have mK := minor_of_proportional (f := fun p q => ((‖classTable C p q‖ : ℝ) : ℂ))
      hK (u, b) (u', b)
    have nW : ∀ s t : Fin F.bits → Bool, ((‖wordFactor F.coupling s t‖ : ℝ) : ℂ) =
        prodTable (fun i => symBit 1 (‖F.coupling i‖ : ℂ)) s t := by
      intro s t
      unfold wordFactor prodTable
      rw [norm_prod, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : s i = t i <;> simp [symBit, h]
    have hN : ((‖F.scale * C.rowMag * C.colMag‖ : ℝ) : ℂ) ≠ 0 := by
      have h1 := classTable_ne_zero C p (u, b)
      rw [classTable_eq] at h1
      have : F.scale * C.rowMag * C.colMag ≠ 0 := by
        intro h0; apply h1; rw [h0]; ring
      exact_mod_cast norm_ne_zero_iff.mpr this
    have hfK : ∀ i a c, symBit 1 (‖F.coupling i‖ : ℂ) a c ≠ 0 := fun i =>
      SymPlGH.Structure.GridPresentation.symBit_one_ne_zero (by
          exact_mod_cast norm_ne_zero_iff.mpr (F.coupling_ne_zero i))
    simp only [norm_classTable, Complex.ofReal_mul, nW] at mK
    have crK := prodTable_cross_right hfK p.1 p'.1 u j hj'
    have one1 : bitCross (symBit 1 (‖F.coupling j‖ : ℂ)) (p.1 j) (u j) = 1 := by
      rw [← crK, div_eq_one_iff_eq (mul_ne_zero (prodTable_ne_zero hfK _ _)
        (prodTable_ne_zero hfK _ _))]
      apply mul_left_cancel₀ (mul_ne_zero hN hN)
      linear_combination mK
    have hn : ‖F.coupling j‖ = 1 := by
      have hn0 : (‖F.coupling j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hκ
      rw [bitCross_symBit] at one1
      have sq : (‖F.coupling j‖ : ℂ) ^ 2 = 1 := by
        split_ifs at one1
        · field_simp at one1; linear_combination -one1
        · linear_combination one1
      have : (‖F.coupling j‖ : ℝ) ^ 2 = 1 := by exact_mod_cast sq
      nlinarith [norm_nonneg (F.coupling j)]
    -- the table `U` forces `(c(1)/c(0))² = 1`
    have mU := minor_of_proportional (f := classPath C) hU (u, b) (u', b)
    simp only [classPath_eq] at mU
    have hfU : ∀ i a c, cubicFactor (F.coupling i) a c ≠ 0 := fun i => cubicFactor_ne_zero _
    have hM : (Complex.normSq (F.scale * C.rowMag * C.colMag) * F.order : ℂ) ≠ 0 := by
      have h1 := classTable_ne_zero C p (u, b)
      rw [classTable_eq] at h1
      have : F.scale * C.rowMag * C.colMag ≠ 0 := by
        intro h0; apply h1; rw [h0]; ring
      exact mul_ne_zero (by exact_mod_cast (Complex.normSq_pos.mpr this).ne')
        (Nat.cast_ne_zero.mpr F.order_pos.ne')
    have crU := prodTable_cross_right hfU p.1 p'.1 u j hj'
    have one2 : bitCross (cubicFactor (F.coupling j)) (p.1 j) (u j) = 1 := by
      rw [← crU, div_eq_one_iff_eq (mul_ne_zero (prodTable_ne_zero hfU _ _)
        (prodTable_ne_zero hfU _ _))]
      apply mul_left_cancel₀ (mul_ne_zero hM hM)
      linear_combination mU
    rw [SymPlGH.Structure.GridPresentation.bitCross_cubicFactor, bitCross_symBit] at one2
    have c0 := cubicFactor_ne_zero (F.coupling j) false false
    have c1 := cubicFactor_ne_zero (F.coupling j) false true
    apply flipRatio_sq_ne_one hn h4
    unfold flipRatio
    split_ifs at one2
    · field_simp at one2 ⊢; linear_combination -one2
    · field_simp at one2 ⊢; linear_combination one2
  · intro h
    refine ⟨⟨1, fun q => ?_⟩, ⟨1, fun q => ?_⟩⟩
    · rw [norm_classTable, norm_classTable, h, one_mul]
    · rw [classPath_eq, classPath_eq, h, one_mul]

end SymPlGH.Paper.Procedure
