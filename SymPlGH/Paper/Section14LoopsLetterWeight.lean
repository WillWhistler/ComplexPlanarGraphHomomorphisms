module

public import SymPlGH.Evaluation.Odd.Record.BlockLinks
public import SymPlGH.Evaluation.Odd.Record.LoopReading
public import SymPlGH.Evaluation.Odd.Record.TermRight

/-!
# The loop weight of a letter as a dimension (Lemma 14.49, the weight of one letter)

At a record datum with Morita lines `M`, a letter `x` and a set `I` of its readers: the part of `F(Y_x) = R ⊗ Y_x`
between the blocks `b` and `c` cut by the readers of `I`, `(L_{z_b} ⊗ I) ∘ (right action of z_c) ∘ ∑_{i ∈ I} Θ_i`, has
the trace `n_b n_c ∑_{i ∈ I} mult(x, i, b, c)` (`trace_blockPart_readers`), the lines being an orthonormal basis of
`F(Y_x)` (`trace_eq_sum_lines`); and the weight of the loop of `x` through `I` from `b` to `c` is
`n_c^{-2}` times this trace (`loopWeight_eq_trace`), every line `w(j, 0)` of a copy contributing
`∑_{j, y} |⟨w(j, 0), 1 ⊗ e_y⟩|² = n_b` (`sum_line_unitAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- Every vector of `F(Y_x)` is the combination of the lines of the readers of `x`. -/
theorem expand_lines (x : Fin R.letters) (v : R.Reg × Fin (R.letterDim x) → L.K) :
    v = ∑ i, ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k, R.inner (M.line x i b c μ j k) v • M.line x i b c μ j k := by
  have hv : v = (∑ i, R.reader x i) *ᵥ v := by rw [laws.reader_sum, Matrix.one_mulVec]
  conv_lhs => rw [hv]
  rw [M.mulVec_reader_sum x Finset.univ v]

/-- **The trace in the lines**: `tr Y = ∑_w ⟨w, Y w⟩` over the lines of the readers of `x`. -/
theorem trace_eq_sum_lines (x : Fin R.letters)
    (Y : Matrix (R.Reg × Fin (R.letterDim x)) (R.Reg × Fin (R.letterDim x)) L.K) :
    trace Y = ∑ i, ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k, R.inner (M.line x i b c μ j k) (Y *ᵥ M.line x i b c μ j k) := by
  have hcol : ∀ p, Y p p = (Y *ᵥ Pi.single p 1) p := fun p => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs : ∀ p, (Pi.single p (1 : L.K) : R.Reg × Fin (R.letterDim x) → L.K) =
      ∑ i, ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k, R.conj (M.line x i b c μ j k p) • M.line x i b c μ j k := by
    intro p
    conv_lhs => rw [expand_lines M x (Pi.single p 1)]
    simp only [RecordDatum.inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [Pi.single_apply, hq]) (by simp)]
    simp
  unfold Matrix.trace Matrix.diag
  simp only [hcol]
  conv_lhs => arg 2; ext p; rw [hs p]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    RecordDatum.inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem line_inner_self (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    R.inner (M.line x i b c μ j k) (M.line x i b c μ j k) = 1 := by
  rw [M.line_orthonormal]; simp

theorem readers_line (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (i : Fin (R.readerCount x))
    (b c : Fin M.blocks) (μ : Fin (M.mult x i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    (∑ i' ∈ I, R.reader x i') *ᵥ M.line x i b c μ j k = if i ∈ I then M.line x i b c μ j k else 0 := by
  have h : ∀ i', R.reader x i' *ᵥ M.line x i b c μ j k = if i' = i then M.line x i b c μ j k else 0 := by
    intro i'
    conv_lhs => rw [← M.line_reader x i b c μ j k]
    rw [Matrix.mulVec_mulVec, laws.reader_orth]
    split_ifs with h
    · subst h; exact M.line_reader x i' b c μ j k
    · exact Matrix.zero_mulVec _
  rw [Matrix.sum_mulVec]
  simp only [h]
  rw [Finset.sum_ite_eq']

/-- **The trace of the part of a letter between two blocks, cut by readers**:
`tr((L_{z_b} ⊗ I) ρ(z_c) ∑_{i ∈ I} Θ_i) = n_b n_c ∑_{i ∈ I} mult(x, i, b, c)`. -/
theorem trace_blockPart_readers (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (b c : Fin M.blocks) :
    trace (M.blockPart (R.refPassage laws x) b c * ∑ i ∈ I, R.reader x i) =
      (M.size b : L.K) * M.size c * ∑ i ∈ I, (M.mult x i b c : L.K) := by
  rw [trace_eq_sum_lines M x]
  have hY : ∀ i b' c' (μ : Fin (M.mult x i b' c')) (j : Fin (M.size b')) (k : Fin (M.size c')),
      (M.blockPart (R.refPassage laws x) b c * ∑ i ∈ I, R.reader x i) *ᵥ M.line x i b' c' μ j k =
        if i ∈ I ∧ b = b' ∧ c = c' then M.line x i b' c' μ j k else 0 := by
    intro i b' c' μ j k
    rw [← Matrix.mulVec_mulVec, readers_line M x I, MoritaLines.blockPart]
    split_ifs with h1 h2 h2
    · rw [← Matrix.mulVec_mulVec, M.passRightAct_blockUnit_line, if_pos h2.2.2, M.leftMulR_blockUnit_line,
        if_pos h2.2.1]
    · rw [← Matrix.mulVec_mulVec, M.passRightAct_blockUnit_line]
      split_ifs with hc
      · rw [M.leftMulR_blockUnit_line, if_neg (fun hb => h2 ⟨h1, hb, hc⟩)]
      · exact Matrix.mulVec_zero _
    · exact absurd h2.1 h1
    · exact Matrix.mulVec_zero _
  simp only [hY]
  simp only [apply_ite (R.inner _), line_inner_self M, MoritaRel.inner_zero_right]
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  have hI : Finset.univ.filter (· ∈ I) = I := by ext; simp
  rw [hI]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), ∑ b', ∑ c', ∑ μ : Fin (M.mult x i b' c'),
      ∑ j : Fin (M.size b'), ∑ k : Fin (M.size c'),
        (if i ∈ I ∧ b = b' ∧ c = c' then (1 : L.K) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [if_neg (fun h => (Finset.mem_filter.mp hi).2 h.1)]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg (fun h => hb h.2.1.symm)])
    (by simp)]
  rw [Finset.sum_eq_single c (fun c' _ hc => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg (fun h => hc h.2.2.symm)])
    (by simp)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [hi]
  ring

/-- A line is moved along its row index by the left multiplication by a matrix unit. -/
theorem line_eq_leftMul (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (j j₀ : Fin (M.size b)) (k : Fin (M.size c)) :
    M.line x i b c μ j k = (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ
      (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) *ᵥ M.line x i b c μ j₀ k := by
  rw [← MoritaRel.actLeft_eq laws, M.line_left]
  simp

theorem ucoord_unitAt (x : Fin R.letters) (y : Fin (R.letterDim x)) (d : Fin M.blocks) (l l' : Fin (M.size d)) :
    M.ucoord (R.unitAt x y) d l l' = if l = l' then Pi.single y 1 else 0 := by
  funext w
  simp only [MoritaLines.ucoord, RecordDatum.unitAt]
  by_cases hw : w = y
  · subst hw
    simp only [ite_true]
    rw [show (fun t => R.unit t) = R.unit from rfl, ← M.unit_sum]
    simp only [MoritaRel.inner_sum_right]
    rw [Finset.sum_eq_single d (fun b _ hb => Finset.sum_eq_zero fun j _ => M.unit_inner_ne (Ne.symm hb) _ _ _ _)
      (by simp)]
    simp only [M.unit_inner_same]
    by_cases hl : l = l'
    · subst hl
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp [div_self (M.size_ne d)]
    · rw [Finset.sum_eq_zero fun j _ => by
        by_cases h1 : l = j
        · subst h1; simp only [true_and]; exact if_neg (fun h => hl h.symm)
        · simp [h1]]
      simp [hl]
  · simp only [hw, ite_false]
    have : (fun _ : R.Reg => (0 : L.K)) = 0 := rfl
    rw [this, MoritaRel.inner_zero_right, zero_div]
    split_ifs <;> simp [Pi.single_apply, hw]

theorem inner_single_right {Y : Type} [Fintype Y] [DecidableEq Y] (w : Y → L.K) (y : Y) :
    R.inner w (Pi.single y 1) = R.conj (w y) := by
  simp only [RecordDatum.inner]
  rw [Finset.sum_eq_single y (fun q _ hq => by simp [Pi.single_apply, hq]) (by simp)]
  simp

/-- The Hermitian product of a line with `1 ⊗ e_y`: `⟨w(j, k), 1 ⊗ e_y⟩ = n_b conj(c(j, y))`, with `c(j, ·)` the
coordinate of `w(j₀, k)` at the matrix unit `e_(b, j₀, j)`. -/
theorem inner_line_unitAt (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (j j₀ : Fin (M.size b)) (k : Fin (M.size c)) (y : Fin (R.letterDim x)) :
    R.inner (M.line x i b c μ j k) (R.unitAt x y) =
      (M.size b : L.K) * R.conj (M.ucoord (M.line x i b c μ j₀ k) b j₀ j y) := by
  rw [line_eq_leftMul M x i b c μ j j₀ k, M.inner_eq_sum_ucoord]
  rw [Finset.sum_eq_single b (fun d _ hd => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => by
      rw [M.ucoord_leftMul_ne _ _ _ _ (Ne.symm hd), MoritaRel.inner_zero_left, mul_zero]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => Finset.sum_eq_zero fun l' _ => by
      rw [M.ucoord_leftMul_ne_row _ _ _ _ (Ne.symm hl), MoritaRel.inner_zero_left, mul_zero]) (by simp)]
  rw [Finset.sum_eq_single j (fun l' _ hl => by
      rw [ucoord_unitAt M, if_neg (Ne.symm hl), MoritaRel.inner_zero_right, mul_zero]) (by simp)]
  rw [M.ucoord_leftMul_same, ucoord_unitAt M, if_pos rfl, inner_single_right]

theorem inner_line_self_ucoord (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (j₀ : Fin (M.size b)) (k : Fin (M.size c)) :
    (M.size b : L.K) * ∑ l', ∑ y, R.conj (M.ucoord (M.line x i b c μ j₀ k) b j₀ l' y) *
      M.ucoord (M.line x i b c μ j₀ k) b j₀ l' y = 1 := by
  have h := line_inner_self M x i b c μ j₀ k
  conv at h => lhs; rw [line_eq_leftMul M x i b c μ j₀ j₀ k]; arg 2; rw [line_eq_leftMul M x i b c μ j₀ j₀ k]
  rw [M.inner_eq_sum_ucoord] at h
  rw [Finset.sum_eq_single b (fun d _ hd => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => by
      rw [M.ucoord_leftMul_ne _ _ _ _ (Ne.symm hd), MoritaRel.inner_zero_left, mul_zero]) (by simp)] at h
  rw [Finset.sum_eq_single j₀ (fun l _ hl => Finset.sum_eq_zero fun l' _ => by
      rw [M.ucoord_leftMul_ne_row _ _ _ _ (Ne.symm hl), MoritaRel.inner_zero_left, mul_zero]) (by simp)] at h
  simp only [M.ucoord_leftMul_same] at h
  rw [← h, Finset.mul_sum]
  rfl

/-- **The lines of a copy against `1 ⊗ e_y`**: `∑_{j, y} |⟨w(j, k), 1 ⊗ e_y⟩|² = n_b`. -/
theorem sum_line_unitAt (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (k : Fin (M.size c)) :
    ∑ j, ∑ y, R.conj (R.inner (M.line x i b c μ j k) (R.unitAt x y)) *
      R.inner (M.line x i b c μ j k) (R.unitAt x y) = M.size b := by
  have h1 := inner_line_self_ucoord M x i b c μ (M.i0 b) k
  simp only [inner_line_unitAt M x i b c μ _ (M.i0 b) k, map_mul, map_natCast, R.conj_conj laws]
  calc ∑ j, ∑ y, (M.size b : L.K) * M.ucoord (M.line x i b c μ (M.i0 b) k) b (M.i0 b) j y *
        ((M.size b : L.K) * R.conj (M.ucoord (M.line x i b c μ (M.i0 b) k) b (M.i0 b) j y))
      = (M.size b : L.K) * ((M.size b : L.K) * ∑ l', ∑ y,
          R.conj (M.ucoord (M.line x i b c μ (M.i0 b) k) b (M.i0 b) l' y) *
            M.ucoord (M.line x i b c μ (M.i0 b) k) b (M.i0 b) l' y) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = M.size b := by rw [h1, mul_one]

/-- **The weight of the loop of a letter through readers is a dimension**: `κ_I(b, c) = n_c^{-2} n_b n_c
∑_{i ∈ I} mult(x, i, b, c)`, `n_c^{-2}` times the trace of the part of `F(Y_x)` between `b` and `c` cut by the
readers of `I`. -/
theorem loopWeight_eq_trace (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (b c : Fin M.blocks) :
    M.loopWeight x I b c =
      ((M.size c : L.K) * M.size c)⁻¹ * trace (M.blockPart (R.refPassage laws x) b c * ∑ i ∈ I, R.reader x i) := by
  rw [trace_blockPart_readers M x I b c, MoritaLines.loopWeight]
  have hc := M.size_ne c
  have e : ∀ i ∈ I, ∑ μ : Fin (M.mult x i b c), ∑ j, ∑ y,
      R.conj (R.inner (M.line x i b c μ j (M.i0 c)) (R.unitAt x y)) *
        R.inner (M.line x i b c μ j (M.i0 c)) (R.unitAt x y) = (M.mult x i b c : L.K) * M.size b := by
    intro i _
    simp only [sum_line_unitAt M x i b c _ (M.i0 c), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  field_simp

end SymPlGH.Paper.LoopsBridge
