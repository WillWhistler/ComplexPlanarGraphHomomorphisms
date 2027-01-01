module

public import SymPlGH.Even.Direct.StripRange
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeDoubling
public import SymPlGH.Evaluation.Odd.Record.MultLinesOfMorita
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.RootColumn

/-!
# The cut cup spans the selected part of a cup word

Lemmas 14.36 and 14.37 (the cup of `L` restricted to the pair `(b, c)` is a nonzero
multiple of an isomorphism, Lemma 13.11), with Lemma 13.11, Section 14 and Lemma 13.23 (a selected letter is a
partial Morita line).

For the two-letter word `y y'` of line letters read at the slots `i, i'`, a bimodule map `X : R → F(Y_(y y'))` into the
selected part `S = Sel(i, i')` (left and right linear, `S X = X`) whose vector `m = X(1)` is nonzero at every block
`z_b` (`z_b m ≠ 0`) has range the whole selected part: `X Z₀ = S` for some `Z₀` (`MultLines.exists_mul_eq_selAt_pair`).
The vector `m` is central (`X(z) = z m = m z`), so in the lines of the selected word it has coefficients only at the
diagonal pairs `(b, b)`, on the diagonal of the matrix units, constant along it (`MultLines.coef_offDiag_of_central`,
`MultLines.coef_diag_of_central`). As `z_b m ≠ 0` at every block, every block carries a line `(b, b)` with a nonzero
constant `λ_b`; the partial bijections of the two line letters then leave no line at a pair `(b, c)` with `b ≠ c`
(`MoritaLines.eq_of_midx_pair`), and `e_(b,j,k) m = λ_b · line(b, b, j, k)`.

The nonvanishing at every block is the zigzag of the cup with a cap of the word, read through the reader of `y`, at a
letter `y` whose selected piece meets every block on the left (`MultLines.blockUnit_mulVec_ne_zero`): a nonzero vector
`x` of the selected piece at a left block `b` is `x = (1 ⊗ cap)(Θ_i cup ⊗ x)`, which vanishes when `z_b` kills the cut
cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **A two-letter word of line letters has lines only at pairs `(b, c)` with `b = c` once `(c, c)` carries one**: the
partial bijections of the two letters determine the left block from the right one. -/
theorem eq_of_midx_pair {y y' : Fin R.letters} (hy : M.isLine y) (hy' : M.isLine y')
    (i : Fin (R.readerCount y)) (i' : Fin (R.readerCount y')) {b c : Fin M.blocks}
    (ι : M.MIdx [⟨y, i⟩, ⟨y', i'⟩] b c) (ι₀ : M.MIdx [⟨y, i⟩, ⟨y', i'⟩] c c) : b = c := by
  obtain ⟨c₁, μ₁, c₂, μ₂, h₂⟩ := ι
  obtain ⟨d₁, ν₁, d₂, ν₂, h₂'⟩ := ι₀
  have e₂ : c₂ = c := h₂.down
  have e₂' : d₂ = c := h₂'.down
  have hμ₂ : 0 < M.mult y' i' c₁ c := e₂ ▸ μ₂.pos
  have hν₂ : 0 < M.mult y' i' d₁ c := e₂' ▸ ν₂.pos
  have e₁ : c₁ = d₁ := M.line_partial y' hy' i' c₁ d₁ c hμ₂ hν₂
  have hμ₁ : 0 < M.mult y i b d₁ := e₁ ▸ μ₁.pos
  exact M.line_partial y hy i b c d₁ hμ₁ ν₁.pos

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-! ## Central vectors in the lines of a word -/

section Central

variable {u : List (Fin R.letters)} (m : R.Reg × WordIdx R.letterDim u → L.K)
  (hc : ∀ z, passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z *ᵥ m =
    (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ m)
include hc

/-- **A central vector has no coefficient at a pair of different blocks.** -/
theorem coef_offDiag_of_central (s : SelOver R u) {b c : Fin M.blocks} (hbc : b ≠ c) (ι : M.MIdx s.1 b c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) : ML.basisCoef ⟨s, b, c, ι, j, k⟩ m = 0 := by
  have h := congrArg (ML.basisCoef ⟨s, b, c, ι, j, k⟩) (hc (M.unit b j j))
  rw [ML.basisCoef_rightUnit', ML.basisCoef_leftUnit] at h
  rw [dite_eq_right hbc] at h
  simp only [dite_true, ite_true] at h
  exact h.symm

/-- **A central vector has diagonal coefficients at a pair `(b, b)`, constant along the diagonal.** -/
theorem coef_diag_of_central (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b b) (j k k' : Fin (M.size b)) :
    ML.basisCoef ⟨s, b, b, ι, k, k'⟩ m = if k = k' then ML.basisCoef ⟨s, b, b, ι, j, j⟩ m else 0 := by
  have h := congrArg (ML.basisCoef ⟨s, b, b, ι, j, k'⟩) (hc (M.unit b j k))
  rw [ML.basisCoef_rightUnit', ML.basisCoef_leftUnit] at h
  simp only [dite_true, ite_true] at h
  exact h.symm

end Central

/-- The basis coefficient at zero is zero. -/
theorem basisCoef_zero {u : List (Fin R.letters)} (q : M.BasisIdx u) : ML.basisCoef q 0 = 0 := by
  have h := ML.basisCoef_smul q 0 0
  rw [zero_smul, zero_mul] at h
  exact h

/-- **A vector with all coefficients zero is zero**; so a nonzero vector has a nonzero coefficient. -/
theorem exists_basisCoef_ne_zero {u : List (Fin R.letters)} {x : R.Reg × WordIdx R.letterDim u → L.K} (hx : x ≠ 0) :
    ∃ q : M.BasisIdx u, ML.basisCoef q x ≠ 0 := by
  by_contra hall
  exact hx (ML.eq_of_basisCoef fun q => by
    rw [ML.basisCoef_zero]
    by_contra hq
    exact hall ⟨q, hq⟩)

/-- **The coefficients of a vector selected at one selected word vanish at the other selected words.** -/
theorem basisCoef_eq_zero_of_sel {u : List (Fin R.letters)} (s₀ : SelOver R u) {x : R.Reg × WordIdx R.letterDim u → L.K}
    (hx : R.selAt laws u (R.posOf s₀.1) *ᵥ x = x) (q : M.BasisIdx u) (hq : q.1 ≠ s₀) : ML.basisCoef q x = 0 := by
  have h : R.selAt laws u (R.posOf s₀.1) = R.selOn laws u (· = s₀) := by
    classical
    unfold RecordDatum.selOn
    rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left rfl]
    · intro s _ hs
      rw [ite_eq_right hs]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← hx, h, ML.basisCoef_selOn]
  exact ite_eq_right hq

end MultLines

/-- **The selected word of the word `y y'` at the slots `i, i'`.** -/
def pairSel {y y' : Fin R.letters} (i : Fin (R.readerCount y)) (i' : Fin (R.readerCount y')) : SelOver R [y, y'] :=
  ⟨[⟨y, i⟩, ⟨y', i'⟩], rfl⟩

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-! ## The cut cup of a pair of line letters -/

section Pair

variable {y y' : Fin R.letters} (i : Fin (R.readerCount y)) (i' : Fin (R.readerCount y'))

omit ML in
/-- The summed readers of the selected word of a pair are its transported readers. -/
theorem selAt_pair_eq_selOn :
    R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) = R.selOn laws [y, y'] (· = pairSel i i') := by
  classical
  unfold RecordDatum.selOn
  rw [Finset.sum_eq_single (pairSel i i')]
  · rw [ite_eq_left rfl]
    rfl
  · intro s _ hs
    rw [ite_eq_right hs]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit ML in
/-- Every member of a pair selection of lines is a line. -/
theorem pair_lines (hy : M.isLine y) (hy' : M.isLine y') : ∀ s ∈ (pairSel i i').1, M.isLine s.1 := by
  intro s hs
  simp only [pairSel, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hy
  · exact hy'

variable (m : R.Reg × WordIdx R.letterDim [y, y'] → L.K)
  (hc : ∀ z, passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) [y, y']) z *ᵥ m =
    (leftMulR (R.regAlgebra laws) z ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m)
  (hS : R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) *ᵥ m = m)

include hc hS in
/-- **A central selected vector nonzero at the block `b` has a nonzero diagonal coefficient at a line `(b, b)`**, the
same at every index of the diagonal. -/
theorem exists_diag_of_blockUnit (b : Fin M.blocks)
    (hb : (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m ≠ 0) :
    ∃ ι : M.MIdx (pairSel i i').1 b b, ∀ j, ML.basisCoef ⟨pairSel i i', b, b, ι, j, j⟩ m ≠ 0 := by
  have hsum : (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m =
      ∑ j, (leftMulR (R.regAlgebra laws) (M.unit b j j) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m := by
    rw [MoritaLines.blockUnit, R.leftMulR_finsum laws, sum_kronecker', Matrix.sum_mulVec]
  rw [hsum] at hb
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨⟨s, b', c', ι', j', k'⟩, hq⟩ := ML.exists_basisCoef_ne_zero hj₀
  rw [ML.basisCoef_leftUnit] at hq
  by_cases hbb : b = b'
  · subst hbb
    simp only [↓reduceDIte] at hq
    by_cases hjj : j₀ = j'
    · subst hjj
      simp only [↓reduceIte] at hq
      by_cases hbc : b = c'
      · subst hbc
        by_cases hs : s = pairSel i i'
        · subst hs
          refine ⟨ι', fun j => ?_⟩
          rw [ML.coef_diag_of_central m hc (pairSel i i') b ι' j j₀ k'] at hq
          by_cases hk : j₀ = k'
          · rw [ite_eq_left hk] at hq
            exact hq
          · rw [ite_eq_right hk] at hq
            exact absurd rfl hq
        · exact absurd (ML.basisCoef_eq_zero_of_sel (pairSel i i') hS _ hs) hq
      · exact absurd (ML.coef_offDiag_of_central m hc s hbc ι' j₀ k') hq
    · rw [ite_eq_right hjj] at hq
      exact absurd rfl hq
  · rw [dite_eq_right hbb] at hq
    exact absurd rfl hq

include hc hS in
/-- **A matrix unit of a block on a central selected vector**: `e_(b, j, k) m = λ · line(b, b, j, k)`, with `λ` the
diagonal coefficient of `m` at the line `(b, b)`. -/
theorem leftUnit_mulVec_central (hy : M.isLine y) (hy' : M.isLine y') (b : Fin M.blocks)
    (ι : M.MIdx (pairSel i i').1 b b) (j k : Fin (M.size b)) :
    (leftMulR (R.regAlgebra laws) (M.unit b j k) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m =
      ML.basisCoef ⟨pairSel i i', b, b, ι, j, j⟩ m • M.basisVec hsize ⟨pairSel i i', b, b, ι, j, k⟩ := by
  have := M.midx_subsingleton _ (pair_lines (M := M) i i' hy hy') b b
  apply ML.eq_of_basisCoef
  rintro ⟨s, b', c', ι', j', k'⟩
  rw [ML.basisCoef_leftUnit, ML.basisCoef_smul, ML.basisCoef_basisVec]
  by_cases hbb : b = b'
  · subst hbb
    simp only [↓reduceDIte]
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte]
      by_cases hbc : b = c'
      · subst hbc
        rw [ML.coef_diag_of_central m hc s b ι' j k k']
        by_cases hs : s = pairSel i i'
        · subst hs
          obtain rfl : ι' = ι := Subsingleton.elim _ _
          by_cases hkk : k = k'
          · subst hkk
            simp
          · have hne : (⟨pairSel i i', b, b, ι', j, k⟩ : M.BasisIdx [y, y']) ≠ ⟨pairSel i i', b, b, ι', j, k'⟩ :=
              fun h => hkk ((MultLines.basisIdx_mk_eq_iff _ _ _ _ _ _ _ _ _).mp h).2.2
            rw [ite_eq_right hkk, ite_eq_right hne, mul_zero]
        · have h0 : ML.basisCoef ⟨s, b, b, ι', j, j⟩ m = 0 := ML.basisCoef_eq_zero_of_sel (pairSel i i') hS _ hs
          have hne : (⟨pairSel i i', b, b, ι, j, k⟩ : M.BasisIdx [y, y']) ≠ ⟨s, b, b, ι', j, k'⟩ :=
            fun h => hs (congrArg (fun r : M.BasisIdx [y, y'] => r.1) h).symm
          rw [h0, ite_eq_right hne, mul_zero]
          split_ifs <;> rfl
      · have hne : (⟨pairSel i i', b, b, ι, j, k⟩ : M.BasisIdx [y, y']) ≠ ⟨s, b, c', ι', j, k'⟩ :=
          fun h => hbc (congrArg (fun r : M.BasisIdx [y, y'] => r.2.2.1) h)
        rw [ML.coef_offDiag_of_central m hc s hbc ι' k k', ite_eq_right hne, mul_zero]
    · have hne : (⟨pairSel i i', b, b, ι, j, k⟩ : M.BasisIdx [y, y']) ≠ ⟨s, b, c', ι', j', k'⟩ :=
        fun h => hjj (Fin.ext (congrArg (fun r : M.BasisIdx [y, y'] => (r.2.2.2.2.1 : ℕ)) h))
      rw [ite_eq_right hjj, ite_eq_right hne, mul_zero]
  · have hne : (⟨pairSel i i', b, b, ι, j, k⟩ : M.BasisIdx [y, y']) ≠ ⟨s, b', c', ι', j', k'⟩ :=
      fun h => hbb (congrArg (fun r : M.BasisIdx [y, y'] => r.2.1) h)
    rw [dite_eq_right hbb, ite_eq_right hne, mul_zero]

variable (hy : M.isLine y) (hy' : M.isLine y')
  (X : Matrix (R.Reg × WordIdx R.letterDim [y, y']) (R.Reg × WordIdx R.letterDim []) L.K)
  (hXl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) * X =
    X * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)))
  (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) [y, y']) X)
  (hXS : R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) * X = X)
  (hnz : ∀ b, (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ
    (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ
      (X *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) ≠ 0)

include hXl in
/-- **A left-linear map from the empty word is left multiplication on its vector at the unit**: `X(x) = x · X(1)`. -/
theorem mulVec_eq_leftMul_unit (x : R.Reg → L.K) :
    X *ᵥ (fun p : R.Reg × WordIdx R.letterDim [] => x p.1) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ
        (X *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) := by
  have hx : (fun p : R.Reg × WordIdx R.letterDim [] => x p.1) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) *ᵥ
        (fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) := by
    funext ⟨r, t⟩
    have h := congrFun (R.leftMulR_mulVec_unit laws x) r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
      at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Fintype.sum_unique]
    simp
  rw [hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXl]

include hXl hXr in
/-- **The vector at the unit of a bimodule map from the empty word is central**: `m · z = z · m`. -/
theorem central_of_bimodule (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) [y, y']) z *ᵥ
        (X *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) =
      (leftMulR (R.regAlgebra laws) z ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ
        (X *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) := by
  rw [Matrix.mulVec_mulVec, ← hXr z, ← Matrix.mulVec_mulVec]
  have h : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) z *ᵥ
      (fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) = fun p => z p.1 := by
    change passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z *ᵥ
      (fun p : R.Reg × Unit => R.unit p.1) = _
    rw [MoritaLines.passRightAct_nil_mulVec]
    funext p
    rw [R.prod_unit_left' laws]
  rw [h, mulVec_eq_leftMul_unit X hXl z]

include ML hy hy' hXl hXr hXS hnz in
/-- **The range of the cut cup** (Lemma 13.11, the cup of a line restricted to a pair of blocks
being a nonzero multiple of
an isomorphism): a left- and right-linear map `X` from the empty word into the selected part of the word `y y'` of
line letters at the slots `i, i'`, nonzero at every block on its vector at the unit, maps onto the selected part:
`X Z₀ = Sel(i, i')` for some `Z₀`. -/
theorem exists_mul_eq_selAt_pair :
    ∃ Z₀ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      X * Z₀ = R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) := by
  classical
  set m := X *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1 with hm
  have hc := central_of_bimodule X hXl hXr
  have hS : R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) *ᵥ m = m := by
    rw [hm, Matrix.mulVec_mulVec, hXS]
  have hsub : ∀ b c, Subsingleton (M.MIdx (pairSel i i').1 b c) :=
    M.midx_subsingleton _ (pair_lines (M := M) i i' hy hy')
  have hpre : ∀ p : M.BasisIdx [y, y'], ∃ x : R.Reg × WordIdx R.letterDim [] → L.K,
      X *ᵥ x = if p.1 = pairSel i i' then M.basisVec hsize p else 0 := by
    rintro ⟨s, b, c, ι, j, k⟩
    by_cases hs : s = pairSel i i'
    · subst hs
      rw [ite_eq_left rfl]
      obtain ⟨ι₀, -⟩ := ML.exists_diag_of_blockUnit i i' m hc hS c (hnz c)
      obtain rfl : b = c := M.eq_of_midx_pair hy hy' i i' ι ι₀
      obtain ⟨ι₁, hι₁⟩ := ML.exists_diag_of_blockUnit i i' m hc hS b (hnz b)
      have := hsub b b
      obtain rfl : ι = ι₁ := Subsingleton.elim _ _
      refine ⟨fun p => ((ML.basisCoef ⟨pairSel i i', b, b, ι, j, j⟩ m)⁻¹ • M.unit b j k) p.1, ?_⟩
      rw [mulVec_eq_leftMul_unit X hXl, R.leftMulR_smul laws, Matrix.smul_kronecker, Matrix.smul_mulVec,
        ← hm, ML.leftUnit_mulVec_central i i' m hc hS hy hy' b ι j k, smul_smul, inv_mul_cancel₀ (hι₁ j),
        one_smul]
    · refine ⟨0, ?_⟩
      rw [Matrix.mulVec_zero, ite_eq_right hs]
  choose xp hxp using hpre
  refine ⟨Matrix.of fun r q => ∑ p, ML.basisCoef p (fun t => if q = t then 1 else 0) * xp p r, ?_⟩
  apply mat_ext_mulVec
  intro w
  rw [← Matrix.mulVec_mulVec]
  have hZ : (Matrix.of fun r q => ∑ p, ML.basisCoef p (fun t => if q = t then (1 : L.K) else 0) * xp p r) *ᵥ w =
      ∑ p, ML.basisCoef p w • xp p := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hlin : ML.basisCoef p w = ∑ q, w q * ML.basisCoef p (fun t => if q = t then (1 : L.K) else 0) := by
      conv_lhs => rw [pi_eq_sum_univ w]
      rw [ML.basisCoef_finsetSum]
      exact Finset.sum_congr rfl fun q _ => ML.basisCoef_smul p (w q) _
    rw [hlin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hZ, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hxp]
  rw [selAt_pair_eq_selOn]
  conv_rhs => rw [ML.basis_expand (R.selOn laws [y, y'] (· = pairSel i i') *ᵥ w)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ML.basisCoef_selOn]
  by_cases hp : p.1 = pairSel i i'
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, smul_zero, zero_smul]

end Pair

/-- **A node whose image the summed readers kill reads no row supported on them**
(Lemmas 14.36 and 14.37 off the matched
positions): if `E U = 0` for the summed readers `E` of the selected words satisfying `P`, the composite of a probe row
supported on their basis indices with the local matrix of the node is zero, at every twist. -/
theorem compProgram_eq_zero_of_kill {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (P : SelOver R v → Prop)
    (hK : R.selOn laws v P * R.unitOf laws e ℓ = 0) (G : M.PRow) (hG : ∀ r o q, G ⟨v, r⟩ o q ≠ 0 → P r.1) :
    M.compP v (ML.lmat e ℓ h) G = 0 := by
  funext ⟨u', p⟩ o q
  unfold MoritaLines.compP
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : P r.1
  · by_cases hu : u' = u
    · subst hu
      rw [ML.lmat_mk]
      have hsel := ML.basisCoef_selOn P r ((R.unitOf laws e ℓ *
        (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') L.K))) *ᵥ M.basisVec hsize p)
      rw [ite_eq_left hr, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hK, Matrix.zero_mul, Matrix.zero_mulVec,
        ML.basisCoef_zero] at hsel
      have ht : ML.trow e ℓ h p r = 0 := hsel.symm
      rw [ht, mul_zero]
    · have hl : ML.lmat e ℓ h ⟨u', p⟩ ⟨v, r⟩ = 0 := by
        unfold lmat
        exact dite_eq_right hu
      rw [hl, mul_zero]
  · have hG0 : G ⟨v, r⟩ o q = 0 := by
      by_contra hG0
      exact hr (hG r o q hG0)
    rw [hG0, zero_mul]



end MultLines

end SymPlGH.Evaluation.Odd.Record
