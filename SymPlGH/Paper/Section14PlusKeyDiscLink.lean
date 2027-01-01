module

public import SymPlGH.Paper.Section14PlusDiscLinkDisc

/-!
# A value at a station and its operator at fronts that depend on the tuple (Section 14.10, after Lemma 14.55)

The value `val_Δ(z, ω)` of a disc is read at the numbers that the runs carry at its front, and these depend on the
tuple `z`. Two values at different numbers are vectors of the same space: the probe row `mrow V sv c` reads the value in
the fixed lines of the simple bimodules of the front, whatever the numbers of the selected word `sv`. Here the
comparison of Section 14.10 is made at two selected words `sv`, `sv'` with the same letters: the value at a station and
its operator `W^* W` still determine each other up to scalars.

* `lv_sum_basisVec`, `inner_basisVec_line`, `lineCoef_eq_of_sum_eq`: the lines of a selected word at one outer pair, as a
  column on which the left action of the reference acts through the coordinates of the left block;
* `blocks_eq_of_gram_eq`: **two twisted values with the same operator at the station have one left block**;
* `basisRow_smul_of_gram_eq_twisted₂`: **the rank-one step at two selected words**;
* `mrow_smul_of_gram_eq_twisted₂`, `station_eq_smul_of_mrow₂`: the probe rows at the two words are proportional exactly
  when the operators are;
* `stationRow_valOpLink₂`: **the value at a station and the operator are linked at fronts depending on the tuple**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Link2

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

variable {u v : List (Fin R.letters)}

include ML in
/-- **The left action of the reference on the lines of a selected word at one outer pair**: through the coordinates of
the left block. -/
theorem lv_basisVec (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) (x : R.Reg → L.K) (j : Fin (M.size b)) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
        M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩ =
      ∑ j₁, M.coord x b j₁ j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j₁, k⟩ := by
  classical
  subst ev
  have hx := M.expand x
  have e1 : leftMulR (R.regAlgebra laws) x =
      ∑ b' : Fin M.blocks, ∑ j' : Fin (M.size b'), ∑ k' : Fin (M.size b'),
        M.coord x b' j' k' • leftMulR (R.regAlgebra laws) (M.unit b' j' k') := by
    conv_lhs => rw [hx]
    simp only [R.leftMulR_finsum laws, R.leftMulR_smul laws]
  rw [e1, sum_kronecker', Matrix.sum_mulVec, Finset.sum_eq_single b]
  · rw [sum_kronecker', Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [sum_kronecker', Matrix.sum_mulVec, Finset.sum_eq_single j]
    · rw [Matrix.smul_kronecker, Matrix.smul_mulVec, ML.basisVec_leftUnit b j₁ j]
    · intro k' _ hk
      rw [Matrix.smul_kronecker, Matrix.smul_mulVec]
      change _ • ((leftMulR (R.regAlgebra laws) (M.unit b j₁ k') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ
          M.mline hsize sw b c ι j k) = 0
      rw [ML.line_left]
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b' _ hb
    rw [sum_kronecker', Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [sum_kronecker', Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [Matrix.smul_kronecker, Matrix.smul_mulVec]
    change _ • ((leftMulR (R.regAlgebra laws) (M.unit b' j' k') ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ
        M.mline hsize sw b c ι j k) = 0
    rw [ML.line_left]
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

include ML in
/-- **The left action on a combination of the lines at one outer pair**, through the coordinates of the left block. -/
theorem lv_sum_basisVec (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) (x : R.Reg → L.K) (a : Fin (M.size b) → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
        (∑ j, a j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩) =
      ∑ j₁, (∑ j, M.coord x b j₁ j * a j) • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j₁, k⟩ := by
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, lv_basisVec ML, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit ML in
/-- The inner product is linear in a finite combination on the right. -/
theorem inner_sum_right' {X ι : Type} [Fintype X] (s : Finset ι) (w : X → L.K) (a : ι → L.K) (x : ι → X → L.K) :
    R.inner w (∑ j ∈ s, a j • x j) = ∑ j ∈ s, a j * R.inner w (x j) := by
  simp only [RecordDatum.inner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit ML in
/-- The inner product is conjugate-linear in a finite combination on the left. -/
theorem inner_sum_left' {X ι : Type} [Fintype X] (s : Finset ι) (w : X → L.K) (a : ι → L.K) (x : ι → X → L.K) :
    R.inner (∑ j ∈ s, a j • x j) w = ∑ j ∈ s, R.conj (a j) * R.inner (x j) w := by
  simp only [RecordDatum.inner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include ML in
/-- **The lines at one outer pair are orthogonal with the norm of their index.** -/
theorem inner_basisVec_line (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) (j j' : Fin (M.size b)) :
    R.inner (M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩) (M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j', k⟩) =
      if j = j' then ML.norm sw b c ι else 0 := by
  subst ev
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, ML.line_orth]
  by_cases h : j = j' <;> simp [h]

include ML in
/-- The coefficient of a combination of the lines at one outer pair, read by an inner product. -/
theorem inner_basisVec_sum (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) (a : Fin (M.size b) → L.K) (j₀ : Fin (M.size b)) :
    R.inner (M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j₀, k⟩) (∑ j, a j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩) =
      a j₀ * ML.norm sw b c ι := by
  rw [inner_sum_right']
  simp only [inner_basisVec_line ML, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

include ML in
/-- **A combination of the lines at one outer pair determines its coefficients.** -/
theorem lineCoef_eq_of_sum_eq (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) {a a' : Fin (M.size b) → L.K}
    (h : ∑ j, a j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩ =
      ∑ j, a' j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩) : a = a' := by
  funext j₀
  have e := congrArg (R.inner (M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j₀, k⟩)) h
  rw [inner_basisVec_sum ML, inner_basisVec_sum ML] at e
  exact mul_right_cancel₀ (ML.norm_ne sw b c ι) e

include ML in
/-- **The inner product of two combinations of the lines at one outer pair.** -/
theorem inner_sum_basisVec (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) (a a' : Fin (M.size b) → L.K) :
    R.inner (∑ j, a j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩)
        (∑ j, a' j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩) =
      ML.norm sw b c ι * ∑ j, R.conj (a j) * a' j := by
  rw [inner_sum_left']
  simp only [inner_basisVec_sum ML, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include ML in
/-- **A matrix unit of the left block acts on the lines at one outer pair as on a column.** -/
theorem unit_basisVec_line (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k : Fin (M.size c)) (j₁ j₂ j : Fin (M.size b)) :
    (leftMulR (R.regAlgebra laws) (M.unit b j₁ j₂) ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K))
        *ᵥ M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩ =
      if j = j₂ then M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j₁, k⟩ else 0 := by
  rw [lv_basisVec ML]
  simp only [M.coord_unit, dite_true]
  by_cases h : j = j₂
  · subst h
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j' _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [Ne.symm h]

omit ML in
/-- **Gram data between proportional vectors, up to a nonzero factor.** -/
theorem eq_smul_of_gram_mul {X : Type} [Fintype X] {Y₀ Y Y₀' Y' : X → L.K} {α α' t κ : L.K} (hY : Y = α • Y₀)
    (hY' : Y' = α' • Y₀') (h₀ : Y₀' = t • Y₀) (hN : R.inner Y₀ Y₀ ≠ 0) (hκ : κ ≠ 0)
    (g₀ : R.inner Y₀' Y₀' = κ * R.inner Y₀ Y₀) (g₁ : R.inner Y₀' Y' = κ * R.inner Y₀ Y) : Y' = t • Y := by
  subst hY hY' h₀
  have e₁ : ∀ (a : L.K), R.inner Y₀ (a • Y₀) = a * R.inner Y₀ Y₀ := fun a => by
    rw [show R.inner Y₀ (a • Y₀) = R.inner ((1 : L.K) • Y₀) (a • Y₀) by rw [one_smul], inner_smul_smul, map_one,
      one_mul]
  rw [inner_smul_smul] at g₀
  rw [e₁, smul_smul, inner_smul_smul] at g₁
  have ht : R.conj t * t = κ := mul_right_cancel₀ hN g₀
  have hα : α = α' := by
    have : κ * (α * R.inner Y₀ Y₀) = κ * (α' * R.inner Y₀ Y₀) := by
      rw [← g₁, show R.conj t * (α' * t) = α' * (R.conj t * t) by ring, ht]
      ring
    exact mul_right_cancel₀ hN (mul_left_cancel₀ hκ this)
  rw [hα, smul_comm]

include ML in
/-- **A twisted value kills the basis vectors whose left block is not carried to the left block of the front.** -/
theorem mulVec_basisVec_eq_zero_of_block {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hX : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X)
    (φ : Matrix R.Reg R.Reg L.K) (hmul : ∀ a w, φ *ᵥ R.prod a w = R.prod (φ *ᵥ a) (φ *ᵥ w))
    (τ : Equiv.Perm (Fin M.blocks)) (hτ : ∀ β, φ *ᵥ M.blockUnit β = M.blockUnit (τ β)) (hXT : R.TwistedBy laws φ X)
    {sw : SelWord R} (ew : sw.letters = v) (hl : ∀ y ∈ sw, M.isLine y.1) (hXs : SelectedIn laws X sw)
    (c : Fin M.blocks) {b₀ : Fin M.blocks} (hb : M.leftOf sw c = some b₀) (s : SelOver R u) (b : Fin M.blocks)
    (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) (k : Fin (M.size c)) (hτb : τ b ≠ b₀) :
    X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ = 0 := by
  subst ew
  have hLv : ∀ a w : R.Reg → L.K,
      (leftMulR (R.regAlgebra laws) (R.prod a w) ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) =
        (leftMulR (R.regAlgebra laws) a ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *
          (leftMulR (R.regAlgebra laws) w ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) :=
    fun a w => by rw [R.leftMulR_prod laws, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e1 : X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
      (leftMulR (R.regAlgebra laws) (φ *ᵥ M.unit b j j) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ (X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩) := by
    conv_lhs => rw [← ML.basisVec_leftUnit b j j s c ι k]
    rw [Matrix.mulVec_mulVec, hXT, ← Matrix.mulVec_mulVec]
  have hfe : φ *ᵥ M.unit b j j = R.prod (M.blockUnit (τ b)) (φ *ᵥ M.unit b j j) := by
    rw [← hτ, ← hmul, prod_blockUnit_unit (laws := laws)]
  have e2 : X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
      (leftMulR (R.regAlgebra laws) (M.blockUnit (τ b)) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ (X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩) := by
    conv_lhs => rw [e1, hfe, hLv, ← Matrix.mulVec_mulVec, ← e1]
  rw [e2, image_basisVec_span ML hX rfl hl hXs s b c b₀ ι j k hb, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [Matrix.mulVec_smul, blockUnit_basisVec ML]
  simp [hτb]

include ML in
/-- The row of a map at a basis vector it kills is zero. -/
theorem basisRow_eq_zero_of_mulVec {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {p : M.BasisIdx u} (h : X *ᵥ M.basisVec hsize p = 0) (q : M.BasisIdx v) : ML.basisRow X p q = 0 := by
  unfold MultLines.basisRow MultLines.basisCoef
  rw [h]
  simp [RecordDatum.inner]

include ML in
/-- **The rank-one step at two selected words**: for right-linear maps twisted on the left by one multiplicative
invertible `φ` (permuting the blocks by `τ`), with their images in the selected parts of two selected words `sv`, `sv'`
of line letters with the same letters and the same left block `b₀` at the station `c`, if their values at `c` have the
same operator `W^* W`, the rows of the second at the lines of `sv'` are a multiple of the rows of the first at the
lines of `sv`. -/
theorem basisRow_smul_of_gram_eq_twisted₂
    {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    (φ φ' : Matrix R.Reg R.Reg L.K) (hmul : ∀ a w, φ *ᵥ R.prod a w = R.prod (φ *ᵥ a) (φ *ᵥ w))
    (hφ : φ * φ' = 1) (τ : Equiv.Perm (Fin M.blocks)) (hτ : ∀ β, φ *ᵥ M.blockUnit β = M.blockUnit (τ β))
    (hT : R.TwistedBy laws φ V) (hT' : R.TwistedBy laws φ V') {sv sv' : SelWord R} (ev : sv.letters = v)
    (ev' : sv'.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1) (hl' : ∀ y ∈ sv', M.isLine y.1)
    (hsel : SelectedIn laws V sv) (hsel' : SelectedIn laws V' sv') (c : Fin M.blocks) {b₀ : Fin M.blocks}
    (hb : M.leftOf sv c = some b₀) (hb' : M.leftOf sv' c = some b₀)
    (hG : R.adj (V * wordStation laws M u c) * (V * wordStation laws M u c) =
      R.adj (V' * wordStation laws M u c) * (V' * wordStation laws M u c))
    (hnz : V * wordStation laws M u c ≠ 0) :
    ∃ t : L.K, ∀ (p : M.BasisIdx u) (j' : Fin (M.size b₀)) (k : Fin (M.size c)),
      ML.basisRow V' p ⟨⟨sv', ev'⟩, b₀, c, M.lineIdx sv' b₀ c hb', j', k⟩ =
        t * ML.basisRow V p ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩ := by
  classical
  set St := wordStation laws M u c with hSt
  set line := M.lineIdx sv b₀ c hb with hline
  set line' := M.lineIdx sv' b₀ c hb' with hline'
  set Lv : (R.Reg → L.K) → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K :=
    fun x => leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)
    with hLvdef
  set B : Fin (M.size c) → Fin (M.size b₀) → (R.Reg × WordIdx R.letterDim v → L.K) :=
    fun k j => M.basisVec hsize ⟨⟨sv, ev⟩, b₀, c, line, j, k⟩ with hBdef
  set B' : Fin (M.size c) → Fin (M.size b₀) → (R.Reg × WordIdx R.letterDim v → L.K) :=
    fun k j => M.basisVec hsize ⟨⟨sv', ev'⟩, b₀, c, line', j, k⟩ with hB'def
  have gram : ∀ x y, R.inner ((V * St) *ᵥ x) ((V * St) *ᵥ y) = R.inner ((V' * St) *ᵥ x) ((V' * St) *ᵥ y) := by
    intro x y
    rw [R.inner_mulVec_adj laws, Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec, ← R.inner_mulVec_adj laws]
  have hst : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u),
      (X * St) *ᵥ M.basisVec hsize p = if p.2.2.1 = c then X *ᵥ M.basisVec hsize p else 0 := by
    intro X p
    rw [← Matrix.mulVec_mulVec, hSt, wordStation_basisVec ML]
    split_ifs <;> simp
  have hcorner : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K),
      R.TwistedBy laws φ X → ∀ (s : SelOver R u) (b c' : Fin M.blocks) (ι : M.MIdx s.1 b c') (j : Fin (M.size b))
      (k : Fin (M.size c')) (j₁ : Fin (M.size b)),
      X *ᵥ M.basisVec hsize ⟨s, b, c', ι, j₁, k⟩ = Lv (φ *ᵥ M.unit b j₁ j) *ᵥ (X *ᵥ M.basisVec hsize ⟨s, b, c', ι, j, k⟩) := by
    intro X hX s b c' ι j k j₁
    rw [← ML.basisVec_leftUnit b j₁ j s c' ι k, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
  have ek : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K),
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X →
      ∀ (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) (k k₀ : Fin (M.size c)),
      X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k₀ k) *ᵥ
          (X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k₀⟩) := by
    intro X hX s b ι j k k₀
    rw [← ML.basisVec_rightUnit' c k₀ k s b ι j, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
  have hR : ∀ (k₀ k : Fin (M.size c)) (a : Fin (M.size b₀) → L.K),
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k₀ k) *ᵥ (∑ j, a j • B k₀ j) =
        ∑ j, a j • B k j := by
    intro k₀ k a
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, ML.basisVec_rightUnit' c k₀ k]
  have hR' : ∀ (k₀ k : Fin (M.size c)) (a : Fin (M.size b₀) → L.K),
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k₀ k) *ᵥ (∑ j, a j • B' k₀ j) =
        ∑ j, a j • B' k j := by
    intro k₀ k a
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, ML.basisVec_rightUnit' c k₀ k]
  have hspan : ∀ (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) (k : Fin (M.size c)),
      V *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
        ∑ j', ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨⟨sv, ev⟩, b₀, c, line, j', k⟩ • B k j' :=
    fun s b ι j k => image_basisVec_span ML hV ev hl hsel s b c b₀ ι j k hb
  have hspan' : ∀ (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) (k : Fin (M.size c)),
      V' *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
        ∑ j', ML.basisRow V' ⟨s, b, c, ι, j, k⟩ ⟨⟨sv', ev'⟩, b₀, c, line', j', k⟩ • B' k j' :=
    fun s b ι j k => image_basisVec_span ML hV' ev' hl' hsel' s b c b₀ ι j k hb'
  -- a basis vector with a nonzero value at the station
  have hex : ∃ p : M.BasisIdx u, (V * St) *ᵥ M.basisVec hsize p ≠ 0 := by
    by_contra h
    push Not at h
    apply hnz
    refine matrix_eq_of_mulVec_forall fun y => ?_
    rw [ML.basis_expand y, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h p, Matrix.zero_mulVec]
  obtain ⟨⟨s₀, b₀', c₀, ι₀, j₀, k₀⟩, hp₀⟩ := hex
  rw [hst] at hp₀
  by_cases hc₀ : c₀ = c
  swap
  · exact absurd (by simp only [hc₀, ↓reduceIte] at hp₀ ⊢) hp₀
  subst c₀
  simp only [↓reduceIte] at hp₀
  have hτ0 : τ b₀' = b₀ := by
    by_contra h
    exact hp₀ (mulVec_basisVec_eq_zero_of_block ML hV φ hmul τ hτ hT ev hl hsel c hb _ _ _ _ _ h)
  have hP0' : V' *ᵥ M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩ ≠ 0 := by
    intro h0
    have e := gram (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩) (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩)
    rw [hst, hst] at e
    simp only [↓reduceIte, h0] at e
    exact inner_self_ne_zero (laws := laws) hp₀ (e.trans (by simp [RecordDatum.inner]))
  -- the coefficients at the input index `(j₀, k₀)`
  let y : (s : SelOver R u) → M.MIdx s.1 b₀' c → Fin (M.size b₀) → L.K :=
    fun s ι j' => ML.basisRow V ⟨s, b₀', c, ι, j₀, k₀⟩ ⟨⟨sv, ev⟩, b₀, c, line, j', k₀⟩
  let y' : (s : SelOver R u) → M.MIdx s.1 b₀' c → Fin (M.size b₀) → L.K :=
    fun s ι j' => ML.basisRow V' ⟨s, b₀', c, ι, j₀, k₀⟩ ⟨⟨sv', ev'⟩, b₀, c, line', j', k₀⟩
  have hYV : ∀ s ι, V *ᵥ M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩ = ∑ j', y s ι j' • B k₀ j' :=
    fun s ι => hspan s b₀' ι j₀ k₀
  have hYV' : ∀ s ι, V' *ᵥ M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩ = ∑ j', y' s ι j' • B' k₀ j' :=
    fun s ι => hspan' s b₀' ι j₀ k₀
  set f := φ *ᵥ M.unit b₀' j₀ j₀ with hfdef
  have hf := twisted_corner (laws := laws) φ φ' hmul hφ b₀' j₀
  have hfixc : ∀ s ι, (fun j₁ => ∑ j, M.coord f b₀ j₁ j * y s ι j) = y s ι := by
    intro s ι
    have e := hcorner V hT s b₀' c ι j₀ k₀ j₀
    rw [hYV, lv_sum_basisVec ML] at e
    exact (lineCoef_eq_of_sum_eq ML sv ev b₀ c line k₀ e).symm
  have hfixc' : ∀ s ι, (fun j₁ => ∑ j, M.coord f b₀ j₁ j * y' s ι j) = y' s ι := by
    intro s ι
    have e := hcorner V' hT' s b₀' c ι j₀ k₀ j₀
    rw [hYV', lv_sum_basisVec ML] at e
    exact (lineCoef_eq_of_sum_eq ML sv' ev' b₀ c line' k₀ e).symm
  have hfixB : ∀ a : Fin (M.size b₀) → L.K, (fun j₁ => ∑ j, M.coord f b₀ j₁ j * a j) = a →
      Lv f *ᵥ (∑ j, a j • B k₀ j) = ∑ j, a j • B k₀ j := by
    intro a ha
    simp only [hLvdef, hBdef]
    rw [lv_sum_basisVec ML]
    exact Finset.sum_congr rfl fun j₁ _ => by rw [show (∑ j, M.coord f b₀ j₁ j * a j) = a j₁ from congrFun ha j₁]
  have hB : ∀ j₁ j₂ j, (leftMulR (R.regAlgebra laws) (M.unit b₀ j₁ j₂) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ B k₀ j = if j = j₂ then B k₀ j₁ else 0 :=
    fun j₁ j₂ j => unit_basisVec_line ML sv ev b₀ c line k₀ j₁ j₂ j
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, y s₀ ι₀ j₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hp₀
    rw [hYV]
    simp [h]
  obtain ⟨j₁', hj₁'⟩ : ∃ j₁, y' s₀ ι₀ j₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hP0'
    rw [hYV']
    simp [h]
  obtain ⟨t, ht⟩ := proportional_of_corner (laws := laws) b₀ (B k₀) hB _ _ hf (y s₀ ι₀) (y' s₀ ι₀)
    (hfixB _ (hfixc s₀ ι₀)) (hfixB _ (hfixc' s₀ ι₀)) hj₁
  set N := ML.norm sv b₀ c line with hN
  set N' := ML.norm sv' b₀ c line' with hN'
  have hNne : N ≠ 0 := ML.norm_ne _ _ _ _
  have hN'ne : N' ≠ 0 := ML.norm_ne _ _ _ _
  have hκ : N * N'⁻¹ ≠ 0 := mul_ne_zero hNne (inv_ne_zero hN'ne)
  have hgc : ∀ s ι, N * ∑ j, R.conj (y s₀ ι₀ j) * y s ι j = N' * ∑ j, R.conj (y' s₀ ι₀ j) * y' s ι j := by
    intro s ι
    have e := gram (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩) (M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩)
    simp only [hst, ↓reduceIte] at e
    rw [hYV, hYV, hYV', hYV'] at e
    simp only [hBdef, hB'def] at e
    rwa [inner_sum_basisVec ML, inner_sum_basisVec ML] at e
  have hcore : ∀ s ι, y' s ι = t • y s ι := by
    intro s ι
    obtain ⟨α, hα⟩ := proportional_of_corner (laws := laws) b₀ (B k₀) hB _ _ hf (y s₀ ι₀) (y s ι)
      (hfixB _ (hfixc s₀ ι₀)) (hfixB _ (hfixc s ι)) hj₁
    obtain ⟨α', hα'⟩ := proportional_of_corner (laws := laws) b₀ (B k₀) hB _ _ hf (y' s₀ ι₀) (y' s ι)
      (hfixB _ (hfixc' s₀ ι₀)) (hfixB _ (hfixc' s ι)) hj₁'
    have hne0 : R.inner (∑ j, y s₀ ι₀ j • B k₀ j) (∑ j, y s₀ ι₀ j • B k₀ j) ≠ 0 := by
      refine inner_self_ne_zero (laws := laws) ?_
      rw [← hYV]
      exact hp₀
    have hsum' : ∑ j, y' s ι j • B k₀ j = t • ∑ j, y s ι j • B k₀ j := by
      refine eq_smul_of_gram_mul (κ := N * N'⁻¹) hα hα' ht hne0 hκ ?_ ?_
      · simp only [hBdef]
        rw [inner_sum_basisVec ML, inner_sum_basisVec ML]
        rw [hgc s₀ ι₀]
        field_simp
        exact mul_comm _ _
      · simp only [hBdef]
        rw [inner_sum_basisVec ML, inner_sum_basisVec ML]
        rw [hgc s ι]
        field_simp
        exact mul_comm _ _
    have e : ∑ j, y' s ι j • B k₀ j = ∑ j, (t • y s ι) j • B k₀ j := by
      rw [hsum', Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_smul, smul_eq_mul]
    exact lineCoef_eq_of_sum_eq ML sv ev b₀ c line k₀ e
  refine ⟨t, fun p j' k => ?_⟩
  obtain ⟨s, b, c', ι, j, kp⟩ := p
  by_cases hc : c' = c
  swap
  · have h1 := basisRow_of_ne_block ML hV' ⟨s, b, c', ι, j, kp⟩ ⟨⟨sv', ev'⟩, b₀, c, line', j', k⟩
      (fun h => hc h.symm)
    have h2 := basisRow_of_ne_block ML hV ⟨s, b, c', ι, j, kp⟩ ⟨⟨sv, ev⟩, b₀, c, line, j', k⟩ (fun h => hc h.symm)
    rw [h1, h2, mul_zero]
  subst hc
  by_cases hk : kp = k
  swap
  · rw [basisRow_zero_of_rightIdx_ne ML hV' s ⟨sv', ev'⟩ b b₀ c' ι line' j j' kp k hk,
      basisRow_zero_of_rightIdx_ne ML hV s ⟨sv, ev⟩ b b₀ c' ι line j j' kp k hk, mul_zero]
  subst hk
  by_cases hbb : τ b = b₀
  swap
  · rw [basisRow_eq_zero_of_mulVec ML
      (mulVec_basisVec_eq_zero_of_block ML hV' φ hmul τ hτ hT' ev' hl' hsel' c' hb' s b ι j kp hbb),
      basisRow_eq_zero_of_mulVec ML
      (mulVec_basisVec_eq_zero_of_block ML hV φ hmul τ hτ hT ev hl hsel c' hb s b ι j kp hbb), mul_zero]
  have hbe : b = b₀' := τ.injective (hbb.trans hτ0.symm)
  subst hbe
  have eV : V *ᵥ M.basisVec hsize ⟨s, b, c', ι, j, kp⟩ =
      ∑ j₁, (∑ j'', M.coord (φ *ᵥ M.unit b j j₀) b₀ j₁ j'' * y s ι j'') • B kp j₁ := by
    rw [ek V hV s b ι j kp k₀, hcorner V hT s b c' ι j₀ k₀ j, hYV, lv_sum_basisVec ML, hR]
  have eV' : V' *ᵥ M.basisVec hsize ⟨s, b, c', ι, j, kp⟩ =
      ∑ j₁, (∑ j'', M.coord (φ *ᵥ M.unit b j j₀) b₀ j₁ j'' * y' s ι j'') • B' kp j₁ := by
    rw [ek V' hV' s b ι j kp k₀, hcorner V' hT' s b c' ι j₀ k₀ j, hYV', lv_sum_basisVec ML, hR']
  have r1 := congrFun (lineCoef_eq_of_sum_eq ML sv ev b₀ c' line kp ((hspan s b ι j kp).symm.trans eV)) j'
  have r2 := congrFun (lineCoef_eq_of_sum_eq ML sv' ev' b₀ c' line' kp ((hspan' s b ι j kp).symm.trans eV')) j'
  simp only at r1 r2
  rw [r1, r2, hcore s ι, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j'' _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

include ML in
/-- **The lines of a selected word at one outer pair are orthogonal**, with the norm of their index. -/
theorem inner_basisVec_line₂ (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (j j' : Fin (M.size b)) (k k' : Fin (M.size c)) :
    R.inner (M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩) (M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j', k'⟩) =
      if j = j' ∧ k = k' then ML.norm sw b c ι else 0 := by
  subst ev
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, ML.line_orth]
  simp

include ML in
/-- The inner product of two combinations of the lines at one outer pair at two right indices. -/
theorem inner_sum_basisVec₂ (sw : SelWord R) (ev : sw.letters = v) (b c : Fin M.blocks) (ι : M.MIdx sw b c)
    (k k' : Fin (M.size c)) (a a' : Fin (M.size b) → L.K) :
    R.inner (∑ j, a j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k⟩)
        (∑ j, a' j • M.basisVec hsize ⟨⟨sw, ev⟩, b, c, ι, j, k'⟩) =
      if k = k' then ML.norm sw b c ι * ∑ j, R.conj (a j) * a' j else 0 := by
  by_cases hk : k = k'
  · subst hk
    rw [if_pos rfl, inner_sum_basisVec ML]
  · rw [if_neg hk, inner_sum_left']
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_sum_right']
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j' _ => ?_)
    rw [inner_basisVec_line₂ ML]
    simp [hk]

omit ML in
include laws in
/-- **Two maps whose inner products differ by a factor have operators `X^* X` differing by its conjugate.** -/
theorem adj_mul_smul_of_inner {X : Type} [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y]
    {W W' : Matrix Y X L.K} (κ : L.K)
    (h : ∀ x y, R.inner (W' *ᵥ x) (W' *ᵥ y) = κ * R.inner (W *ᵥ x) (W *ᵥ y)) :
    R.adj W' * W' = R.conj κ • (R.adj W * W) := by
  refine matrix_eq_of_mulVec_forall fun x => ?_
  have hsub : ∀ (a b y : Y → L.K), R.inner (a - b) y = R.inner a y - R.inner b y := by
    intro a b y
    simp only [RecordDatum.inner, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hsub' : ∀ (a b y : X → L.K), R.inner (a - b) y = R.inner a y - R.inner b y := by
    intro a b y
    simp only [RecordDatum.inner, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hA : ∀ (Z : Matrix Y X L.K) (y : X → L.K), R.inner ((R.adj Z * Z) *ᵥ x) y = R.inner (Z *ᵥ x) (Z *ᵥ y) := by
    intro Z y
    rw [← Matrix.mulVec_mulVec, R.inner_mulVec_adj laws]
  have key : ∀ y, R.inner ((R.adj W' * W') *ᵥ x - (R.conj κ • (R.adj W * W)) *ᵥ x) y = 0 := by
    intro y
    rw [hsub', hA, Matrix.smul_mulVec]
    rw [show R.inner (R.conj κ • ((R.adj W * W) *ᵥ x)) y = R.conj (R.conj κ) * R.inner ((R.adj W * W) *ᵥ x) y by
      simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [R.conj_conj laws, hA, h, sub_self]
  by_contra hne
  exact inner_self_ne_zero (laws := laws) (sub_ne_zero.mpr hne) (key _)

include ML in
/-- **Proportional rows at two selected words give proportional inner products of the values at the station**, by the
factor `t̄ t N' / N` of the norms of the lines. -/
theorem inner_station_of_basisRow₂
    {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    {sv sv' : SelWord R} (ev : sv.letters = v) (ev' : sv'.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1)
    (hl' : ∀ y ∈ sv', M.isLine y.1) (hsel : SelectedIn laws V sv) (hsel' : SelectedIn laws V' sv') (c : Fin M.blocks)
    {b₀ : Fin M.blocks} (hb : M.leftOf sv c = some b₀) (hb' : M.leftOf sv' c = some b₀) (t : L.K)
    (hrow : ∀ (p : M.BasisIdx u) (j' : Fin (M.size b₀)) (k : Fin (M.size c)),
      ML.basisRow V' p ⟨⟨sv', ev'⟩, b₀, c, M.lineIdx sv' b₀ c hb', j', k⟩ =
        t * ML.basisRow V p ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩) (x y : R.Reg × WordIdx R.letterDim u → L.K) :
    R.inner ((V' * wordStation laws M u c) *ᵥ x) ((V' * wordStation laws M u c) *ᵥ y) =
      (R.conj t * t * ML.norm sv' b₀ c (M.lineIdx sv' b₀ c hb') * (ML.norm sv b₀ c (M.lineIdx sv b₀ c hb))⁻¹) *
        R.inner ((V * wordStation laws M u c) *ᵥ x) ((V * wordStation laws M u c) *ᵥ y) := by
  classical
  set N := ML.norm sv b₀ c (M.lineIdx sv b₀ c hb) with hN
  set N' := ML.norm sv' b₀ c (M.lineIdx sv' b₀ c hb') with hN'
  have hNne : N ≠ 0 := ML.norm_ne _ _ _ _
  have hst : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u),
      (X * wordStation laws M u c) *ᵥ M.basisVec hsize p = if p.2.2.1 = c then X *ᵥ M.basisVec hsize p else 0 := by
    intro X p
    rw [← Matrix.mulVec_mulVec, wordStation_basisVec ML]
    split_ifs <;> simp
  have hbasis : ∀ p q : M.BasisIdx u,
      R.inner ((V' * wordStation laws M u c) *ᵥ M.basisVec hsize p) ((V' * wordStation laws M u c) *ᵥ M.basisVec hsize q) =
        (R.conj t * t * N' * N⁻¹) *
          R.inner ((V * wordStation laws M u c) *ᵥ M.basisVec hsize p) ((V * wordStation laws M u c) *ᵥ M.basisVec hsize q) := by
    rintro ⟨s, b, cp, ι, j, kp⟩ ⟨s', b', cq, ι', j'', kq⟩
    rw [hst, hst, hst, hst]
    by_cases hp : cp = c
    swap
    · simp [hp, RecordDatum.inner]
    by_cases hq : cq = c
    swap
    · simp [hq, RecordDatum.inner]
    subst hp hq
    simp only [↓reduceIte]
    rw [image_basisVec_span ML hV' ev' hl' hsel' s b cq b₀ ι j kp hb',
      image_basisVec_span ML hV' ev' hl' hsel' s' b' cq b₀ ι' j'' kq hb',
      image_basisVec_span ML hV ev hl hsel s b cq b₀ ι j kp hb,
      image_basisVec_span ML hV ev hl hsel s' b' cq b₀ ι' j'' kq hb,
      inner_sum_basisVec₂ ML, inner_sum_basisVec₂ ML]
    split_ifs with hk
    · simp only [hrow, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      field_simp
      ring
    · rw [mul_zero]
  rw [ML.basis_expand x, ML.basis_expand y]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, inner_sum_left', inner_sum_right', hbasis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include ML in
/-- **Two twisted values with the same operator at the station have one left block**: the left blocks of their fronts
at the station agree. -/
theorem blocks_eq_of_gram_eq
    {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    (φ : Matrix R.Reg R.Reg L.K) (hmul : ∀ a w, φ *ᵥ R.prod a w = R.prod (φ *ᵥ a) (φ *ᵥ w))
    (τ : Equiv.Perm (Fin M.blocks)) (hτ : ∀ β, φ *ᵥ M.blockUnit β = M.blockUnit (τ β))
    (hT : R.TwistedBy laws φ V) (hT' : R.TwistedBy laws φ V') {sv sv' : SelWord R} (ev : sv.letters = v)
    (ev' : sv'.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1) (hl' : ∀ y ∈ sv', M.isLine y.1)
    (hsel : SelectedIn laws V sv) (hsel' : SelectedIn laws V' sv') (c : Fin M.blocks) {b₀ b₀' : Fin M.blocks}
    (hb : M.leftOf sv c = some b₀) (hb' : M.leftOf sv' c = some b₀')
    (hG : R.adj (V * wordStation laws M u c) * (V * wordStation laws M u c) =
      R.adj (V' * wordStation laws M u c) * (V' * wordStation laws M u c))
    (hnz : V * wordStation laws M u c ≠ 0) : b₀ = b₀' := by
  classical
  have gram : ∀ x y, R.inner ((V * wordStation laws M u c) *ᵥ x) ((V * wordStation laws M u c) *ᵥ y) =
      R.inner ((V' * wordStation laws M u c) *ᵥ x) ((V' * wordStation laws M u c) *ᵥ y) := by
    intro x y
    rw [R.inner_mulVec_adj laws, Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec, ← R.inner_mulVec_adj laws]
  have hst : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u),
      (X * wordStation laws M u c) *ᵥ M.basisVec hsize p = if p.2.2.1 = c then X *ᵥ M.basisVec hsize p else 0 := by
    intro X p
    rw [← Matrix.mulVec_mulVec, wordStation_basisVec ML]
    split_ifs <;> simp
  have hex : ∃ p : M.BasisIdx u, (V * wordStation laws M u c) *ᵥ M.basisVec hsize p ≠ 0 := by
    by_contra h
    push Not at h
    apply hnz
    refine matrix_eq_of_mulVec_forall fun y => ?_
    rw [ML.basis_expand y, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h p, Matrix.zero_mulVec]
  obtain ⟨⟨s₀, b₁, c₀, ι₀, j₀, k₀⟩, hp₀⟩ := hex
  rw [hst] at hp₀
  by_cases hc₀ : c₀ = c
  swap
  · exact absurd (by simp only [hc₀, ↓reduceIte] at hp₀ ⊢) hp₀
  subst c₀
  simp only [↓reduceIte] at hp₀
  have h1 : τ b₁ = b₀ := by
    by_contra h
    exact hp₀ (mulVec_basisVec_eq_zero_of_block ML hV φ hmul τ hτ hT ev hl hsel c hb _ _ _ _ _ h)
  have hP0' : V' *ᵥ M.basisVec hsize ⟨s₀, b₁, c, ι₀, j₀, k₀⟩ ≠ 0 := by
    intro h0
    have e := gram (M.basisVec hsize ⟨s₀, b₁, c, ι₀, j₀, k₀⟩) (M.basisVec hsize ⟨s₀, b₁, c, ι₀, j₀, k₀⟩)
    rw [hst, hst] at e
    simp only [↓reduceIte, h0] at e
    exact inner_self_ne_zero (laws := laws) hp₀ (e.trans (by simp [RecordDatum.inner]))
  have h2 : τ b₁ = b₀' := by
    by_contra h
    exact hP0' (mulVec_basisVec_eq_zero_of_block ML hV' φ hmul τ hτ hT' ev' hl' hsel' c hb' _ _ _ _ _ h)
  exact h1.symm.trans h2

include ML in
/-- **Proportional rows at the lines of two selected words with one left block at the station give proportional probe
rows.** -/
theorem mrow_eq_smul_of_basisRow₂
    {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {sv sv' : SelWord R} (ev : sv.letters = v) (ev' : sv'.letters = v) (c : Fin M.blocks) {b₀ : Fin M.blocks}
    (hb : M.leftOf sv c = some b₀) (hb' : M.leftOf sv' c = some b₀) (t : L.K)
    (hrow : ∀ (p : M.BasisIdx u) (j' : Fin (M.size b₀)) (k : Fin (M.size c)),
      ML.basisRow V' p ⟨⟨sv', ev'⟩, b₀, c, M.lineIdx sv' b₀ c hb', j', k⟩ =
        t * ML.basisRow V p ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩) :
    ML.mrow V' sv' ev' c = t • ML.mrow V sv ev c := by
  funext P o q
  obtain ⟨w, p⟩ := P
  by_cases hw : w = u
  · subst hw
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ML.mrow_mk, ML.mrow_mk]
    by_cases hq : q.1 = c
    · obtain ⟨qc, qk⟩ := q
      simp only at hq
      subst hq
      simp only [↓reduceIte]
      by_cases ho : o.1 = b₀
      · obtain ⟨ob, oj⟩ := o
        simp only at ho
        subst ho
        rw [dif_pos hb', dif_pos hb]
        exact hrow p oj qk
      · have h1 : ¬ M.leftOf sv' qc = some o.1 := fun h => ho (Option.some.inj (h.symm.trans hb'))
        have h2 : ¬ M.leftOf sv qc = some o.1 := fun h => ho (Option.some.inj (h.symm.trans hb))
        rw [dif_neg h1, dif_neg h2, mul_zero]
    · simp [hq]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [ML.mrow_other _ _ _ _ _ hw, ML.mrow_other _ _ _ _ _ hw, mul_zero]

include ML in
/-- **Proportional probe rows at two selected words with one left block at the station are proportional rows.** -/
theorem basisRow_eq_smul_of_mrow₂
    {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    {sv sv' : SelWord R} (ev : sv.letters = v) (ev' : sv'.letters = v) (c : Fin M.blocks) {b₀ : Fin M.blocks}
    (hb : M.leftOf sv c = some b₀) (hb' : M.leftOf sv' c = some b₀) (t : L.K)
    (h : ML.mrow V' sv' ev' c = t • ML.mrow V sv ev c) (p : M.BasisIdx u) (j' : Fin (M.size b₀))
    (k : Fin (M.size c)) :
    ML.basisRow V' p ⟨⟨sv', ev'⟩, b₀, c, M.lineIdx sv' b₀ c hb', j', k⟩ =
      t * ML.basisRow V p ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩ := by
  have e := congrFun (congrFun (congrFun h ⟨u, p⟩) ⟨b₀, j'⟩) ⟨c, k⟩
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [ML.mrow_mk, ML.mrow_mk] at e
  simp only [↓reduceIte] at e
  rw [dif_pos hb', dif_pos hb] at e
  exact e

end Link2

section Disc2

open SymPlGH.Paper.StepsDiscs
open scoped ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {act : H → R.Perms → R.Perms}

/-- **Two values of a disc at one station whose operators `W^* W` in the coordinates of the typed words differ by a
factor have operators `𝔓` differing by its image in `ℂ`.** -/
theorem discP_smul_of_adj_mul (hA : TwistLaws R A act) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (D : Expr S u v) (μ μ' : Expr.Labels R.Perms readers D) (κ : L.K)
    (h : R.adj (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ' 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ' 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) =
      κ • (R.adj (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c))) :
    discP T laws mat A readers hreaders M ρ c D μ' =
      L.complexEmbedding κ • discP T laws mat A readers hreaders M ρ c D μ := by
  rw [typedVal_mul_wordStation T mat A readers hreaders hA, typedVal_mul_wordStation T mat A readers hreaders hA] at h
  set eU := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u (leftLift T.σ u ρ))
  set eV := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv v (leftLift T.σ v ρ))
  have key : ∀ ν : Expr.Labels R.Perms readers D,
      R.adj ((discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eV eU) *
          (discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eV eU =
        (R.adj (discValAt T laws mat A readers hreaders M ρ c D ν) *
          discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eU eU := by
    intro ν
    have : R.adj ((discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eV eU) =
        (R.adj (discValAt T laws mat A readers hreaders M ρ c D ν)).submatrix eU eV := by
      ext i j; rfl
    rw [this, Matrix.submatrix_mul_equiv]
  rw [key, key] at h
  have h' : R.adj (discValAt T laws mat A readers hreaders M ρ c D μ') * discValAt T laws mat A readers hreaders M ρ c D μ' =
      κ • (R.adj (discValAt T laws mat A readers hreaders M ρ c D μ) * discValAt T laws mat A readers hreaders M ρ c D μ) := by
    ext i j
    have e := congrFun (congrFun h (eU.symm i)) (eU.symm j)
    simpa only [Matrix.submatrix_apply, Matrix.smul_apply, Equiv.apply_symm_apply] using e
  have hP : ∀ ν : Expr.Labels R.Perms readers D, discP T laws mat A readers hreaders M ρ c D ν =
      (R.adj (discValAt T laws mat A readers hreaders M ρ c D ν) *
        discValAt T laws mat A readers hreaders M ρ c D ν).map L.complexEmbedding := by
    intro ν
    rw [map_adj_mul_self (laws := laws)]
    rfl
  rw [hP, hP, h']
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

set_option maxHeartbeats 2000000 in
/-- **The value of a disc at a station and its operator determine each other up to scalars, at fronts depending on the
tuple** (Section 14.10, after Lemma 14.55): for labellings of one disc with one top label, whose values at a tuple `z`
lie in the selected part of the front `tw z` of line letters, the value `val_Δ(z, ω)` at the numbers `tw z` and the
operator `𝔓_{Δ,ω}(z)` are linked (`ValOpLink`). -/
theorem stationRow_valOpLink₂ {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (D : Expr S u v) {na da : ℕ}
    (Inv : (Fin na → Fin da) → Prop) (μ : (Fin na → Fin da) → Expr.Labels R.Perms readers D) (g : R.Perms)
    (htop : ∀ z, Inv z → Expr.top D (μ z) = g) (tw : (Fin na → Fin da) → TSel readers)
    (hw : ∀ z, (tw z).letters = v)
    (hl : ∀ z, ∀ y ∈ T.selWord readers hreaders (tw z) (leftLift T.σ v ρ), M.isLine y.1)
    (hsel : ∀ z, Inv z → SelectedIn laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D (μ z) 1 1)
      (T.selWord readers hreaders (tw z) (leftLift T.σ v ρ))) :
    ValOpLink (K := L.K) Inv (fun z => stationRow ML T mat A readers hreaders ρ D (μ z) (tw z) (hw z) c)
      (fun z => discP T laws mat A readers hreaders M ρ c D (μ z)) := by
  classical
  set sv := fun z => T.selWord readers hreaders (tw z) (leftLift T.σ v ρ) with hsv
  have ev : ∀ z, (sv z).letters = T.word v (leftLift T.σ v ρ) := fun z =>
    T.letters_selWord readers hreaders (tw z) _ (hw z)
  set St := wordStation laws M (T.word u (leftLift T.σ u ρ)) c with hSt
  set V := fun z => T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D (μ z) 1 1 with hV
  set eU := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u (leftLift T.σ u ρ))
  set eV := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv v (leftLift T.σ v ρ))
  have hrow : ∀ z, stationRow ML T mat A readers hreaders ρ D (μ z) (tw z) (hw z) c =
      ML.mrow (V z) (sv z) (ev z) c := fun z => by
    unfold stationRow
    exact mrow_typedVal_lin (mul_one _) ρ D (μ z) 1 1 _ _ c
  have hRL := fun z => T.typedVal_twistedRL (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ D (μ z)
  have hR : ∀ z, RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ)))
      (wordPassage (R.refPassage laws) (T.word v (leftLift T.σ v ρ))) (V z) := fun z => (hRL z).right
  have hVst : ∀ z, V z * St = (discValAt T laws mat A readers hreaders M ρ c D (μ z)).submatrix eV eU :=
    fun z => typedVal_mul_wordStation T mat A readers hreaders hA ρ c D (μ z)
  have hsubinj : ∀ X Y : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K,
      X.submatrix eV eU = Y.submatrix eV eU → X = Y := fun X Y h => by
    have h' := congrArg (fun Z => Z.submatrix eV.symm eU.symm) h
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'
  have hP0 : ∀ z, discP T laws mat A readers hreaders M ρ c D (μ z) = 0 ↔ V z * St = 0 := by
    intro z
    rw [hVst]
    unfold discP
    rw [Matrix.conjTranspose_mul_self_eq_zero]
    constructor
    · intro h
      have : discValAt T laws mat A readers hreaders M ρ c D (μ z) = 0 := by
        ext i j; exact L.complexEmbedding.injective (by simpa using congrFun (congrFun h i) j)
      rw [this]; rfl
    · intro h
      have : discValAt T laws mat A readers hreaders M ρ c D (μ z) = 0 := hsubinj _ 0 (by rw [h]; rfl)
      rw [this]; ext i j; simp
  have hM0 : ∀ z, Inv z → (ML.mrow (V z) (sv z) (ev z) c = 0 ↔ V z * St = 0) := by
    intro z hz
    constructor
    · intro h
      have := station_eq_smul_of_mrow ML (hR z) (hR z) (ev z) (hl z) (hsel z hz) (hsel z hz) c 0
        (by rw [h, smul_zero])
      rw [this, zero_smul]
    · intro h
      rw [← mrow_mul_wordStation ML (hR z), ← hSt, h, mrow_zero]
  have hleft : ∀ z, Inv z → V z * St ≠ 0 → ∃ b₀, M.leftOf (sv z) c = some b₀ := by
    intro z hz hnz
    cases h : M.leftOf (sv z) c with
    | none => exact absurd ((hM0 z hz).mp (ML.mrow_eq_zero_of_leftOf _ (sv z) (ev z) c h)) hnz
    | some b₀ => exact ⟨b₀, rfl⟩
  refine ⟨fun z hz => ?_, fun z z' hz hz' hray => ?_, fun z z' hz hz' hPe => ?_⟩
  · simp only [hrow]
    rw [ne_eq, ne_eq, hM0 z hz, hP0 z]
  · -- same line of the rows: proportional operators
    simp only [hrow] at hray
    obtain ⟨u₀, hu₀⟩ := (projectiveRay_eq_iff L.K _ _).mp hray
    have hnz : V z * St ≠ 0 := fun h => hz.2 ((hP0 z).mpr h)
    have hnz' : V z' * St ≠ 0 := fun h => hz'.2 ((hP0 z').mpr h)
    obtain ⟨b₀, hb⟩ := hleft z hz.1 hnz
    obtain ⟨b₀', hb'⟩ := hleft z' hz'.1 hnz'
    have hm : ML.mrow (V z) (sv z) (ev z) c ≠ 0 := fun h => hnz ((hM0 z hz.1).mp h)
    have hbb : b₀' = b₀ := by
      by_contra hne
      apply hm
      funext P o q
      obtain ⟨w, p⟩ := P
      by_cases hw' : w = T.word u (leftLift T.σ u ρ)
      · subst hw'
        have e := congrFun (congrFun (congrFun hu₀ ⟨_, p⟩) o) q
        simp only [Pi.smul_apply, smul_eq_mul] at e
        rw [ML.mrow_mk, ML.mrow_mk] at e
        rw [ML.mrow_mk, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
        by_cases hq : q.1 = c
        · simp only [hq, ↓reduceIte] at e ⊢
          by_cases ho : M.leftOf (sv z) c = some o.1
          · have ho' : ¬ M.leftOf (sv z') c = some o.1 := fun h =>
              hne ((Option.some.inj (hb'.symm.trans h)).trans (Option.some.inj (ho.symm.trans hb)))
            rw [dif_neg ho', dif_pos ho] at e
            rw [dif_pos ho]
            exact (mul_eq_zero.mp e).resolve_left u₀.ne_zero
          · rw [dif_neg ho]
        · simp [hq]
      · rw [ML.mrow_other _ _ _ _ _ hw']
        rfl
    subst hbb
    have hrows := basisRow_eq_smul_of_mrow₂ ML (hR z) (hR z') (ev z) (ev z') c hb hb' (u₀ : L.K) hu₀.symm
    have hin := inner_station_of_basisRow₂ ML (hR z) (hR z') (ev z) (ev z') (hl z) (hl z') (hsel z hz.1)
      (hsel z' hz'.1) c hb hb' (u₀ : L.K) hrows
    have hadj := adj_mul_smul_of_inner (laws := laws) _ hin
    have hdisc := discP_smul_of_adj_mul T mat A readers hreaders hA ρ c D (μ z) (μ z') _ hadj
    show projectiveRay ℂ (discP T laws mat A readers hreaders M ρ c D (μ z)) =
      projectiveRay ℂ (discP T laws mat A readers hreaders M ρ c D (μ z'))
    rw [hdisc]
    have hκ : R.conj ((R.conj (u₀ : L.K)) * (u₀ : L.K) *
        ML.norm (sv z') b₀' c (M.lineIdx (sv z') b₀' c hb') *
          (ML.norm (sv z) b₀' c (M.lineIdx (sv z) b₀' c hb))⁻¹) ≠ 0 := by
      intro h0
      have h1 := congrArg R.conj h0
      rw [R.conj_conj laws, map_zero] at h1
      have hu : R.conj (u₀ : L.K) ≠ 0 := fun h => u₀.ne_zero (by
        have := congrArg R.conj h
        rwa [R.conj_conj laws, map_zero] at this)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu u₀.ne_zero) (ML.norm_ne _ _ _ _))
        (inv_ne_zero (ML.norm_ne _ _ _ _)) h1
    exact (projectiveRay_smul_nonzero ℂ _ ((map_ne_zero _).mpr hκ) _).symm
  · -- same operator: proportional rows
    have hG := (discP_eq_iff_adj_mul T mat A readers hreaders hA ρ c D (μ z) (μ z')).mp hPe
    have hT := (hRL z).twisted
    have hT' := (hRL z').twisted
    have hmul := (hRL z).mul
    have hun := (hRL z).unitary
    rw [htop z hz.1] at hT hmul hun
    rw [htop z' hz'.1] at hT'
    set φ := R.slotAction g * A (nodeTwist T.σ u v ρ)
    have hφ1 : φ * R.adj φ = 1 := mul_eq_one_comm.mp hun
    have hmv := R.mulVec_prod_of_mul_eq laws hmul
    obtain ⟨τ, hτ⟩ := M.exists_blockPerm hmv hφ1 hun
    have hnz : V z * St ≠ 0 := fun h => hz.2 ((hP0 z).mpr h)
    have hnz' : V z' * St ≠ 0 := fun h => hz'.2 ((hP0 z').mpr h)
    obtain ⟨b₀, hb⟩ := hleft z hz.1 hnz
    obtain ⟨b₀', hb'⟩ := hleft z' hz'.1 hnz'
    have hbb := blocks_eq_of_gram_eq ML (hR z) (hR z') φ hmv τ hτ hT hT' (ev z) (ev z') (hl z) (hl z')
      (hsel z hz.1) (hsel z' hz'.1) c hb hb' hG hnz
    subst hbb
    obtain ⟨t, ht⟩ := basisRow_smul_of_gram_eq_twisted₂ ML (hR z) (hR z') φ (R.adj φ) hmv hφ1 τ hτ hT hT'
      (ev z) (ev z') (hl z) (hl z') (hsel z hz.1) (hsel z' hz'.1) c hb hb' hG hnz
    have hrw := mrow_eq_smul_of_basisRow₂ ML (ev z) (ev z') c hb hb' t ht
    have ht0 : t ≠ 0 := by
      intro h0
      exact hnz' ((hM0 z' hz'.1).mp (by rw [hrw, h0, zero_smul]))
    simp only [hrow]
    rw [hrw]
    exact (projectiveRay_smul_nonzero L.K t ht0 _).symm

end Disc2

end SymPlGH.Paper.Section14Record
