module

public import SymPlGH.Evaluation.Odd.Record.LiftedStripNestRows
public import SymPlGH.Evaluation.Odd.Record.MultLinesWords
public import SymPlGH.Evaluation.Odd.Record.ProbeRow
public import SymPlGH.Paper.Section14PlusDiscDirections

/-!
# A value at a station and its probe row (Section 14.10, 'Positive tests' and Lemma 14.56)

For a right-linear map `V` twisted by `1` whose image lies in the selected part of a selected word `sv` of line letters
(the front of a disc), the value at the station `c`, `V · 1_c`, is read off the probe row `mrow V sv c` of Lemma
14.56: a multiple of the probe row gives the same multiple of the value at the station (`station_eq_smul_of_mrow`),
and two values at the station with the same operator `W^* W` have proportional probe rows (`mrow_smul_of_gram_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Link

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- Right multiplication is additive over finite sums of the acting elements. -/
theorem rightMulR_finsetSum {ι : Type} (A : RegAlgebra R.Reg L.K) (s : Finset ι) (z : ι → R.Reg → L.K) :
    rightMulR A (∑ i ∈ s, z i) = ∑ i ∈ s, rightMulR A (z i) := by
  ext a b
  simp only [rightMulR, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The right action is additive over finite sums of the acting elements. -/
theorem passRightAct_finsetSum {Y : Type} [Fintype Y] [DecidableEq Y] {ι : Type} (A : RegAlgebra R.Reg L.K)
    (P : RefPassage R.Reg Y L.K) (s : Finset ι) (z : ι → R.Reg → L.K) :
    passRightAct A P (∑ i ∈ s, z i) = ∑ i ∈ s, passRightAct A P (z i) := by
  unfold passRightAct
  rw [rightMulR_finsetSum, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]

variable (laws M) in
/-- **The station `c` on a word**: the right action of the block unit `1_c`. -/
abbrev wordStation (u : List (Fin R.letters)) (c : Fin M.blocks) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.blockUnit c)

include ML in
/-- **The station keeps the basis vectors of its right block and kills the others.** -/
theorem wordStation_basisVec {u : List (Fin R.letters)} (c : Fin M.blocks) (p : M.BasisIdx u) :
    wordStation laws M u c *ᵥ M.basisVec hsize p = if p.2.2.1 = c then M.basisVec hsize p else 0 := by
  unfold wordStation MoritaLines.blockUnit
  rw [passRightAct_finsetSum, Matrix.sum_mulVec]
  simp only [ML.basisVec_rightUnit]
  rw [← Finset.sum_smul]
  obtain ⟨s, b, c', ι, j, k⟩ := p
  simp only [MoritaLines.rightProj]
  by_cases hc : c = c'
  · subst hc
    simp only [dite_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, one_smul]
  · simp only [hc, dite_false, Finset.sum_const_zero, zero_smul, Ne.symm hc, ↓reduceIte]

/-- Two matrices with the same products with all vectors are equal. -/
theorem matrix_eq_of_mulVec_forall {m n : Type} [Fintype n] [DecidableEq n] {A B : Matrix m n L.K}
    (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

variable {u v : List (Fin R.letters)}

variable (laws) in
/-- **A map with its image in the selected part of a selected word**. -/
def SelectedIn (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R) :
    Prop :=
  R.selAt laws v (R.posOf sv) * V = V

include ML in
/-- **A map with its image in the selected part of `sv` has no row at the other selected words.** -/
theorem basisRow_of_ne_sel {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {sv : SelWord R} (ev : sv.letters = v) (hsel : SelectedIn laws V sv) (p : M.BasisIdx u) (r : M.BasisIdx v)
    (hr : r.1 ≠ ⟨sv, ev⟩) : ML.basisRow V p r = 0 := by
  unfold MultLines.basisRow MultLines.basisCoef
  have h0 : R.selAt laws v (R.posOf r.1.1) * R.selAt laws v (R.posOf sv) = 0 :=
    selAt_mul_selOver_ne (s := r.1) (s' := ⟨sv, ev⟩) hr
  rw [← hsel, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.zero_mulVec]
  simp [RecordDatum.inner]

include ML in
/-- **A right-linear map has no row from the right block `c` to another right block.** -/
theorem basisRow_of_ne_block {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (p : M.BasisIdx u) (r : M.BasisIdx v) (hr : r.2.2.1 ≠ p.2.2.1) : ML.basisRow V p r = 0 := by
  obtain ⟨s, b, c, ι, j, k⟩ := p
  rw [ML.basisRow_rightProj hV s b c ι j k r]
  have : M.rightProj c k r = 0 := by
    simp only [MoritaLines.rightProj, Ne.symm hr, dite_false]
  rw [this, zero_mul]

include ML in
/-- **The row of a map at a selected word of line letters is its probe row** at the station of the output. -/
theorem basisRow_line_eq_mrow (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    {sv : SelWord R} (ev : sv.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1) (p : M.BasisIdx u) (b c : Fin M.blocks)
    (ι : M.MIdx sv b c) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    ML.basisRow V p ⟨⟨sv, ev⟩, b, c, ι, j, k⟩ = ML.mrow V sv ev c ⟨u, p⟩ ⟨b, j⟩ ⟨c, k⟩ := by
  have hb : M.leftOf sv c = some b :=
    (M.leftOf_eq_some_iff sv b c).mpr ⟨ι, M.leftIdx_of_isLine sv hl b c ι⟩
  rw [ML.mrow_mk]
  simp only [↓reduceIte, hb, dite_true]
  have : ι = M.lineIdx sv b c hb := (M.midx_subsingleton sv hl b c).elim _ _
  rw [this]

include ML in
/-- **The rows of two maps from the right block `c` are proportional** when their probe rows at `c` are. -/
theorem basisRow_smul_of_mrow {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    {sv : SelWord R} (ev : sv.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V sv)
    (hsel' : SelectedIn laws V' sv) (c : Fin M.blocks) (t : L.K) (h : ML.mrow V' sv ev c = t • ML.mrow V sv ev c)
    (p : M.BasisIdx u) (hp : p.2.2.1 = c) (r : M.BasisIdx v) : ML.basisRow V' p r = t * ML.basisRow V p r := by
  by_cases hs : r.1 = ⟨sv, ev⟩
  · obtain ⟨s', b', c', ι', j', k'⟩ := r
    simp only at hs
    subst hs
    by_cases hc : c' = c
    · subst hc
      rw [basisRow_line_eq_mrow ML V' ev hl, basisRow_line_eq_mrow ML V ev hl, h]
      rfl
    · rw [basisRow_of_ne_block ML hV' p _ (by rw [hp]; exact hc), basisRow_of_ne_block ML hV p _ (by rw [hp]; exact hc),
        mul_zero]
  · rw [basisRow_of_ne_sel ML ev hsel' p r hs, basisRow_of_ne_sel ML ev hsel p r hs, mul_zero]

include ML in
/-- **A multiple of the probe row gives the same multiple of the value at the station**: for right-linear maps with
their images in the selected part of a selected word `sv` of line letters, if the probe rows at the station `c` are
proportional, so are the values at the station. -/
theorem station_eq_smul_of_mrow {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    {sv : SelWord R} (ev : sv.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V sv)
    (hsel' : SelectedIn laws V' sv) (c : Fin M.blocks) (t : L.K) (h : ML.mrow V' sv ev c = t • ML.mrow V sv ev c) :
    V' * wordStation laws M u c = t • (V * wordStation laws M u c) := by
  refine matrix_eq_of_mulVec_forall fun y => ?_
  rw [ML.basis_expand y, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, wordStation_basisVec ML]
  by_cases hp : p.2.2.1 = c
  · simp only [hp, ↓reduceIte]
    rw [ML.image_basisVec V' p, ML.image_basisVec V p, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [basisRow_smul_of_mrow ML hV hV' ev hl hsel hsel' c t h p hp r, smul_smul, smul_smul, smul_smul]
    ring_nf
  · simp only [hp, ↓reduceIte, Matrix.mulVec_zero, smul_zero]

include ML in
/-- **The image of a basis vector under a map kept by both actions, onto a selected word of line letters**: a
multiple of the one basis vector of the word with the same outer pair and the same matrix unit indices. -/
theorem image_basisVec_line {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hT : R.TwistedBy laws 1 V) {sv : SelWord R} (ev : sv.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1)
    (hsel : SelectedIn laws V sv) (s : SelOver R u) (b c : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b))
    (k : Fin (M.size c)) (hb : M.leftOf sv c = some b) :
    V *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
      ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, j, k⟩ •
        M.basisVec hsize ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, j, k⟩ := by
  rw [ML.image_basisVec V]
  refine Finset.sum_eq_single _ (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ _) h)
  suffices h0 : ML.basisRow V ⟨s, b, c, ι, j, k⟩ r = 0 by rw [h0, zero_smul]
  by_contra hne
  have h1 : r.1 = ⟨sv, ev⟩ := by
    by_contra h
    exact hne (basisRow_of_ne_sel ML ev hsel _ r h)
  have h3 : r.2.2.1 = c := by
    by_contra h
    exact hne (basisRow_of_ne_block ML hV _ r h)
  obtain ⟨hbe, hje⟩ := ML.basisRow_leftLin_proj V hT _ r hne
  have hrp := ML.basisRow_rightProj hV s b c ι j k r
  obtain ⟨s', b', c', ι', j', k'⟩ := r
  simp only at h1 h3 hbe hje
  subst h1 h3 hbe
  simp only at hje
  subst hje
  have hk : k = k' := by
    by_contra hk
    simp [MoritaLines.rightProj, hk] at hrp
    exact hne hrp
  subst hk
  have : ι' = M.lineIdx sv _ _ hb := (M.midx_subsingleton sv hl _ _).elim _ _
  exact hr (by rw [this])

include ML in
/-- **Off the partial bijection of the selected word the image of a basis vector vanishes.** -/
theorem image_basisVec_off {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hT : R.TwistedBy laws 1 V) {sv : SelWord R} (ev : sv.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1)
    (hsel : SelectedIn laws V sv) (p : M.BasisIdx u) (hb : M.leftOf sv p.2.2.1 ≠ some p.2.1) :
    V *ᵥ M.basisVec hsize p = 0 := by
  rw [ML.image_basisVec V]
  refine Finset.sum_eq_zero fun r _ => ?_
  suffices h0 : ML.basisRow V p r = 0 by rw [h0, zero_smul]
  by_contra hne
  have h1 : r.1 = ⟨sv, ev⟩ := by
    by_contra h
    exact hne (basisRow_of_ne_sel ML ev hsel _ r h)
  obtain ⟨hbe, -⟩ := ML.basisRow_leftLin_proj V hT _ r hne
  have h3 : r.2.2.1 = p.2.2.1 := by
    by_contra h
    exact hne (basisRow_of_ne_block ML hV p r h)
  obtain ⟨s', b', c', ι', j', k'⟩ := r
  simp only at h1 hbe h3
  subst h1
  have hl' := (M.leftOf_eq_some_iff sv b' c').mpr ⟨ι', M.leftIdx_of_isLine sv hl b' c' ι'⟩
  rw [h3, ← hbe] at hl'
  exact hb hl'

omit ML in
/-- The inner product is conjugate linear on the left and linear on the right in scalar multiples. -/
theorem inner_smul_smul {X : Type} [Fintype X] (a a' : L.K) (w w' : X → L.K) :
    R.inner (a • w) (a' • w') = R.conj a * a' * R.inner w w' := by
  simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include ML in
/-- **A row from the left block `b` to another left block vanishes** for a map twisted by `1`. -/
theorem basisRow_zero_of_left_ne {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hT : R.TwistedBy laws 1 V) (p : M.BasisIdx u) (r : M.BasisIdx v) (h : p.2.1 ≠ r.2.1) :
    ML.basisRow V p r = 0 := by
  by_contra hne
  exact h (ML.basisRow_leftLin_proj V hT p r hne).1

include ML in
/-- **A row from the left index `j` to another left index vanishes** for a map twisted by `1`. -/
theorem basisRow_zero_of_leftIdx_ne {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hT : R.TwistedBy laws 1 V) (s : SelOver R u) (s' : SelOver R v) (b c c' : Fin M.blocks) (ι : M.MIdx s.1 b c)
    (ι' : M.MIdx s'.1 b c') (j j' : Fin (M.size b)) (k : Fin (M.size c)) (k' : Fin (M.size c')) (h : j ≠ j') :
    ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨s', b, c', ι', j', k'⟩ = 0 := by
  by_contra hne
  obtain ⟨hb, hj⟩ := ML.basisRow_leftLin_proj V hT _ _ hne
  exact h (by simpa using hj)

include ML in
/-- **A row from the right index `k` to another right index vanishes** for a right-linear map. -/
theorem basisRow_zero_of_rightIdx_ne {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (s : SelOver R u) (s' : SelOver R v) (b b' c : Fin M.blocks) (ι : M.MIdx s.1 b c) (ι' : M.MIdx s'.1 b' c)
    (j : Fin (M.size b)) (j' : Fin (M.size b')) (k k' : Fin (M.size c)) (h : k ≠ k') :
    ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨s', b', c, ι', j', k'⟩ = 0 := by
  have hrp := ML.basisRow_rightProj hV s b c ι j k ⟨s', b', c, ι', j', k'⟩
  simp [MoritaLines.rightProj, h] at hrp
  exact hrp

include ML in
/-- **Values at the station with one operator `W^* W` have proportional probe rows**: for maps kept by both actions
with their images in the selected part of a selected word `sv` of line letters, if the operators of the values at the
station `c` agree and the probe row of the first at `c` is nonzero, the probe row of the second is a multiple of it. -/
theorem mrow_smul_of_gram_eq {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    (hT : R.TwistedBy laws 1 V) (hT' : R.TwistedBy laws 1 V') {sv : SelWord R} (ev : sv.letters = v)
    (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V sv) (hsel' : SelectedIn laws V' sv) (c : Fin M.blocks)
    (hG : R.adj (V * wordStation laws M u c) * (V * wordStation laws M u c) =
      R.adj (V' * wordStation laws M u c) * (V' * wordStation laws M u c))
    (hnz : ML.mrow V sv ev c ≠ 0) : ∃ t : L.K, ML.mrow V' sv ev c = t • ML.mrow V sv ev c := by
  classical
  -- a nonzero entry of the probe row
  obtain ⟨P, hP⟩ := Function.ne_iff.mp hnz
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hP
  obtain ⟨q, hq⟩ := Function.ne_iff.mp ho
  obtain ⟨hwu, hqc, hb⟩ := ML.mrow_ne_zero V sv ev c P o q hq
  obtain ⟨w, p⟩ := P
  simp only at hwu
  subst w
  obtain ⟨b₀, j₀⟩ := o
  obtain ⟨c₀, k₀⟩ := q
  simp only at hqc hb
  subst hqc
  -- the rows to the basis vector of the word at the outer pair `(b₀, c)`
  set line := M.lineIdx sv b₀ c₀ hb with hline
  let m : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K → (s : SelOver R u) →
      M.MIdx s.1 b₀ c₀ → Fin (M.size b₀) → Fin (M.size c₀) → L.K := fun X s ι j k =>
    ML.basisRow X ⟨s, b₀, c₀, ι, j, k⟩ ⟨⟨sv, ev⟩, b₀, c₀, line, j, k⟩
  -- the operator reads the products of the rows
  have hinner : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K),
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X →
      R.TwistedBy laws 1 X → SelectedIn laws X sv → ∀ (s s' : SelOver R u) (ι : M.MIdx s.1 b₀ c₀)
      (ι' : M.MIdx s'.1 b₀ c₀) (j : Fin (M.size b₀)) (k : Fin (M.size c₀)),
      R.inner ((R.adj (X * wordStation laws M u c₀) * (X * wordStation laws M u c₀)) *ᵥ
          M.basisVec hsize ⟨s, b₀, c₀, ι, j, k⟩) (M.basisVec hsize ⟨s', b₀, c₀, ι', j, k⟩) =
        R.conj (m X s ι j k) * m X s' ι' j k * ML.norm sv b₀ c₀ line := by
    intro X hX hXT hXs s s' ι ι' j k
    rw [← Matrix.mulVec_mulVec, ← R.inner_mulVec_adj laws, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, wordStation_basisVec ML, wordStation_basisVec ML]
    simp only [↓reduceIte]
    rw [image_basisVec_line ML hX hXT ev hl hXs s b₀ c₀ ι j k hb,
      image_basisVec_line ML hX hXT ev hl hXs s' b₀ c₀ ι' j k hb, inner_smul_smul, ML.inner_basisVec_same]
    simp only [↓reduceIte]
    rfl
  have hN : ML.norm sv b₀ c₀ line ≠ 0 := ML.norm_ne sv b₀ c₀ line
  have hrel : ∀ (s s' : SelOver R u) (ι : M.MIdx s.1 b₀ c₀) (ι' : M.MIdx s'.1 b₀ c₀) (j : Fin (M.size b₀))
      (k : Fin (M.size c₀)), R.conj (m V s ι j k) * m V s' ι' j k = R.conj (m V' s ι j k) * m V' s' ι' j k := by
    intro s s' ι ι' j k
    have e := hinner V hV hT hsel s s' ι ι' j k
    rw [hG, hinner V' hV' hT' hsel' s s' ι ι' j k] at e
    exact (mul_right_cancel₀ hN e).symm
  -- the rows do not depend on the matrix unit indices
  have hind : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K),
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X →
      R.TwistedBy laws 1 X → ∀ (s : SelOver R u) (ι : M.MIdx s.1 b₀ c₀) (j : Fin (M.size b₀)) (k : Fin (M.size c₀)),
      m X s ι j k = m X s ι j₀ k₀ := by
    intro X hX hXT s ι j k
    show ML.basisRow X _ _ = ML.basisRow X _ _
    rw [← ML.basisRow_leftLin_indep X hXT s ⟨sv, ev⟩ b₀ c₀ c₀ ι line j j₀ k k,
      ← ML.basisRow_rightLin_indep X hX s ⟨sv, ev⟩ b₀ b₀ c₀ ι line j₀ j₀ k k₀]
  -- the nonzero entry
  obtain ⟨s₀, b, c', ι₀, j, k⟩ := p
  rw [ML.mrow_mk] at hq
  simp only [↓reduceIte, hb, dite_true] at hq
  have hc' : c' = c₀ := by
    by_contra h
    exact hq (basisRow_of_ne_block ML hV _ _ (Ne.symm h))
  subst hc'
  have hbb : b = b₀ := by
    by_contra h
    exact hq (basisRow_zero_of_left_ne ML hT _ _ h)
  subst hbb
  have hjj : j = j₀ := by
    by_contra h
    exact hq (basisRow_zero_of_leftIdx_ne ML hT _ _ _ _ _ _ _ _ _ _ _ h)
  subst hjj
  have hkk : k = k₀ := by
    by_contra h
    exact hq (basisRow_zero_of_rightIdx_ne ML hV _ _ _ _ _ _ _ _ _ _ _ h)
  subst hkk
  have hμ : m V s₀ ι₀ j k ≠ 0 := hq
  have hμ' : m V' s₀ ι₀ j k ≠ 0 := by
    intro h0
    have e := hrel s₀ s₀ ι₀ ι₀ j k
    rw [h0, mul_zero] at e
    exact mul_ne_zero ((map_ne_zero R.conj).mpr hμ) hμ e
  refine ⟨R.conj (m V s₀ ι₀ j k) / R.conj (m V' s₀ ι₀ j k), ?_⟩
  have hc'0 : R.conj (m V' s₀ ι₀ j k) ≠ 0 := (map_ne_zero R.conj).mpr hμ'
  have hall : ∀ (s : SelOver R u) (ι : M.MIdx s.1 b c') (j' : Fin (M.size b)) (k' : Fin (M.size c')),
      m V' s ι j' k' = R.conj (m V s₀ ι₀ j k) / R.conj (m V' s₀ ι₀ j k) * m V s ι j' k' := by
    intro s ι j' k'
    rw [hind V' hV' hT' s ι j' k', hind V hV hT s ι j' k']
    have e := hrel s₀ s ι₀ ι j k
    rw [div_mul_eq_mul_div, eq_div_iff hc'0, e]
    ring
  set t := R.conj (m V s₀ ι₀ j k) / R.conj (m V' s₀ ι₀ j k)
  funext P o q
  obtain ⟨w, p'⟩ := P
  by_cases hw : w = u
  · subst w
    obtain ⟨ob, oj⟩ := o
    obtain ⟨qc, qk⟩ := q
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ML.mrow_mk, ML.mrow_mk]
    by_cases hqc : qc = c'
    · subst hqc
      by_cases h2 : M.leftOf sv qc = some ob
      · simp only [↓reduceIte, h2, dite_true]
        have hob : ob = b := Option.some.inj (h2.symm.trans hb)
        subst hob
        obtain ⟨s, b', c'', ι, j', k'⟩ := p'
        by_cases hc : c'' = qc
        · subst hc
          by_cases hb' : b' = ob
          · subst hb'
            by_cases hj : j' = oj
            · subst hj
              by_cases hk : k' = qk
              · subst hk
                exact hall s ι j' k'
              · rw [basisRow_zero_of_rightIdx_ne ML hV' _ _ _ _ _ _ _ _ _ _ _ hk,
                  basisRow_zero_of_rightIdx_ne ML hV _ _ _ _ _ _ _ _ _ _ _ hk, mul_zero]
            · rw [basisRow_zero_of_leftIdx_ne ML hT' _ _ _ _ _ _ _ _ _ _ _ hj,
                basisRow_zero_of_leftIdx_ne ML hT _ _ _ _ _ _ _ _ _ _ _ hj, mul_zero]
          · rw [basisRow_zero_of_left_ne ML hT' _ _ hb', basisRow_zero_of_left_ne ML hT _ _ hb', mul_zero]
        · rw [basisRow_of_ne_block ML hV' _ _ (Ne.symm hc), basisRow_of_ne_block ML hV _ _ (Ne.symm hc), mul_zero]
      · simp only [↓reduceIte, h2, dite_false, mul_zero]
    · simp only [hqc, ↓reduceIte, mul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ML.mrow_other V' sv ev _ _ hw,
      ML.mrow_other V sv ev _ _ hw, mul_zero]

omit ML in
/-- The composite step on probe rows is linear in the probe row. -/
theorem compP_smul (w : List (Fin R.letters)) (A' : M.LMat) (t : L.K) (G : M.PRow) :
    M.compP w A' (t • G) = t • M.compP w A' G := by
  funext p o q
  simp only [MoritaLines.compP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include ML in
/-- **The rank-one step after an input twist**: values at the station with one operator `W^* W` have proportional
probe rows when, after one invertible input matrix `Ψ` commuting with the station, both are kept by both actions. -/
theorem mrow_smul_of_gram_eq_twist {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (Ψ Ψi : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) (hΨ : Ψ * Ψi = 1)
    (c : Fin M.blocks) (hΨS : Ψ * wordStation laws M u c = wordStation laws M u c * Ψ)
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) (V * Ψ))
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
      (V' * Ψ))
    (hT : R.TwistedBy laws 1 (V * Ψ)) (hT' : R.TwistedBy laws 1 (V' * Ψ)) {sv : SelWord R} (ev : sv.letters = v)
    (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V sv) (hsel' : SelectedIn laws V' sv)
    (hG : R.adj (V * wordStation laws M u c) * (V * wordStation laws M u c) =
      R.adj (V' * wordStation laws M u c) * (V' * wordStation laws M u c))
    (hnz : ML.mrow V sv ev c ≠ 0) : ∃ t : L.K, ML.mrow V' sv ev c = t • ML.mrow V sv ev c := by
  have hsΨ : ∀ X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K,
      SelectedIn laws X sv → SelectedIn laws (X * Ψ) sv := fun X hX => by
    unfold SelectedIn at *; rw [← Matrix.mul_assoc, hX]
  have hback : ∀ X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K,
      ML.mrow X sv ev c = M.compP u (ML.lmatM Ψi) (ML.mrow (X * Ψ) sv ev c) := fun X => by
    rw [← ML.mrow_mul, Matrix.mul_assoc, hΨ, Matrix.mul_one]
  have hG' : R.adj (V * Ψ * wordStation laws M u c) * (V * Ψ * wordStation laws M u c) =
      R.adj (V' * Ψ * wordStation laws M u c) * (V' * Ψ * wordStation laws M u c) := by
    have e : ∀ X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K,
        X * Ψ * wordStation laws M u c = X * wordStation laws M u c * Ψ := fun X => by
      rw [Matrix.mul_assoc, hΨS, ← Matrix.mul_assoc]
    have g : ∀ W W' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K,
        R.adj W * W = R.adj W' * W' → R.adj (W * Ψ) * (W * Ψ) = R.adj (W' * Ψ) * (W' * Ψ) := by
      intro W W' h
      rw [R.adj_mul, R.adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.adj W), h]
      simp only [Matrix.mul_assoc]
    rw [e V, e V']
    exact g _ _ hG
  have hnz' : ML.mrow (V * Ψ) sv ev c ≠ 0 := by
    intro h0
    apply hnz
    rw [hback V, h0]
    funext p o q
    simp [MoritaLines.compP]
  obtain ⟨t, ht⟩ := mrow_smul_of_gram_eq ML hV hV' hT hT' ev hl (hsΨ V hsel) (hsΨ V' hsel') c hG' hnz'
  exact ⟨t, by rw [hback V', ht, compP_smul, ← hback V]⟩

include ML in
/-- **The rank-one step at a moved station**: if untwisted maps `V₁`, `V₁'` are read after one invertible input
matrix `Ψi` that carries the station `c` to the station `c'` (`Ψi · 1_c = 1_{c'} · Ψi`), and the operators of the
values `V₁ Ψi` at `c` agree, then the probe rows of `V₁`, `V₁'` at `c'` are proportional. -/
theorem mrow_smul_of_gram_eq_moved {u₁ : List (Fin R.letters)}
    {V₁ V₁' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u₁) L.K}
    (Ψ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (Ψi : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u) L.K) (hΨ : Ψi * Ψ = 1)
    (c c' : Fin M.blocks) (hS : Ψi * wordStation laws M u c = wordStation laws M u₁ c' * Ψi)
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u₁) (wordPassage (R.refPassage laws) v) V₁)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u₁) (wordPassage (R.refPassage laws) v) V₁')
    (hT : R.TwistedBy laws 1 V₁) (hT' : R.TwistedBy laws 1 V₁') {sv : SelWord R} (ev : sv.letters = v)
    (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V₁ sv) (hsel' : SelectedIn laws V₁' sv)
    (hG : R.adj (V₁ * Ψi * wordStation laws M u c) * (V₁ * Ψi * wordStation laws M u c) =
      R.adj (V₁' * Ψi * wordStation laws M u c) * (V₁' * Ψi * wordStation laws M u c))
    (hnz : ML.mrow V₁ sv ev c' ≠ 0) : ∃ t : L.K, ML.mrow V₁' sv ev c' = t • ML.mrow V₁ sv ev c' := by
  have e : ∀ X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u₁) L.K,
      X * Ψi * wordStation laws M u c = X * wordStation laws M u₁ c' * Ψi := fun X => by
    rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc]
  rw [e V₁, e V₁'] at hG
  have hadj : R.adj Ψ * R.adj Ψi = 1 := by
    rw [← R.adj_mul, hΨ]
    ext i j
    simp [RecordDatum.adj, Matrix.one_apply, apply_ite R.conj, map_one, map_zero]
  have form : ∀ W : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u₁) L.K,
      R.adj (W * Ψi) * (W * Ψi) = R.adj Ψi * (R.adj W * W) * Ψi := fun W => by
    rw [R.adj_mul]; simp only [Matrix.mul_assoc]
  have back : ∀ G : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K,
      R.adj Ψ * (R.adj Ψi * G * Ψi) * Ψ = G := fun G => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hadj, Matrix.one_mul, Matrix.mul_assoc, hΨ, Matrix.mul_one]
  rw [form, form] at hG
  have hG' := congrArg (fun Y => R.adj Ψ * Y * Ψ) hG
  simp only [back] at hG'
  exact mrow_smul_of_gram_eq ML hV hV' hT hT' ev hl hsel hsel' c' hG' hnz

/-! ### The corner of a diagonal matrix unit -/

omit ML in
/-- Left multiplication is additive and homogeneous in the multiplier. -/
theorem leftMulR_sum_smul {ι : Type} (A : RegAlgebra R.Reg L.K) (s : Finset ι) (a : ι → L.K)
    (z : ι → R.Reg → L.K) : leftMulR A (∑ i ∈ s, a i • z i) = ∑ i ∈ s, a i • leftMulR A (z i) := by
  ext x y
  simp only [leftMulR, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit ML in
include laws in
/-- The product is additive and homogeneous in its left factor. -/
theorem prod_sum_smul_left {ι : Type} (s : Finset ι) (a : ι → L.K) (z : ι → R.Reg → L.K) (y : R.Reg → L.K) :
    R.prod (∑ i ∈ s, a i • z i) y = ∑ i ∈ s, a i • R.prod (z i) y := by
  rw [← MoritaRel.leftMulR_mulVec laws, leftMulR_sum_smul, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mulVec, MoritaRel.leftMulR_mulVec laws]

omit ML in
include laws in
/-- The product is additive and homogeneous in its right factor. -/
theorem prod_sum_smul_right {ι : Type} (s : Finset ι) (a : ι → L.K) (z : ι → R.Reg → L.K) (y : R.Reg → L.K) :
    R.prod y (∑ i ∈ s, a i • z i) = ∑ i ∈ s, a i • R.prod y (z i) := by
  rw [← MoritaRel.leftMulR_mulVec laws, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, MoritaRel.leftMulR_mulVec laws]

omit ML in
/-- **The corner of a diagonal matrix unit is one-dimensional**: `e_jj x e_jj = x_(jj) e_jj`. -/
theorem unit_corner (b : Fin M.blocks) (j : Fin (M.size b)) (x : R.Reg → L.K) :
    R.prod (M.unit b j j) (R.prod x (M.unit b j j)) = M.coord x b j j • M.unit b j j := by
  classical
  conv_lhs => rw [M.expand x]
  have hx : (∑ b', ∑ j', ∑ k', M.coord x b' j' k' • M.unit b' j' k') =
      ∑ q : (Σ b' : Fin M.blocks, Fin (M.size b') × Fin (M.size b')), M.coord x q.1 q.2.1 q.2.2 •
        M.unit q.1 q.2.1 q.2.2 := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b' _ => by rw [Fintype.sum_prod_type]
  rw [hx, prod_sum_smul_left (laws := laws), prod_sum_smul_right (laws := laws), Finset.sum_eq_single ⟨b, j, j⟩]
  · simp only [M.unit_mul, dite_true, ↓reduceIte, smul_eq_mul]
  · rintro ⟨b', j', k'⟩ _ hne
    have p0 : ∀ y : R.Reg → L.K, R.prod y 0 = 0 := fun y => by funext i; simp [RecordDatum.prod]
    have p0' : ∀ y : R.Reg → L.K, R.prod 0 y = 0 := fun y => by funext i; simp [RecordDatum.prod]
    by_cases hb : b' = b
    · subst hb
      by_cases hk : k' = j
      · subst hk
        have hj : j' ≠ k' := fun h => hne (by rw [h])
        simp only [M.unit_mul, dite_true, ↓reduceIte]
        rw [if_neg (Ne.symm hj), smul_zero]
      · simp only [M.unit_mul, dite_true, if_neg hk, p0, smul_zero]
    · simp only [M.unit_mul, dif_neg hb, p0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit ML in
/-- **In the range of a left multiplication by an element with one-dimensional corner, inside a family of vectors on
which the matrix units of a block act as on a column, the vectors are proportional.** -/
theorem proportional_of_corner {X : Type} [Fintype X] [DecidableEq X] (b : Fin M.blocks) (B : Fin (M.size b) → (R.Reg × X → L.K))
    (hB : ∀ j₁ j₂ j, (leftMulR (R.regAlgebra laws) (M.unit b j₁ j₂) ⊗ₖ (1 : Matrix X X L.K)) *ᵥ B j =
      if j = j₂ then B j₁ else 0)
    (f : R.Reg → L.K) (lf : (R.Reg → L.K) → L.K) (hf : ∀ x, R.prod f (R.prod x f) = lf x • f)
    (y y' : Fin (M.size b) → L.K)
    (hY : (leftMulR (R.regAlgebra laws) f ⊗ₖ (1 : Matrix X X L.K)) *ᵥ (∑ j, y j • B j) = ∑ j, y j • B j)
    (hY' : (leftMulR (R.regAlgebra laws) f ⊗ₖ (1 : Matrix X X L.K)) *ᵥ (∑ j, y' j • B j) = ∑ j, y' j • B j)
    {j₁ : Fin (M.size b)} (hj₁ : y j₁ ≠ 0) :
    ∃ t : L.K, ∑ j, y' j • B j = t • ∑ j, y j • B j := by
  classical
  set Lw : (R.Reg → L.K) → Matrix (R.Reg × X) (R.Reg × X) L.K :=
    fun x => leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix X X L.K) with hLw
  have hmul : ∀ a b', Lw (R.prod a b') = Lw a * Lw b' := fun a b' => by
    simp only [hLw, R.leftMulR_prod laws, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hsum : ∀ j₂, Lw (M.unit b j₂ j₁) *ᵥ (∑ j, y j • B j) = y j₁ • B j₂ := fun j₂ => by
    rw [Matrix.mulVec_sum]
    have e : ∀ j, Lw (M.unit b j₂ j₁) *ᵥ (y j • B j) = if j = j₁ then y j • B j₂ else 0 := fun j => by
      rw [Matrix.mulVec_smul]
      simp only [hLw]
      rw [hB]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_eq']
    simp
  have hBj : ∀ j₂, B j₂ = (y j₁)⁻¹ • Lw (M.unit b j₂ j₁) *ᵥ (∑ j, y j • B j) := fun j₂ => by
    rw [hsum, smul_smul, inv_mul_cancel₀ hj₁, one_smul]
  refine ⟨∑ j₂, y' j₂ * (y j₁)⁻¹ * lf (M.unit b j₂ j₁), ?_⟩
  conv_lhs => rw [← hY']
  rw [Matrix.mulVec_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [Matrix.mulVec_smul, hBj j₂, Matrix.mulVec_smul, ← hY, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change y' j₂ • ((y j₁)⁻¹ • ((Lw f * Lw (M.unit b j₂ j₁) * Lw f) *ᵥ _)) = _
  rw [← hmul, ← hmul, R.prod_assoc laws, hf]
  have hs : Lw (lf (M.unit b j₂ j₁) • f) = lf (M.unit b j₂ j₁) • Lw f := by
    simp only [hLw]
    rw [show leftMulR (R.regAlgebra laws) (lf (M.unit b j₂ j₁) • f) =
        lf (M.unit b j₂ j₁) • leftMulR (R.regAlgebra laws) f by
      ext a c; simp [leftMulR, Finset.mul_sum, mul_left_comm], Matrix.smul_kronecker]
  rw [hs, Matrix.smul_mulVec, smul_smul, smul_smul]

omit ML in
/-- **A multiplicative invertible matrix keeps one-dimensional corners**: the image of a diagonal matrix unit has a
one-dimensional corner. -/
theorem twisted_corner (φ φ' : Matrix R.Reg R.Reg L.K) (hmul : ∀ a w, φ *ᵥ R.prod a w = R.prod (φ *ᵥ a) (φ *ᵥ w))
    (hφ : φ * φ' = 1) (b : Fin M.blocks) (j : Fin (M.size b)) (x : R.Reg → L.K) :
    R.prod (φ *ᵥ M.unit b j j) (R.prod x (φ *ᵥ M.unit b j j)) =
      M.coord (φ' *ᵥ x) b j j • (φ *ᵥ M.unit b j j) := by
  have hx : x = φ *ᵥ (φ' *ᵥ x) := by rw [Matrix.mulVec_mulVec, hφ, Matrix.one_mulVec]
  conv_lhs => rw [hx, ← hmul, ← hmul, unit_corner, Matrix.mulVec_smul]

omit ML in
include laws in
/-- The record inner product is positive on nonzero vectors: `⟨v, v⟩ = 0` only at `v = 0`. -/
theorem inner_self_ne_zero {X : Type} [Fintype X] {w : X → L.K} (hw : w ≠ 0) : R.inner w w ≠ 0 := by
  intro h
  apply hw
  have he : L.complexEmbedding (R.inner w w) = ∑ p, ((Complex.normSq (L.complexEmbedding (w p)) : ℝ) : ℂ) := by
    simp only [RecordDatum.inner, map_sum, map_mul, laws.conj_embedding]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
  rw [h, map_zero] at he
  have hre := congrArg Complex.re he
  simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at hre
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Complex.normSq_nonneg _)).mp hre.symm
  funext p
  have := hall p (Finset.mem_univ _)
  rw [Complex.normSq_eq_zero, map_eq_zero_iff _ L.complexEmbedding.injective] at this
  exact this

omit ML in
/-- **Gram data between proportional vectors.** -/
theorem eq_smul_of_gram {X : Type} [Fintype X] {Y₀ Y Y₀' Y' : X → L.K} {α α' t : L.K} (hY : Y = α • Y₀)
    (hY' : Y' = α' • Y₀') (h₀ : Y₀' = t • Y₀) (hN : R.inner Y₀ Y₀ ≠ 0) (g₀ : R.inner Y₀ Y₀ = R.inner Y₀' Y₀')
    (g₁ : R.inner Y₀ Y = R.inner Y₀' Y') : Y' = t • Y := by
  subst hY hY' h₀
  have e₁ : ∀ (a : L.K), R.inner Y₀ (a • Y₀) = a * R.inner Y₀ Y₀ := fun a => by
    rw [show R.inner Y₀ (a • Y₀) = R.inner ((1 : L.K) • Y₀) (a • Y₀) by rw [one_smul], inner_smul_smul, map_one,
      one_mul]
  rw [inner_smul_smul] at g₀
  rw [e₁, smul_smul, inner_smul_smul] at g₁
  have ht : R.conj t * t = 1 := by
    have h2 : (R.conj t * t) * R.inner Y₀ Y₀ = 1 * R.inner Y₀ Y₀ := by rw [one_mul]; exact g₀.symm
    exact mul_right_cancel₀ hN h2
  have hα : α = α' := by
    have : α * R.inner Y₀ Y₀ = α' * R.inner Y₀ Y₀ := by
      rw [g₁, show R.conj t * (α' * t) = α' * (R.conj t * t) by ring, ht, mul_one]
    exact mul_right_cancel₀ hN this
  rw [hα, smul_comm]

include ML in
/-- **The image of a basis vector under a right-linear map onto a selected word of line letters** lies in the span
of the basis vectors of the word at its outer pair at the station and the right index of the input. -/
theorem image_basisVec_span {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    {sv : SelWord R} (ev : sv.letters = v) (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V sv)
    (s : SelOver R u) (b c b₀ : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) (k : Fin (M.size c))
    (hb : M.leftOf sv c = some b₀) :
    V *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
      ∑ j' : Fin (M.size b₀), ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩ •
        M.basisVec hsize ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩ := by
  classical
  set r : Fin (M.size b₀) → M.BasisIdx v := fun j' => ⟨⟨sv, ev⟩, b₀, c, M.lineIdx sv b₀ c hb, j', k⟩ with hr
  have rinj : Function.Injective r := fun j₁ j₂ h => by
    simp only [hr, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact h.1
  rw [ML.image_basisVec V]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image r)) ?_, Finset.sum_image fun x _ y _ h => rinj h]
  intro q _ hq
  suffices h0 : ML.basisRow V ⟨s, b, c, ι, j, k⟩ q = 0 by rw [h0, zero_smul]
  by_contra hne
  apply hq
  have h1 : q.1 = ⟨sv, ev⟩ := by
    by_contra h
    exact hne (basisRow_of_ne_sel ML ev hsel _ q h)
  have h3 : q.2.2.1 = c := by
    by_contra h
    exact hne (basisRow_of_ne_block ML hV _ q h)
  obtain ⟨s', b', c', ι', j', k'⟩ := q
  simp only at h1 h3
  subst h1 h3
  have hk : k' = k := by
    by_contra h
    exact hne (basisRow_zero_of_rightIdx_ne ML hV _ _ _ _ _ _ _ _ _ _ _ (Ne.symm h))
  subst hk
  have hb' : M.leftOf sv c' = some b' :=
    (M.leftOf_eq_some_iff sv b' c').mpr ⟨ι', M.leftIdx_of_isLine sv hl b' c' ι'⟩
  have hbb : b' = b₀ := Option.some.inj (hb'.symm.trans hb)
  subst hbb
  have : ι' = M.lineIdx sv b' c' hb := (M.midx_subsingleton sv hl _ _).elim _ _
  subst this
  exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩

include ML in
/-- **A matrix unit acts on a basis vector of a selected word as on a matrix unit from the left.** -/
theorem leftUnit_basisVec (sw : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx sw b c) (j : Fin (M.size b))
    (k : Fin (M.size c)) (j₁ j₂ : Fin (M.size b)) :
    (leftMulR (R.regAlgebra laws) (M.unit b j₁ j₂) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ
      M.basisVec hsize (⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ : M.BasisIdx sw.letters) =
        if j = j₂ then M.basisVec hsize (⟨⟨sw, rfl⟩, b, c, ι, j₁, k⟩ : M.BasisIdx sw.letters) else 0 := by
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, ML.line_left]
  by_cases h : j = j₂
  · subst h; simp
  · simp [Ne.symm h, h]

include ML in
/-- **A block unit acts on a basis vector of a selected word as the indicator of its left block.** -/
theorem blockUnit_basisVec (sw : SelWord R) (b c : Fin M.blocks) (ι : M.MIdx sw b c) (j : Fin (M.size b))
    (k : Fin (M.size c)) (β : Fin M.blocks) :
    (leftMulR (R.regAlgebra laws) (M.blockUnit β) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ
      M.basisVec hsize (⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ : M.BasisIdx sw.letters) =
        if β = b then M.basisVec hsize (⟨⟨sw, rfl⟩, b, c, ι, j, k⟩ : M.BasisIdx sw.letters) else 0 := by
  classical
  unfold MoritaLines.blockUnit
  rw [R.leftMulR_finsum laws, sum_kronecker', Matrix.sum_mulVec]
  by_cases h : β = b
  · subst h
    simp only [leftUnit_basisVec ML, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [MoritaLines.basisVec_mk, ML.line_left, dif_neg h]

omit ML in
/-- **A diagonal matrix unit lies in its block.** -/
theorem prod_blockUnit_unit (b : Fin M.blocks) (j : Fin (M.size b)) :
    R.prod (M.blockUnit b) (M.unit b j j) = M.unit b j j := by
  classical
  unfold MoritaLines.blockUnit
  have : (∑ j' : Fin (M.size b), M.unit b j' j') = ∑ j' ∈ Finset.univ, (1 : L.K) • M.unit b j' j' := by simp
  rw [this, prod_sum_smul_left (laws := laws), Finset.sum_eq_single j]
  · simp [M.unit_mul]
  · intro j' _ hj; simp [M.unit_mul, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

include ML in
/-- **The rank-one step for values twisted on the left**: for right-linear maps twisted on the left by one
multiplicative invertible `φ` (permuting the blocks by `τ`), with their images in the selected part of a selected word
`sv` of line letters with a left block at the station `c`, if their values at `c` have the same operator `W^* W`, the
second value at `c` is a multiple of the first. -/
theorem station_smul_of_gram_eq_twisted
    {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (hV' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V')
    (φ φ' : Matrix R.Reg R.Reg L.K) (hmul : ∀ a w, φ *ᵥ R.prod a w = R.prod (φ *ᵥ a) (φ *ᵥ w))
    (hφ : φ * φ' = 1) (τ : Equiv.Perm (Fin M.blocks)) (hτ : ∀ β, φ *ᵥ M.blockUnit β = M.blockUnit (τ β))
    (hT : R.TwistedBy laws φ V) (hT' : R.TwistedBy laws φ V') {sv : SelWord R} (ev : sv.letters = v)
    (hl : ∀ y ∈ sv, M.isLine y.1) (hsel : SelectedIn laws V sv) (hsel' : SelectedIn laws V' sv) (c : Fin M.blocks)
    {b₀ : Fin M.blocks} (hb : M.leftOf sv c = some b₀)
    (hG : R.adj (V * wordStation laws M u c) * (V * wordStation laws M u c) =
      R.adj (V' * wordStation laws M u c) * (V' * wordStation laws M u c))
    (hnz : V * wordStation laws M u c ≠ 0) :
    ∃ t : L.K, V' * wordStation laws M u c = t • (V * wordStation laws M u c) := by
  classical
  subst ev
  set St := wordStation laws M u c with hSt
  set line := M.lineIdx sv b₀ c hb
  -- left multiplications on the two words
  set Lu : (R.Reg → L.K) → Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
    fun x => leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)
  set Lv : (R.Reg → L.K) → Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim sv.letters)
      L.K := fun x => leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)
  -- the operators read the inner products of the values
  have gram : ∀ x y, R.inner ((V * St) *ᵥ x) ((V * St) *ᵥ y) = R.inner ((V' * St) *ᵥ x) ((V' * St) *ᵥ y) := by
    intro x y
    rw [R.inner_mulVec_adj laws, Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec, ← R.inner_mulVec_adj laws]
  -- the station on basis vectors
  have hst : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K)
      (p : M.BasisIdx u), (X * St) *ᵥ M.basisVec hsize p = if p.2.2.1 = c then X *ᵥ M.basisVec hsize p else 0 := by
    intro X p
    rw [← Matrix.mulVec_mulVec, hSt, wordStation_basisVec ML]
    split_ifs <;> simp
  -- a twisted value keeps the corner of the image of the left unit of its input
  have hcorner : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
      R.TwistedBy laws φ X → ∀ (s : SelOver R u) (b c' : Fin M.blocks) (ι : M.MIdx s.1 b c') (j : Fin (M.size b))
      (k : Fin (M.size c')) (j₁ : Fin (M.size b)),
      X *ᵥ M.basisVec hsize ⟨s, b, c', ι, j₁, k⟩ =
        Lv (φ *ᵥ M.unit b j₁ j) *ᵥ (X *ᵥ M.basisVec hsize ⟨s, b, c', ι, j, k⟩) := by
    intro X hX s b c' ι j k j₁
    rw [← ML.basisVec_leftUnit b j₁ j s c' ι k, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
  have hLv : ∀ a w : R.Reg → L.K, Lv (R.prod a w) = Lv a * Lv w := fun a w => by
    simp only [Lv, R.leftMulR_prod laws, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  -- the vectors of the word at the outer pair `(b₀, c)` and the right index `k`
  set B : Fin (M.size c) → Fin (M.size b₀) → (R.Reg × WordIdx R.letterDim sv.letters → L.K) :=
    fun k j' => M.basisVec hsize (⟨⟨sv, rfl⟩, b₀, c, line, j', k⟩ : M.BasisIdx sv.letters)
  have hspan : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) sv.letters) X →
      SelectedIn laws X sv → ∀ (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b))
      (k : Fin (M.size c)), X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
        ∑ j', ML.basisRow X ⟨s, b, c, ι, j, k⟩ ⟨⟨sv, rfl⟩, b₀, c, line, j', k⟩ • B k j' :=
    fun X hX hXs s b ι j k => image_basisVec_span ML hX rfl hl hXs s b c b₀ ι j k hb
  -- off the block `b₀` the values vanish
  have hkill : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
      R.TwistedBy laws φ X →
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) sv.letters) X →
      SelectedIn laws X sv → ∀ (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b))
      (k : Fin (M.size c)), τ b ≠ b₀ → X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ = 0 := by
    intro X hXT hX hXs s b ι j k hτb
    have e1 := hcorner X hXT s b c ι j k j
    have hfe : φ *ᵥ M.unit b j j = R.prod (M.blockUnit (τ b)) (φ *ᵥ M.unit b j j) := by
      rw [← hτ, ← hmul, prod_blockUnit_unit (laws := laws)]
    have e2 : X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
        Lv (M.blockUnit (τ b)) *ᵥ (X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩) := by
      conv_lhs => rw [e1, hfe, hLv, ← Matrix.mulVec_mulVec, ← e1]
    rw [e2, hspan X hX hXs, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [Matrix.mulVec_smul]
    simp only [Lv, B]
    rw [blockUnit_basisVec ML, if_neg hτb, smul_zero]
  -- a basis vector with a nonzero value at the station
  have hex : ∃ p : M.BasisIdx u, (V * St) *ᵥ M.basisVec hsize p ≠ 0 := by
    by_contra h
    push_neg at h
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
    exact hp₀ (hkill V hT hV hsel _ _ _ _ _ h)
  have hf := twisted_corner (laws := laws) φ φ' hmul hφ b₀' j₀
  have hB : ∀ j₁ j₂ j, (leftMulR (R.regAlgebra laws) (M.unit b₀ j₁ j₂) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ B k₀ j =
        if j = j₂ then B k₀ j₁ else 0 := fun j₁ j₂ j => leftUnit_basisVec ML sv b₀ c line j k₀ j₁ j₂
  -- the coefficients at the right index `k₀`
  let y : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K →
      (s : SelOver R u) → M.MIdx s.1 b₀' c → Fin (M.size b₀) → L.K :=
    fun X s ι j' => ML.basisRow X ⟨s, b₀', c, ι, j₀, k₀⟩ ⟨⟨sv, rfl⟩, b₀, c, line, j', k₀⟩
  have hYX : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
      R.TwistedBy laws φ X →
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) sv.letters) X →
      SelectedIn laws X sv → ∀ (s : SelOver R u) (ι : M.MIdx s.1 b₀' c),
      X *ᵥ M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩ = ∑ j', y X s ι j' • B k₀ j' :=
    fun X _ hX hXs s ι => hspan X hX hXs s b₀' ι j₀ k₀
  have hfix : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
      R.TwistedBy laws φ X →
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) sv.letters) X →
      SelectedIn laws X sv → ∀ (s : SelOver R u) (ι : M.MIdx s.1 b₀' c),
      (leftMulR (R.regAlgebra laws) (φ *ᵥ M.unit b₀' j₀ j₀) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ
          (∑ j', y X s ι j' • B k₀ j') = ∑ j', y X s ι j' • B k₀ j' := by
    intro X hXT hX hXs s ι
    rw [← hYX X hXT hX hXs s ι]
    exact (hcorner X hXT s b₀' c ι j₀ k₀ j₀).symm
  have hcoef : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
      R.TwistedBy laws φ X →
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) sv.letters) X →
      SelectedIn laws X sv → ∀ (s : SelOver R u) (ι : M.MIdx s.1 b₀' c),
      X *ᵥ M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩ ≠ 0 → ∃ j₁, y X s ι j₁ ≠ 0 := by
    intro X hXT hX hXs s ι hne
    by_contra h
    push_neg at h
    apply hne
    rw [hYX X hXT hX hXs s ι]
    simp [h]
  have hP0' : V' *ᵥ M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩ ≠ 0 := by
    intro h0
    have e := gram (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩) (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩)
    rw [hst, hst] at e
    simp only [↓reduceIte, h0] at e
    exact inner_self_ne_zero (laws := laws) hp₀ (e.trans (by simp [RecordDatum.inner]))
  obtain ⟨j₁, hj₁⟩ := hcoef V hT hV hsel s₀ ι₀ hp₀
  obtain ⟨j₁', hj₁'⟩ := hcoef V' hT' hV' hsel' s₀ ι₀ hP0'
  obtain ⟨t, ht⟩ := proportional_of_corner (laws := laws) b₀ (B k₀) hB _ _ hf (y V s₀ ι₀) (y V' s₀ ι₀)
    (hfix V hT hV hsel s₀ ι₀) (hfix V' hT' hV' hsel' s₀ ι₀) hj₁
  rw [← hYX V hT hV hsel, ← hYX V' hT' hV' hsel'] at ht
  have hcore : ∀ (s : SelOver R u) (ι : M.MIdx s.1 b₀' c),
      V' *ᵥ M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩ = t • V *ᵥ M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩ := by
    intro s ι
    obtain ⟨α, hα⟩ := proportional_of_corner (laws := laws) b₀ (B k₀) hB _ _ hf (y V s₀ ι₀) (y V s ι)
      (hfix V hT hV hsel s₀ ι₀) (hfix V hT hV hsel s ι) hj₁
    obtain ⟨α', hα'⟩ := proportional_of_corner (laws := laws) b₀ (B k₀) hB _ _ hf (y V' s₀ ι₀) (y V' s ι)
      (hfix V' hT' hV' hsel' s₀ ι₀) (hfix V' hT' hV' hsel' s ι) hj₁'
    rw [← hYX V hT hV hsel, ← hYX V hT hV hsel] at hα
    rw [← hYX V' hT' hV' hsel', ← hYX V' hT' hV' hsel'] at hα'
    have g₀ := gram (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩) (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩)
    have g₁ := gram (M.basisVec hsize ⟨s₀, b₀', c, ι₀, j₀, k₀⟩) (M.basisVec hsize ⟨s, b₀', c, ι, j₀, k₀⟩)
    simp only [hst, ↓reduceIte] at g₀ g₁
    exact eq_smul_of_gram hα hα' ht (inner_self_ne_zero (laws := laws) hp₀) g₀ g₁
  refine ⟨t, matrix_eq_of_mulVec_forall fun y₀ => ?_⟩
  rw [ML.basis_expand y₀, Matrix.mulVec_sum, Matrix.smul_mulVec, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm]
  congr 1
  obtain ⟨s, b, c', ι, j, k⟩ := p
  rw [hst, hst]
  by_cases hc : c' = c
  swap
  · simp [hc]
  subst c'
  simp only [↓reduceIte]
  by_cases hbb : b = b₀'
  · subst hbb
    have ek : ∀ (X : Matrix (R.Reg × WordIdx R.letterDim sv.letters) (R.Reg × WordIdx R.letterDim u) L.K),
        RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
          (wordPassage (R.refPassage laws) sv.letters) X →
        X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.unit c k₀ k) *ᵥ
            (X *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k₀⟩) := fun X hX => by
      rw [← ML.basisVec_rightUnit' c k₀ k s b ι j, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
    rw [ek V' hV', ek V hV, hcorner V' hT' s b c ι j₀ k₀ j, hcorner V hT s b c ι j₀ k₀ j, hcore s ι,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  · have hτb : τ b ≠ b₀ := fun h => hbb (τ.injective (h.trans hτ0.symm))
    rw [hkill V' hT' hV' hsel' s b ι j k hτb, hkill V hT hV hsel s b ι j k hτb, smul_zero]

include ML in
/-- **The probe row at the station `c` is the probe row of the value at `c`.** -/
theorem mrow_mul_wordStation {V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.mrow (V * wordStation laws M u c) sv ev c = ML.mrow V sv ev c := by
  funext P o q
  obtain ⟨w, p⟩ := P
  by_cases hw : w = u
  · subst hw
    rw [ML.mrow_mk, ML.mrow_mk]
    split_ifs with hq hb
    · subst hq
      unfold MultLines.basisRow
      rw [← Matrix.mulVec_mulVec, wordStation_basisVec ML]
      split_ifs with hc
      · rfl
      · have := basisRow_of_ne_block ML hV p ⟨⟨sv, ev⟩, o.1, q.1, M.lineIdx sv o.1 q.1 hb, o.2, q.2⟩ (Ne.symm hc)
        unfold MultLines.basisRow at this
        rw [this, Matrix.mulVec_zero]
        simp [MultLines.basisCoef, RecordDatum.inner]
    · rfl
    · rfl
  · rw [ML.mrow_other _ sv ev c _ hw, ML.mrow_other _ sv ev c _ hw]

end Link

end SymPlGH.Paper.Section14Record
