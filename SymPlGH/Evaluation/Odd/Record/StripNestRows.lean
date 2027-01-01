module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeColumn
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRows

/-!
# Lemma 14.37 on the probe rows of a nested word subdivision

Lemma 14.37 (`P ⊗ L` at the right block `b` has the multiplicities of `P` at the right block `c`, `L` being a total line
of rank one at each pair of its bijection; `L' Q` relabels the left blocks of `Q` bijectively; so `T_c` is a unitary
image of the column `t_b` tensored with a nonzero map, and the update is linear on the whole column: no nonzero row
cancels. Induction over the letters), Lemma 14.37 (at fixed right
block `c`, right linearity sends an input with matrix indices `(j,k)` to a sum with indices `(j',k)`, with coefficients
independent of `k`).

The rows of a node keep the matrix units on the side where the node is linear: at the twist `1` the right block and
index (`trow_one_rightProj`) with no dependence on the right index (`trow_one_right_indep`); at the twist inverse to its
top label the left block and index (`unitOf_leftLin_inv`, `trow_inv_leftProj`) with no dependence on the left index
(`trow_inv_left_indep`). Whether a probe row of a node at an output word of lines vanishes does not depend on the twist
(`prow_ne_zero_twist_iff`). The probe row of an identity at the twist `1` is the indicator of its output line
(`prow_id_one_line`); at a twist it reads the selected word moved back (`prow_id_support`).

* `tensP_idRight_ne_zero_iff`, `tensP_idLeft_ne_zero_iff`: **a tensor step with the identity of a line only relabels**,
  on the right at the twist `1` and on the left against a node read at the twist inverse to its top label;
* `prow_outer_ne_zero_iff`, `prow_outer_support`: the probe row of `I_(L') ⊗ X ⊗ I_(Lᵛ)` is nonzero exactly when that
  of `X` at the forced block is, and it sits at the far slot moved back by the top label of the rest and the dual slot;
* `prow_letter_ne_zero_iff`: one letter, with the gate killing the rows of unmatched slots and none of the matched ones
  but zero (the range condition);
* `prow_nestStrip_ne_zero_iff`: **the probe row of a nested word subdivision is nonzero exactly on the diagonal of its
  letters and when the probe row of the child at the forced block (`forcedBlock`) is nonzero.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The row of an identity at the twist `1`** is the indicator of equal basis indices. -/
theorem trow_id_one (w : List (Fin R.letters)) (p r : M.BasisIdx w) :
    ML.trow (Expr.id w) 1 1 p r = if p = r then 1 else 0 := by
  unfold trow basisRow
  rw [R.unitOf_id laws w 1 rfl, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mulVec,
    ML.basisCoef_basisVec]

/-- **Whether a probe row vanishes does not depend on the twist**, at an output word of lines: both twists have the
column of the doubled test at the twist `1` (`col_ne_zero_iff_prowAt`). -/
theorem prow_ne_zero_twist_iff {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h h' : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c ≠ 0 ↔ ML.prow e ℓ h' sv ev c ≠ 0 := by
  rw [Ne, ML.prow_eq_zero_iff_prowAt, Ne, ML.prow_eq_zero_iff_prowAt]
  exact (ML.col_ne_zero_iff_prowAt e ℓ h sv ev hv c).symm.trans (ML.col_ne_zero_iff_prowAt e ℓ h' sv ev hv c)

include ML in
/-- **A left unit `e_(b,j₀,j)` on a basis vector** moves its left index `j` to `j₀` at the left block `b`, and kills the
other basis vectors. -/
theorem basisVec_leftUnit {u : List (Fin R.letters)} (b : Fin M.blocks) (j₀ j : Fin (M.size b))
    (s : SelOver R u) (c : Fin M.blocks) (ι : M.MIdx s.1 b c) (k : Fin (M.size c)) :
    (leftMulR (R.regAlgebra laws) (M.unit b j₀ j) ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))
        *ᵥ M.basisVec hsize ⟨s, b, c, ι, j, k⟩ = M.basisVec hsize ⟨s, b, c, ι, j₀, k⟩ := by
  obtain ⟨sw, rfl⟩ := s
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, ML.line_left]
  simp

include ML in
/-- **A right unit `e_(c,k,k₀)` on a basis vector** moves its right index `k` to `k₀` at the right block `c`. -/
theorem basisVec_rightUnit' {u : List (Fin R.letters)} (c : Fin M.blocks) (k k₀ : Fin (M.size c))
    (s : SelOver R u) (b : Fin M.blocks) (ι : M.MIdx s.1 b c) (j : Fin (M.size b)) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k₀) *ᵥ
        M.basisVec hsize ⟨s, b, c, ι, j, k⟩ = M.basisVec hsize ⟨s, b, c, ι, j, k₀⟩ := by
  obtain ⟨sw, rfl⟩ := s
  rw [MoritaLines.basisVec_mk, MoritaLines.basisVec_mk, ML.line_right]
  simp

omit ML in
/-- **At the twist inverse to its top label a node is left linear** (Lemma 13.19: the value of a node is twisted on the
left by its top label, `term_twistedLeft`, and the slot action moves the left multiplications). -/
theorem unitOf_leftLin_inv {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (x : R.Reg → L.K) :
    (R.unitOf laws e ℓ * (R.slotAction (R.topLabel e ℓ)⁻¹ ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        (R.unitOf laws e ℓ * (R.slotAction (R.topLabel e ℓ)⁻¹ ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) := by
  have h1 := R.slotAction_leftMul_kron (Y := WordIdx R.letterDim u) laws (R.topLabel e ℓ)⁻¹ x
  have h2 := R.term_twistedLeft laws e ℓ (R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ x)
  rw [R.slotAction_mulVec_inv laws] at h2
  calc R.unitOf laws e ℓ * (R.slotAction (R.topLabel e ℓ)⁻¹ ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))
        = R.unitOf laws e ℓ * ((leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ x) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
            (R.slotAction (R.topLabel e ℓ)⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) := by
          rw [Matrix.mul_assoc, h1]
      _ = (R.unitOf laws e ℓ * (leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ x) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *
            (R.slotAction (R.topLabel e ℓ)⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
          rw [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_assoc]

/-- **At the twist inverse to its top label a row keeps the left block and the left index.** -/
theorem trow_inv_leftProj {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (p : M.BasisIdx u) (r : M.BasisIdx v)
    (hne : ML.trow e ℓ (R.topLabel e ℓ)⁻¹ p r ≠ 0) :
    ∃ h : p.2.1 = r.2.1, (h ▸ p.2.2.2.2.1) = r.2.2.2.2.1 := by
  obtain ⟨s, b, c, ι, j, k⟩ := p
  obtain ⟨s', b', c', ι', j', k'⟩ := r
  unfold trow basisRow at hne
  rw [← ML.basisVec_leftUnit b j j s c ι k, Matrix.mulVec_mulVec, unitOf_leftLin_inv, ← Matrix.mulVec_mulVec,
    ML.basisCoef_leftUnit] at hne
  by_cases hb : b = b'
  · subst hb
    by_cases hj : j = j'
    · exact ⟨rfl, hj⟩
    · simp [hj] at hne
  · simp [hb] at hne

/-- **At the twist inverse to its top label a row does not depend on the left index.** -/
theorem trow_inv_left_indep {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (s : SelOver R u) (s' : SelOver R v) (b c c' : Fin M.blocks)
    (ι : M.MIdx s.1 b c) (ι' : M.MIdx s'.1 b c') (j j₀ : Fin (M.size b)) (k : Fin (M.size c)) (k' : Fin (M.size c')) :
    ML.trow e ℓ (R.topLabel e ℓ)⁻¹ ⟨s, b, c, ι, j₀, k⟩ ⟨s', b, c', ι', j₀, k'⟩ =
      ML.trow e ℓ (R.topLabel e ℓ)⁻¹ ⟨s, b, c, ι, j, k⟩ ⟨s', b, c', ι', j, k'⟩ := by
  unfold trow basisRow
  rw [← ML.basisVec_leftUnit b j₀ j s c ι k, Matrix.mulVec_mulVec, unitOf_leftLin_inv, ← Matrix.mulVec_mulVec,
    ML.basisCoef_leftUnit]
  simp

/-- **At the twist `1` a row does not depend on the right index.** -/
theorem trow_one_right_indep {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (s : SelOver R u) (s' : SelOver R v) (b b' c : Fin M.blocks)
    (ι : M.MIdx s.1 b c) (ι' : M.MIdx s'.1 b' c) (j : Fin (M.size b)) (j' : Fin (M.size b')) (k k₀ : Fin (M.size c)) :
    ML.trow e ℓ 1 ⟨s, b, c, ι, j, k₀⟩ ⟨s', b', c, ι', j', k₀⟩ =
      ML.trow e ℓ 1 ⟨s, b, c, ι, j, k⟩ ⟨s', b', c, ι', j', k⟩ := by
  unfold trow basisRow
  rw [laws.slotAction_one, Matrix.one_kronecker_one, Matrix.mul_one, ← ML.basisVec_rightUnit' c k k₀ s b ι j,
    Matrix.mulVec_mulVec, R.term_rightLin laws e ℓ (M.unit c k k₀), ← Matrix.mulVec_mulVec, ML.basisCoef_rightUnit']
  simp

/-- The pair of basis data of the basis index of a pair. -/
theorem pairOfBasis_basisOfPair {u u' : List (Fin R.letters)} (x : M.BasisPair u u') :
    M.pairOfBasis (M.basisOfPair x) = x :=
  (Equiv.ofBijective (M.basisOfPair (u := u) (u' := u')) M.basisOfPair_bijective).symm_apply_apply x

omit ML in
/-- **The tensor step at the basis index of a pair**: the contraction over the middle index. -/
theorem tensP_pair (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) (X₁ X₂ : M.PRow) (x : M.BasisPair u₁ u₂)
    (o q : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ X₁ X₂ ⟨u₁ ++ u₂, M.basisOfPair x⟩ o q =
      ∑ m : Fin (M.size c₁), X₁ ⟨u₁, M.pairLeft x ⟨0, hsize _⟩⟩ o ⟨c₁, m⟩ *
        X₂ ⟨u₂, M.pairRight x ⟨0, hsize _⟩⟩ ⟨c₁, m⟩ q := by
  have h1 : M.tensP hsize u₁ u₂ c₁ X₁ X₂ ⟨u₁ ++ u₂, M.basisOfPair x⟩ o q =
      (fun y : M.BasisPair u₁ u₂ => ∑ m : Fin (M.size c₁), X₁ ⟨u₁, M.pairLeft y ⟨0, hsize _⟩⟩ o ⟨c₁, m⟩ *
        X₂ ⟨u₂, M.pairRight y ⟨0, hsize _⟩⟩ ⟨c₁, m⟩ q) (M.pairOfBasis (M.basisOfPair x)) := by
    unfold MoritaLines.tensP
    simp only [↓reduceDIte]
  exact h1.trans (congrArg (fun y : M.BasisPair u₁ u₂ => ∑ m : Fin (M.size c₁),
    X₁ ⟨u₁, M.pairLeft y ⟨0, hsize _⟩⟩ o ⟨c₁, m⟩ * X₂ ⟨u₂, M.pairRight y ⟨0, hsize _⟩⟩ ⟨c₁, m⟩ q)
    (pairOfBasis_basisOfPair x))

/-- **The probe row of an identity at the twist `1` on its own line**: at the basis index of the line with the indices
`(j, k)` and the output units `(b, j')`, `(c, k')`, the indicator of `j = j'` and `k = k'`. -/
theorem prow_id_one_line (sl : Σ a : Fin R.letters, Fin (R.readerCount a)) (b c : Fin M.blocks)
    (hb : M.leftOf [sl] c = some b) (j j' : Fin (M.size b)) (k k' : Fin (M.size c)) :
    ML.prow (Expr.id [sl.1]) 1 1 [sl] rfl c ⟨[sl.1], ⟨⟨[sl], rfl⟩, b, c, M.lineIdx [sl] b c hb, j, k⟩⟩
        ⟨b, j'⟩ ⟨c, k'⟩ = if j = j' ∧ k = k' then 1 else 0 := by
  rw [ML.prow_mk]
  simp only [↓reduceIte, hb, ↓reduceDIte, ML.trow_id_one]
  by_cases h : j = j' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (⟨⟨[sl], rfl⟩, b, c, M.lineIdx [sl] b c hb, j, k⟩ : M.BasisIdx [sl.1]) =
        ⟨⟨[sl], rfl⟩, b, c, M.lineIdx [sl] b c hb, j', k'⟩ := by
      intro he
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at he
      exact h he
    simp only [h', h, ↓reduceIte]

omit ML in
/-- A nonzero right diagonal unit on a basis index has the right block and index of the index. -/
theorem rightProj_ne_zero {u : List (Fin R.letters)} {c : Fin M.blocks} {k : Fin (M.size c)} {p : M.BasisIdx u}
    (h : M.rightProj c k p ≠ 0) : ∃ hc : c = p.2.2.1, (hc ▸ k) = p.2.2.2.2.2 := by
  unfold MoritaLines.rightProj at h
  split_ifs at h with h1 h2
  · exact ⟨h1, h2⟩
  · exact absurd rfl h
  · exact absurd rfl h

/-- **A tensor step with the identity of a line on the right** (Lemma 14.37: `L' Q` relabels the left blocks of `Q`
bijectively): the probe row of a node at the twist `1`, contracted with the probe row of the identity of a line at its
column, vanishes exactly when the probe row of the node at the left block of the line does. -/
theorem tensP_idRight_ne_zero_iff {u w : List (Fin R.letters)} (e : Expr R.signature u w)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (sw : SelWord R) (ew : sw.letters = w)
    (sd : Σ a : Fin R.letters, Fin (R.readerCount a)) (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [sd] c = some c₂) :
    M.tensP hsize u [sd.1] c₂ (ML.prow e ℓ 1 sw ew c₂) (ML.prow (Expr.id [sd.1]) 1 1 [sd] rfl c) ≠ 0 ↔
      ML.prow e ℓ 1 sw ew c₂ ≠ 0 := by
  constructor
  · intro hG h0
    rw [h0, M.tensP_zero_left] at hG
    exact hG rfl
  · intro hX hG
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hX
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hp
    obtain ⟨q, hpoq⟩ := Function.ne_iff.mp ho
    obtain ⟨hpu, hq, hb⟩ := ML.prow_ne_zero e ℓ 1 sw ew c₂ p o q hpoq
    obtain ⟨u', p⟩ := p
    change u' = u at hpu
    subst hpu
    obtain ⟨qc, qk⟩ := q
    change qc = c₂ at hq
    subst hq
    obtain ⟨ob, oj⟩ := o
    rw [ML.prow_mk] at hpoq
    simp only [↓reduceIte, hb, ↓reduceDIte] at hpoq
    obtain ⟨s, b, c', ι, j, k⟩ := p
    -- at the twist `1` the input has the right block and index of the output
    rw [ML.trow_one_rightProj e ℓ s b c' ι j k ⟨⟨sw, ew⟩, ob, qc, M.lineIdx sw ob qc hb, oj, qk⟩] at hpoq
    obtain ⟨hcc, hkk⟩ := rightProj_ne_zero (left_ne_zero_of_mul hpoq)
    change c' = qc at hcc
    subst hcc
    change k = qk at hkk
    subst hkk
    have hval := right_ne_zero_of_mul hpoq
    rw [← ML.trow_one_right_indep e ℓ s ⟨sw, ew⟩ b ob c' ι (M.lineIdx sw ob c' hb) j oj k ⟨0, hsize c'⟩] at hval
    apply hval
    have hG' := congrFun (congrFun (congrFun hG ⟨u' ++ [sd.1], M.basisOfPair ⟨s, (⟨[sd], rfl⟩ : SelOver R [sd.1]),
      b, c', c, ι, M.lineIdx [sd] c' c hc₂, j, ⟨0, hsize c⟩⟩⟩) ⟨ob, oj⟩) ⟨c, ⟨0, hsize c⟩⟩
    rw [tensP_pair, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Finset.sum_eq_single ⟨0, hsize c'⟩] at hG'
    · unfold MoritaLines.pairLeft MoritaLines.pairRight at hG'
      rw [ML.prow_id_one_line sd c' c hc₂ ⟨0, hsize c'⟩ ⟨0, hsize c'⟩ ⟨0, hsize c⟩ ⟨0, hsize c⟩] at hG'
      simp only [and_self, ↓reduceIte, mul_one] at hG'
      rw [ML.prow_mk] at hG'
      simpa only [↓reduceIte, hb, ↓reduceDIte] using hG'
    · intro m _ hm
      unfold MoritaLines.pairRight
      rw [ML.prow_id_one_line sd c' c hc₂ ⟨0, hsize c'⟩ m ⟨0, hsize c⟩ ⟨0, hsize c⟩,
        ite_eq_right_iff.mpr (fun h => absurd h.1.symm hm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **A tensor step with the identity of a line on the left** (Lemma 14.37: `P ⊗ L` at the right block `b` has the
multiplicities of `P` at the right block `c`): the probe row of the identity of a line at the twist `1`, contracted
with the probe row of a node at the twist inverse to its top label (the twist at which the node is left linear), is
nonzero exactly when the line has a left block at the left block of the column and the probe row of the node is
nonzero. -/
theorem tensP_idLeft_ne_zero_iff {u w : List (Fin R.letters)} (e : Expr R.signature u w)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (sw : SelWord R) (ew : sw.letters = w)
    (sf : Σ a : Fin R.letters, Fin (R.readerCount a)) (c c₁ : Fin M.blocks) (hc₁ : M.leftOf sw c = some c₁) :
    M.tensP hsize [sf.1] u c₁ (ML.prow (Expr.id [sf.1]) 1 1 [sf] rfl c₁)
        (ML.prow e ℓ (R.topLabel e ℓ)⁻¹ sw ew c) ≠ 0 ↔
      (∃ b, M.leftOf [sf] c₁ = some b) ∧ ML.prow e ℓ (R.topLabel e ℓ)⁻¹ sw ew c ≠ 0 := by
  constructor
  · intro hG
    refine ⟨?_, fun h0 => ?_⟩
    · rcases hb : M.leftOf [sf] c₁ with _ | b
      · rw [ML.prow_eq_zero_of_leftOf (Expr.id [sf.1]) 1 1 [sf] rfl c₁ hb, M.tensP_zero_left] at hG
        exact absurd rfl hG
      · exact ⟨b, rfl⟩
    · rw [h0, M.tensP_zero_right] at hG
      exact hG rfl
  · rintro ⟨⟨b, hb⟩, hX⟩ hG
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hX
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hp
    obtain ⟨q, hpoq⟩ := Function.ne_iff.mp ho
    obtain ⟨hpu, hq, hbo⟩ := ML.prow_ne_zero e ℓ _ sw ew c p o q hpoq
    obtain ⟨u', p⟩ := p
    change u' = u at hpu
    subst hpu
    obtain ⟨qc, qk⟩ := q
    change qc = c at hq
    subst hq
    obtain ⟨ob, oj⟩ := o
    change M.leftOf sw qc = some ob at hbo
    have hob : ob = c₁ := Option.some.inj (hbo.symm.trans hc₁)
    subst hob
    rw [ML.prow_mk] at hpoq
    simp only [↓reduceIte, hbo, ↓reduceDIte] at hpoq
    obtain ⟨s, b₂, c', ι, j, k⟩ := p
    obtain ⟨hb₂, hj⟩ := ML.trow_inv_leftProj e ℓ _ _ hpoq
    change b₂ = ob at hb₂
    subst hb₂
    change j = oj at hj
    subst hj
    rw [← ML.trow_inv_left_indep e ℓ s ⟨sw, ew⟩ b₂ c' qc ι (M.lineIdx sw b₂ qc hbo) j ⟨0, hsize b₂⟩ k qk] at hpoq
    apply hpoq
    have hG' := congrFun (congrFun (congrFun hG ⟨[sf.1] ++ u', M.basisOfPair ⟨(⟨[sf], rfl⟩ : SelOver R [sf.1]), s,
      b, b₂, c', M.lineIdx [sf] b b₂ hb, ι, ⟨0, hsize b⟩, k⟩⟩) ⟨b, ⟨0, hsize b⟩⟩) ⟨qc, qk⟩
    rw [tensP_pair, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Finset.sum_eq_single ⟨0, hsize b₂⟩] at hG'
    · unfold MoritaLines.pairLeft MoritaLines.pairRight at hG'
      rw [ML.prow_id_one_line sf b b₂ hb ⟨0, hsize b⟩ ⟨0, hsize b⟩ ⟨0, hsize b₂⟩ ⟨0, hsize b₂⟩] at hG'
      simp only [and_self, ↓reduceIte, one_mul] at hG'
      rw [ML.prow_mk] at hG'
      simpa only [↓reduceIte, hbo, ↓reduceDIte, Pi.zero_apply] using hG'
    · intro m _ hm
      unfold MoritaLines.pairLeft
      rw [ML.prow_id_one_line sf b b₂ hb ⟨0, hsize b⟩ ⟨0, hsize b⟩ ⟨0, hsize b₂⟩ m,
        ite_eq_right_iff.mpr (fun h => absurd h.2.symm hm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **The outer identities of one letter of a word subdivision** (Lemma 14.37: `T_c` is the column `t_b` tensored with a
nonzero map): the probe row of `I_(L') ⊗ X ⊗ I_(Lᵛ)` at the twist `1` and the output word of lines `[sf] ++ svX ++
[sd]` at the column `c` is nonzero exactly when the dual line has a left block `c₂` at `c`, the word `svX` a left block
`c₁` at `c₂`, the far line a left block at `c₁`, and the probe row of `X` at `c₂` is nonzero. The probe row does not
depend on the twist (`prow_ne_zero_twist_iff`); read at the twist inverse to the top label of `X ⊗ I`, the far identity
is at the twist `1` and the rest is left linear (`tensP_idLeft_ne_zero_iff`); the rest at the twist `1` has the dual
identity at the twist `1` (`tensP_idRight_ne_zero_iff`). -/
theorem prow_outer_ne_zero_iff {uX wX : List (Fin R.letters)} (X : Expr R.signature uX wX)
    (sf sd : Σ a : Fin R.letters, Fin (R.readerCount a))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))) ℓ)
    (svX : SelWord R) (evX : svX.letters = wX) (hlX : ∀ s ∈ svX, M.isLine s.1) (hf : M.isLine sf.1)
    (hd : M.isLine sd.1) (ev : SelWord.letters ([sf] ++ (svX ++ [sd])) = [sf.1] ++ (wX ++ [sd.1]))
    (c : Fin M.blocks) :
    ML.prow (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))) ℓ 1 ([sf] ++ (svX ++ [sd])) ev c ≠ 0 ↔
      ∃ c₂ c₁ b, M.leftOf [sd] c = some c₂ ∧ M.leftOf svX c₂ = some c₁ ∧ M.leftOf [sf] c₁ = some b ∧
        ML.prow X ℓ.2.2.2.1 1 svX evX c₂ ≠ 0 := by
  have hlf : ∀ s ∈ ([sf] : SelWord R), M.isLine s.1 := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs]
    exact hf
  have hld : ∀ s ∈ ([sd] : SelWord R), M.isLine s.1 := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs]
    exact hd
  have hl₂ : ∀ s ∈ svX ++ [sd], M.isLine s.1 := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hlX s hs
    · exact hld s hs
  have hl : ∀ s ∈ [sf] ++ (svX ++ [sd]), M.isLine s.1 := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hlf s hs
    · exact hl₂ s hs
  have ev₂ : SelWord.letters (svX ++ [sd]) = wX ++ [sd.1] := by
    rw [SelWord.letters_append, evX]
    rfl
  have hid1 : ℓ.2.1 = 1 := hc.1
  have hidd : ℓ.2.2.2.2 = 1 := hc.2.1.2.1
  rw [ML.prow_ne_zero_twist_iff _ ℓ 1 (R.topLabel (Expr.tensor X (Expr.id [sd.1])) ℓ.2.2)⁻¹ _ ev hl c]
  rcases hc₁ : M.leftOf (svX ++ [sd]) c with _ | c₁
  · -- no left block at the column: both sides vanish
    have h0 : M.leftOf ([sf] ++ (svX ++ [sd])) c = none := by
      rw [MoritaLines.leftOf_append, hc₁]
      rfl
    rw [ML.prow_eq_zero_of_leftOf _ ℓ _ _ ev c h0]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro c₂ c₁ b h₂ h₁ _ _
    rw [MoritaLines.leftOf_append, h₂] at hc₁
    simp [h₁] at hc₁
  · rw [ML.prow_tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1])) ℓ hc _ [sf] (svX ++ [sd]) rfl ev₂ hlf hl₂ ev
      c c₁ hc₁, mul_inv_cancel, hid1, ML.tensP_idLeft_ne_zero_iff _ ℓ.2.2 (svX ++ [sd]) ev₂ sf c c₁ hc₁,
      ML.prow_ne_zero_twist_iff _ ℓ.2.2 _ 1 _ ev₂ hl₂ c]
    rw [MoritaLines.leftOf_append] at hc₁
    rcases hc₂ : M.leftOf [sd] c with _ | c₂
    · rw [hc₂] at hc₁
      exact absurd hc₁ (by simp)
    · rw [hc₂] at hc₁
      change M.leftOf svX c₂ = some c₁ at hc₁
      rw [ML.prow_tensor X (Expr.id [sd.1]) ℓ.2.2 hc.2.1 1 svX [sd] evX rfl hlX hld ev₂ c c₂ hc₂]
      rw [show R.topLabel (Expr.id [sd.1]) ℓ.2.2.2.2 = 1 from hidd, one_mul, hidd,
        ML.tensP_idRight_ne_zero_iff X ℓ.2.2.2.1 svX evX sd c c₂ hc₂]
      constructor
      · rintro ⟨⟨b, hb⟩, hX⟩
        exact ⟨c₂, c₁, b, rfl, hc₁, hb, hX⟩
      · rintro ⟨c₂', c₁', b, h₂, h₁, hb, hX⟩
        obtain rfl : c₂ = c₂' := Option.some.inj h₂
        obtain rfl : c₁' = c₁ := Option.some.inj (h₁.symm.trans hc₁)
        exact ⟨⟨b, hb⟩, hX⟩

/-- **The probe row of an identity at a twist reads the selected word moved back by the twist** (Lemma 13.27: `α_t`
carries the readers of a selected word to those of the moved word). -/
theorem prow_id_support (sl : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks)
    (p : M.BasisIdx [sl.1]) (o q : M.UnitIdx) (hne : ML.prow (Expr.id [sl.1]) 1 t [sl] rfl c ⟨[sl.1], p⟩ o q ≠ 0) :
    SelWord.move t p.1.1 = [sl] := by
  rw [ML.prow_mk] at hne
  split_ifs at hne with hq hb
  · have hpm : R.movePos t [sl.1] (R.posOf p.1.1) = R.posOf (SelWord.move t p.1.1) := by
      rw [posOf_move, p.1.2]
    unfold trow basisRow at hne
    rw [R.unitOf_id laws [sl.1] 1 rfl, Matrix.one_mul, ← ML.selAt_basisVec p, Matrix.mulVec_mulVec,
      R.selAt_slotAction laws t [sl.1] (R.posOf p.1.1), hpm, ← Matrix.mulVec_mulVec] at hne
    have key := ML.basisCoef_selAt
      (⟨SelWord.move t p.1.1, by rw [SelWord.letters_move]; exact p.1.2⟩ : SelOver R [sl.1])
      (⟨⟨[sl], rfl⟩, o.1, q.1, M.lineIdx [sl] o.1 q.1 hb, o.2, q.2⟩ : M.BasisIdx [sl.1])
      ((R.slotAction t ⊗ₖ (1 : Matrix (WordIdx R.letterDim [sl.1]) (WordIdx R.letterDim [sl.1]) L.K)) *ᵥ
        M.basisVec hsize p)
    rw [key] at hne
    split_ifs at hne with he
    · exact (congrArg Subtype.val he).symm
    · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne

omit ML in
/-- **A nonzero summand of a tensor step** at a basis index of the concatenation: the probe rows of the two factors at
the basis data of the pair of the index. -/
theorem tensP_ne_zero_pair {u₁ u₂ : List (Fin R.letters)} (c₁ : Fin M.blocks) (X₁ X₂ : M.PRow)
    (r : M.BasisIdx (u₁ ++ u₂)) (o q : M.UnitIdx) (hne : M.tensP hsize u₁ u₂ c₁ X₁ X₂ ⟨u₁ ++ u₂, r⟩ o q ≠ 0) :
    ∃ m, X₁ ⟨u₁, M.pairLeft (M.pairOfBasis r) ⟨0, hsize _⟩⟩ o ⟨c₁, m⟩ ≠ 0 ∧
      X₂ ⟨u₂, M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩⟩ ⟨c₁, m⟩ q ≠ 0 := by
  rw [← M.basisOfPair_pairOfBasis r, tensP_pair] at hne
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨m, left_ne_zero_of_mul hm, right_ne_zero_of_mul hm⟩

/-- **The outer identities read the far letter at the slot moved back by the top label of the rest and the dual letter
at its own slot** (Lemma 14.37, the selected lines of `L'` and `Lᵛ`): a nonzero entry of the probe row of
`I_(L') ⊗ X ⊗ I_(Lᵛ)` at the twist `1` sits at a selected word with the far letter first, read at the slot of `sf` moved
by the inverse of the top label of `X ⊗ I_(Lᵛ)`, and the dual letter last, read at the slot of `sd`. -/
theorem prow_outer_support {uX wX : List (Fin R.letters)} (X : Expr R.signature uX wX)
    (sf sd : Σ a : Fin R.letters, Fin (R.readerCount a))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))) ℓ)
    (svX : SelWord R) (evX : svX.letters = wX) (hlX : ∀ s ∈ svX, M.isLine s.1) (hf : M.isLine sf.1)
    (hd : M.isLine sd.1) (ev : SelWord.letters ([sf] ++ (svX ++ [sd])) = [sf.1] ++ (wX ++ [sd.1]))
    (c : Fin M.blocks) (r : M.BasisIdx ([sf.1] ++ (uX ++ [sd.1]))) (o q : M.UnitIdx)
    (hne : ML.prow (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))) ℓ 1 ([sf] ++ (svX ++ [sd])) ev c
      ⟨[sf.1] ++ (uX ++ [sd.1]), r⟩ o q ≠ 0) :
    ∃ σ : SelWord R,
      r.1.1 = SelWord.move (R.topLabel (Expr.tensor X (Expr.id [sd.1])) ℓ.2.2)⁻¹ [sf] ++ (σ ++ [sd]) := by
  have hlf : ∀ s ∈ ([sf] : SelWord R), M.isLine s.1 := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs]
    exact hf
  have hld : ∀ s ∈ ([sd] : SelWord R), M.isLine s.1 := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs]
    exact hd
  have hl₂ : ∀ s ∈ svX ++ [sd], M.isLine s.1 := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hlX s hs
    · exact hld s hs
  have ev₂ : SelWord.letters (svX ++ [sd]) = wX ++ [sd.1] := by
    rw [SelWord.letters_append, evX]
    rfl
  have hid1 : ℓ.2.1 = 1 := hc.1
  have hidd : ℓ.2.2.2.2 = 1 := hc.2.1.2.1
  rcases hc₁ : M.leftOf (svX ++ [sd]) c with _ | c₁
  · have h0 : M.leftOf ([sf] ++ (svX ++ [sd])) c = none := by
      rw [MoritaLines.leftOf_append, hc₁]
      rfl
    rw [ML.prow_eq_zero_of_leftOf _ ℓ _ _ ev c h0] at hne
    exact absurd rfl hne
  rw [ML.prow_tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1])) ℓ hc _ [sf] (svX ++ [sd]) rfl ev₂ hlf hl₂ ev
    c c₁ hc₁, hid1] at hne
  obtain ⟨m, h₁, h₂⟩ := tensP_ne_zero_pair c₁ _ _ r o q hne
  -- the far letter
  have hmf := ML.prow_id_support sf _ c₁ _ o ⟨c₁, m⟩ h₁
  unfold MoritaLines.pairLeft at hmf
  have hfar : (M.pairOfBasis r).1.1 =
      SelWord.move (R.topLabel (Expr.tensor X (Expr.id [sd.1])) ℓ.2.2)⁻¹ [sf] := by
    rw [← hmf, ← SelWord.move_mul, mul_one, inv_mul_cancel, SelWord.move_one]
  -- the dual letter
  rw [MoritaLines.leftOf_append] at hc₁
  rcases hc₂ : M.leftOf [sd] c with _ | c₂
  · rw [hc₂] at hc₁
    exact absurd hc₁ (by simp)
  rw [ML.prow_tensor X (Expr.id [sd.1]) ℓ.2.2 hc.2.1 1 svX [sd] evX rfl hlX hld ev₂ c c₂ hc₂] at h₂
  obtain ⟨m', -, h₃⟩ := tensP_ne_zero_pair c₂ _ _ _ _ q h₂
  rw [hidd] at h₃
  have hmd := ML.prow_id_support sd 1 c _ ⟨c₂, m'⟩ q h₃
  rw [SelWord.move_one] at hmd
  unfold MoritaLines.pairRight at hmd
  refine ⟨(M.pairOfBasis (M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩)).1.1, ?_⟩
  have hr1 : r.1.1 = (M.pairOfBasis r).1.1 ++ (M.pairOfBasis r).2.1.1 :=
    (congrArg (fun p : M.BasisIdx ([sf.1] ++ (uX ++ [sd.1])) => p.1.1) (M.basisOfPair_pairOfBasis r)).symm
  have hr2 : (M.pairOfBasis r).2.1.1 = (M.pairOfBasis (M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩)).1.1 ++
      (M.pairOfBasis (M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩)).2.1.1 :=
    (congrArg (fun p : M.BasisIdx (uX ++ [sd.1]) => p.1.1)
      (M.basisOfPair_pairOfBasis (M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩))).symm
  rw [hr1]
  exact congrArg₂ (· ++ ·) hfar (hr2.trans (congrArg (_ ++ ·) hmd))

/-- **One letter of a word subdivision** (Lemma 14.37: `T_c` is a unitary image of the column `t_b` tensored with a
nonzero map, and the update is linear on the whole column, so no nonzero row cancels): the probe row of the gate of a
letter followed by `I_(L') ⊗ X ⊗ I_(Lᵛ)` is nonzero exactly on the diagonal `diag` and when the row of `X` at the forced
block is nonzero, the left blocks of the dual line, of the output of `X` and of the far line following each other.
The gate enters through two facts on the rows supported on its selected far and dual slots: off the diagonal it kills
them (`hkill`), on the diagonal it kills none of them but zero (`hinj`), the range condition of Lemma 14.37. -/
theorem prow_letter_ne_zero_iff {P uX wX : List (Fin R.letters)} (sf sd : Σ a : Fin R.letters, Fin (R.readerCount a))
    (gate : Expr R.signature P ([sf.1] ++ (uX ++ [sd.1]))) (X : Expr R.signature uX wX)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp gate (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1])))))
    (hc : R.ConsistentNode laws (Expr.comp gate (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1])))) ℓ)
    (h : R.Perms) (svX : SelWord R) (evX : svX.letters = wX) (hlX : ∀ s ∈ svX, M.isLine s.1) (hf : M.isLine sf.1)
    (hd : M.isLine sd.1) (ev : SelWord.letters ([sf] ++ (svX ++ [sd])) = [sf.1] ++ (wX ++ [sd.1]))
    (c : Fin M.blocks) (diag : Prop)
    (hkill : ¬ diag → ∀ G : M.PRow, (∀ r o q, G ⟨[sf.1] ++ (uX ++ [sd.1]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
      r.1.1 = SelWord.move (R.topLabel (Expr.tensor X (Expr.id [sd.1])) ℓ.2.2.2.2)⁻¹ [sf] ++ (σ ++ [sd])) →
        M.compP ([sf.1] ++ (uX ++ [sd.1])) (ML.lmat gate ℓ.2.1 h) G = 0)
    (hinj : diag → ∀ G : M.PRow, (∀ r o q, G ⟨[sf.1] ++ (uX ++ [sd.1]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
      r.1.1 = SelWord.move (R.topLabel (Expr.tensor X (Expr.id [sd.1])) ℓ.2.2.2.2)⁻¹ [sf] ++ (σ ++ [sd])) →
        M.compP ([sf.1] ++ (uX ++ [sd.1])) (ML.lmat gate ℓ.2.1 h) G = 0 →
          ∀ r o q, G ⟨[sf.1] ++ (uX ++ [sd.1]), r⟩ o q = 0) :
    ML.prow (Expr.comp gate (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1])))) ℓ h
        ([sf] ++ (svX ++ [sd])) ev c ≠ 0 ↔
      diag ∧ ∃ c₂ c₁ b, M.leftOf [sd] c = some c₂ ∧ M.leftOf svX c₂ = some c₁ ∧ M.leftOf [sf] c₁ = some b ∧
        ML.prow X ℓ.2.2.2.2.2.1 1 svX evX c₂ ≠ 0 := by
  rw [ML.prow_comp gate _ ℓ hc h _ ev c]
  have hsupp := ML.prow_outer_support X sf sd ℓ.2.2 hc.2.1 svX evX hlX hf hd ev c
  have hG := ML.prow_outer_ne_zero_iff X sf sd ℓ.2.2 hc.2.1 svX evX hlX hf hd ev c
  constructor
  · intro hne
    have hGne : ML.prow (Expr.tensor (Expr.id [sf.1]) (Expr.tensor X (Expr.id [sd.1]))) ℓ.2.2 1
        ([sf] ++ (svX ++ [sd])) ev c ≠ 0 := fun h0 => hne (by rw [h0, M.compProgram_zero_right])
    by_cases hdg : diag
    · exact ⟨hdg, hG.mp hGne⟩
    · exact absurd (hkill hdg _ hsupp) hne
  · rintro ⟨hdg, hch⟩ h0
    apply hG.mpr hch
    funext p o q
    obtain ⟨w, p⟩ := p
    by_cases hw : w = [sf.1] ++ (uX ++ [sd.1])
    · subst hw
      exact hinj hdg _ hsupp h0 p o q
    · exact ML.prow_other _ ℓ.2.2 1 _ ev c ⟨w, p⟩ hw o q

end MultLines

/-! ## The nested word subdivision -/

section Nest

variable {laws : R.Laws} {M : MoritaLines R laws}

/-- **The forced block of a word subdivision** at an output column: the left blocks of the dual selections, from the
outside in. -/
def forcedBlock (M : MoritaLines R laws) : List (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin M.blocks →
    Option (Fin M.blocks)
  | [], c => some c
  | d :: ds, c => (M.leftOf [d] c).bind (forcedBlock M ds)

variable {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {α π : Type}
  (far dualL : α → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))

/-- **Lemma 14.37 on the nested word subdivision**: the probe row of `nestStrip W Q C` at an output column `c` is
nonzero exactly when the readings of the far and dual letters agree on every letter (`diagL`) and the probe row of the
child at the forced block of `c` is nonzero, when the gates have the top label `1`, the far and dual letters are lines,
the far lines are total, and the gates satisfy the range condition on the diagonal and kill the rows off it (`hB`, the
rows read at the far slot moved back by the top label `tC` of the child). -/
theorem prow_nestStrip_ne_zero_iff
    (htop : ∀ a Q (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓg →
      R.topLabel (gate a Q) ℓg = 1)
    (hfar : ∀ a, M.isLine (far a)) (hdual : ∀ a, M.isLine (dualL a))
    (hftot : ∀ a (i : Fin (R.readerCount (far a))) (c₁ : Fin M.blocks), ∃ b, M.leftOf [⟨far a, i⟩] c₁ = some b)
    {Y : List (Fin R.letters)} (sC : SelWord R) (eC : sC.letters = Y) (hlC : ∀ s ∈ sC, M.isLine s.1) (tC : R.Perms)
    (diagL : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)) → Prop)
    (hB : ∀ (a : α) (Q : π) (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓg →
      ∀ (h : R.Perms) (fi : Fin (R.readerCount (far a))) (di : Fin (R.readerCount (dualL a))),
      (diagL ⟨far a, fi⟩ ⟨dualL a, di⟩ → ∀ G : M.PRow,
        (∀ r o q, G ⟨[far a] ++ (portW (nextPort a Q) ++ [dualL a]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = SelWord.move tC⁻¹ [⟨far a, fi⟩] ++ (σ ++ [⟨dualL a, di⟩])) →
        M.compP ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) (ML.lmat (gate a Q) ℓg h) G = 0 →
          ∀ r o q, G ⟨[far a] ++ (portW (nextPort a Q) ++ [dualL a]), r⟩ o q = 0) ∧
      (¬ diagL ⟨far a, fi⟩ ⟨dualL a, di⟩ → ∀ G : M.PRow,
        (∀ r o q, G ⟨[far a] ++ (portW (nextPort a Q) ++ [dualL a]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = SelWord.move tC⁻¹ [⟨far a, fi⟩] ++ (σ ++ [⟨dualL a, di⟩])) →
        M.compP ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) (ML.lmat (gate a Q) ℓg h) G = 0)) :
    ∀ (W : List α) (Q : π) (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C), R.topLabel C ℓC = tC →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C)),
      R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) ℓ →
      nestCLab far dualL nextPort gate W Q C ℓ = ℓC →
      ∀ (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (hfs : fs.map Sigma.fst = W.map far)
        (hds : ds.map Sigma.fst = W.map dualL) (h : R.Perms) (c : Fin M.blocks),
      ML.prow (nestStrip far dualL nextPort gate W Q C) ℓ h (stripSel fs ds sC)
          (letters_stripSel far dualL nextPort W Q fs ds sC Y hfs hds eC) c ≠ 0 ↔
        (∀ x ∈ List.zip fs ds, diagL x.1 x.2) ∧ ∃ b, forcedBlock M ds c = some b ∧ ML.prow C ℓC 1 sC eC b ≠ 0
  | [], Q, C, ℓC, _, ℓ, _, hℓ, [], [], _, _, h, c => by
      rw [ML.prow_ne_zero_twist_iff _ ℓ h 1 (stripSel [] [] sC) _ hlC c]
      constructor
      · intro hX
        refine ⟨fun x hx => absurd hx (by simp), c, rfl, ?_⟩
        rw [← hℓ]
        exact hX
      · rintro ⟨-, b, hb, hX⟩
        obtain rfl : c = b := Option.some.inj hb
        rw [← hℓ] at hX
        exact hX
  | [], _, _, _, _, _, _, _, _ :: _, _, hfs, _, _, _ => by simp at hfs
  | [], _, _, _, _, _, _, _, [], _ :: _, _, hds, _, _ => by simp at hds
  | _ :: _, _, _, _, _, _, _, _, [], _, hfs, _, _, _ => by simp at hfs
  | _ :: _, _, _, _, _, _, _, _, _ :: _, [], _, hds, _, _ => by simp at hds
  | a :: W, Q, C, ℓC, htC, ℓ, hc, hℓ, f :: fs, d :: ds, hfs, hds, h, c => by
      obtain ⟨fa, fi⟩ := f
      obtain ⟨da, di⟩ := d
      have hfs₀ := hfs
      have hds₀ := hds
      simp only [List.map_cons, List.cons.injEq] at hfs₀ hds₀
      obtain ⟨hfa, hfs'⟩ := hfs₀
      obtain ⟨hda, hds'⟩ := hds₀
      change fa = far a at hfa
      change da = dualL a at hda
      subst hfa hda
      have hcN : R.ConsistentNode laws (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 :=
        hc.2.1.2.1.1
      have hℓN : nestCLab far dualL nextPort gate W (nextPort a Q) C ℓ.2.2.2.2.2.1 = ℓC := hℓ
      have hsN : SelWord.letters (stripSel fs ds sC) = stripOut far dualL nextPort W (nextPort a Q) Y :=
        letters_stripSel far dualL nextPort W (nextPort a Q) fs ds sC Y hfs' hds' eC
      have hlN : ∀ s ∈ stripSel fs ds sC, M.isLine s.1 :=
        isLine_stripSel far dualL hfar hdual W fs ds sC hfs' hds' hlC
      -- the top label of the rest is that of the child
      have htN : R.topLabel (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C) (Expr.id [dualL a]))
          ℓ.2.2.2.2 = tC := by
        have e2 : ℓ.2.2.2.2.1 = R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 *
            ℓ.2.2.2.2.2.2 := hc.2.1.2.1.2.2
        have e4 : ℓ.2.2.2.2.2.2 = 1 := hc.2.1.2.1.2.1
        change ℓ.2.2.2.2.1 = _
        rw [e2, e4, mul_one, topLabel_nestStrip far dualL nextPort gate htop W (nextPort a Q) C _ hcN, hℓN]
        exact htC
      have hstep := ML.prow_letter_ne_zero_iff ⟨far a, fi⟩ ⟨dualL a, di⟩ (gate a Q)
        (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ hc h (stripSel fs ds sC) hsN hlN (hfar a) (hdual a)
        (letters_stripSel far dualL nextPort (a :: W) Q _ _ sC Y hfs hds eC) c (diagL ⟨far a, fi⟩ ⟨dualL a, di⟩)
        (fun hn G hG => (hB a Q ℓ.2.1 hc.1 h fi di).2 hn G (by rw [htN] at hG; exact hG))
        (fun hy G hG => (hB a Q ℓ.2.1 hc.1 h fi di).1 hy G (by rw [htN] at hG; exact hG))
      change ML.prow (Expr.comp (gate a Q) (Expr.tensor (Expr.id [far a])
        (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C) (Expr.id [dualL a])))) ℓ h
        ([⟨far a, fi⟩] ++ (stripSel fs ds sC ++ [⟨dualL a, di⟩])) _ c ≠ 0 ↔ _
      rw [hstep]
      have IH := fun c₂ => prow_nestStrip_ne_zero_iff htop hfar hdual hftot sC eC hlC tC diagL hB W (nextPort a Q) C
        ℓC htC ℓ.2.2.2.2.2.1 hcN hℓN fs ds hfs' hds' 1 c₂
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, forcedBlock]
      constructor
      · rintro ⟨hdg, c₂, c₁, b, h₂, -, -, hX⟩
        obtain ⟨hall, b', hb', hC⟩ := (IH c₂).mp hX
        exact ⟨⟨hdg, hall⟩, b', by rw [h₂]; exact hb', hC⟩
      · rintro ⟨⟨hdg, hall⟩, b', hb', hC⟩
        rcases h₂ : M.leftOf [⟨dualL a, di⟩] c with _ | c₂
        · rw [h₂] at hb'
          exact absurd hb' (by simp)
        · rw [h₂, Option.bind_some] at hb'
          have hX := (IH c₂).mpr ⟨hall, b', hb', hC⟩
          rcases h₁ : M.leftOf (stripSel fs ds sC) c₂ with _ | c₁
          · exact absurd (ML.prow_eq_zero_of_leftOf _ _ 1 _ hsN c₂ h₁) hX
          · obtain ⟨b, hb⟩ := hftot a fi c₁
            exact ⟨hdg, c₂, c₁, b, rfl, h₁, hb, hX⟩

end Nest

end SymPlGH.Evaluation.Odd.Record
