module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRelations
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImpl
public import SymPlGH.Algebra.Super.Sign

/-!
# The sign of a source on the slots of its output

See Lemma 17.20. A source
carries the units of its input to the images of the units of its output under a super anti-isomorphism, with the sign
`(-1)^(π_p (π_p + π_q))` of the supertranspose and the parity operator to the power `π_p + π_q`. On the slots of the
output, where a unit moves an index of a live coordinate (`IdxShift.op`) and the grading `g` changes by the parities of
the old and the new index, a diagonal sign `(-1)^α` whose exponent changes by the product of the parity change with
`g`, the old parity, one and the degree of the implementer (`IdxShift.op_mul_sign`) turns this law into the plain
intertwining (`IdxShift.twist_comm`): the block of the source times the sign commutes with the units through the
implementer, as a block of an even source does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

namespace IdxShift

variable {O I Blk : Type} {B : ℕ} [Fintype O] [DecidableEq O] [DecidableEq Blk]

/-- The diagonal sign of an exponent on the coordinates. -/
abbrev signDiag (α : O → ZMod 2) : Matrix O O ℂ := diagonal fun o => sgn (α o)

/-- A sign diagonal squares to the identity. -/
theorem signDiag_mul_self (α : O → ZMod 2) : signDiag α * signDiag α = 1 := by
  rw [signDiag, diagonal_mul_diagonal]
  simp only [sgn_mul_self]
  exact diagonal_one

variable (S : IdxShift O Blk B) (π : Fin B → ZMod 2) (g α : O → ZMod 2) (w : ZMod 2)

/-- **A unit of a slot past the diagonal sign**: when the exponent changes along the moves of the index by the parity
change times `g`, the old parity, one and `w`, the sign moves past the unit as the parity operator to the power of the
parity change, times a scalar. -/
theorem op_mul_sign
    (hα : ∀ o r, S.live o = true → α (S.set o r) = α o + (π r + π (S.idx o)) * (g o + π (S.idx o) + 1 + w))
    (j : Blk) (r s : Fin B) :
    S.op j r s * signDiag α =
      sgn ((π r + π s) * (π s + 1 + w)) • (signDiag α * S.op j r s * signDiag (fun o => (π r + π s) * g o)) := by
  ext o' o
  simp only [signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, op]
  simp only [Matrix.of_apply]
  split_ifs with h
  · obtain ⟨hl, -, hs, rfl⟩ := h
    rw [hα o r hl, hs]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have key : α o = (π r + π s) * (π s + 1 + w) + (α o + (π r + π s) * (g o + π s + 1 + w)) +
        (π r + π s) * g o := by
      calc α o = α o + ((π r + π s) * (π s + 1 + w) + (π r + π s) * (π s + 1 + w)) +
            ((π r + π s) * g o + (π r + π s) * g o) := by rw [h2, h2, add_zero, add_zero]
        _ = _ := by ring
    rw [one_mul, mul_one]
    conv_lhs => rw [key]
    rw [sgn_add, sgn_add]
    ring
  · simp


/-- **A unit through a homogeneous implementer past the diagonal sign**: when the implementer moves the parities of
the indices by its degree `w`, the scalar of the move is the sign of the supertranspose. -/
theorem conj_mul_sign
    (hα : ∀ o r, S.live o = true → α (S.set o r) = α o + (π r + π (S.idx o)) * (g o + π (S.idx o) + 1 + w))
    (J : UnitImpl Blk B) (hW : ∀ i r p, J.W i r p ≠ 0 → π r = π p + w)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π s = π q + w) (i : Blk) (p q : Fin B) :
    J.conj S.op i p q * signDiag α =
      sgn (π p * (π p + π q)) • (signDiag α * J.conj S.op i p q * signDiag (fun o => (π p + π q) * g o)) := by
  unfold UnitImpl.conj
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : J.W i r p * J.Wi i q s = 0
  · rw [h, zero_smul, zero_smul, smul_zero]
  · have hr := hW i r p (left_ne_zero_of_mul h)
    have hs := hWi i q s (right_ne_zero_of_mul h)
    have hδ : π r + π s = π p + π q := by
      rw [hr, hs]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      calc π p + w + (π q + w) = π p + π q + (w + w) := by ring
        _ = π p + π q := by rw [h2, add_zero]
    have hc : (π r + π s) * (π s + 1 + w) = π p * (π p + π q) := by
      rw [hδ, hs]
      have h3 : ∀ x y z : ZMod 2, (x + y) * (y + z + 1 + z) = x * (x + y) := by decide
      exact h3 _ _ _
    rw [op_mul_sign S π g α w hα, hc, hδ, smul_comm]

/-- **The block of a source times the diagonal sign commutes with the units through the implementer**: from the law
of the source with the sign of the supertranspose and the power of the parity operator, the twisted block carries the
units of the slot of its output, through the implementer, to the units of the slot `S'` of its input with the indices
exchanged. -/
theorem twist_comm
    (hα : ∀ o r, S.live o = true → α (S.set o r) = α o + (π r + π (S.idx o)) * (g o + π (S.idx o) + 1 + w))
    (J : UnitImpl Blk B) (hW : ∀ i r p, J.W i r p ≠ 0 → π r = π p + w)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π s = π q + w) [Fintype I] [DecidableEq I] (S' : IdxShift I Blk B)
    (K : Matrix O I ℂ)
    (i : Blk) (p q : Fin B)
    (hS : J.conj S.op i p q * signDiag (fun o => (π p + π q) * g o) * K =
      sgn (π p * (π p + π q)) • (K * S'.op i q p)) :
    J.conj S.op i p q * (signDiag α * K) = (signDiag α * K) * S'.op i q p := by
  rw [← Matrix.mul_assoc, conj_mul_sign S π g α w hα J hW hWi i p q, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (J.conj S.op i p q), hS, Matrix.mul_smul, smul_smul, ← sgn_add]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [h2, sgn_zero, one_smul, Matrix.mul_assoc]



/-- `u + w + w = u` in `ZMod 2`. -/
theorem add_add_self_zmod2 (u w : ZMod 2) : u + w + w = u := by
  revert u w
  decide

/-- The signed diagonal units of a block read the sign of the index of a live coordinate of the block. -/
theorem diag_sign_mul_apply (S : IdxShift O Blk B) (π : Fin B → ZMod 2) (j : Blk) {I' : Type} (K : Matrix O I' ℂ)
    (o : O) (x : I') :
    ((∑ r, sgn (π r) • S.op j r r) * K) o x =
      if S.live o = true ∧ S.blk o = j then sgn (π (S.idx o)) * K o x else 0 := by
  rw [Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, op_mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (S.idx o)]
    · simp only [h.1, h.2, and_self, ite_true, S.set_idx]
    · intro r _ hr
      split_ifs with h'
      · exact absurd h'.2.2.symm hr
      · rw [mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun r _ => ?_
    have : ¬ (S.live o = true ∧ S.blk o = j ∧ S.idx o = r) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp only [this, ite_false, mul_zero]

/-- The sign map on `ZMod 2` is injective. -/
theorem sgn_injective {u v : ZMod 2} (h : sgn u = sgn v) : u = v := by
  have h3 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h3 u with rfl | rfl <;> rcases h3 v with rfl | rfl
  · rfl
  · exact absurd h (by norm_num [sgn_zero, sgn_one])
  · exact absurd h (by norm_num [sgn_zero, sgn_one])
  · rfl

/-- Signs are nonzero. -/
theorem sgn_ne_zero (u : ZMod 2) : sgn u ≠ 0 := by
  unfold sgn
  split_ifs <;> norm_num

section Exponent

variable (SR SC : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (m : O → ZMod 2) (wR wC : ZMod 2)

/-- **The exponent of the sign of a source on its output** (Lemma 17.20, the cross terms of the sign of the edge): the
product of the parities of the two indices, each at its block, the multiplicity degree times their sum, and the linear
terms of the two implementers. -/
def edgeExp (o : O) : ZMod 2 :=
  π (SR.blk o) (SR.idx o) * π (SC.blk o) (SC.idx o) + m o * (π (SR.blk o) (SR.idx o) + π (SC.blk o) (SC.idx o)) +
    (1 + wR) * π (SR.blk o) (SR.idx o) + (1 + wC) * π (SC.blk o) (SC.idx o)

/-- The grading of a coordinate: the parities of its two indices, each at its block, and its multiplicity degree. -/
def edgeGrade (o : O) : ZMod 2 := π (SR.blk o) (SR.idx o) + π (SC.blk o) (SC.idx o) + m o

omit [Fintype O] [DecidableEq O] [DecidableEq Blk] in
/-- Resetting a live row changes the edge exponent by `(π (SR.blk o) r + π (SR.blk o) (SR.idx o)) *
    (edgeGrade SR SC π m o + π (SR.blk o) (SR.idx o) + 1 + wR)`. -/
theorem edgeExp_set_row (hI : Indep SR SC) (hm : ∀ o r, m (SR.set o r) = m o) (o : O) (r : Fin B)
    (hl : SR.live o = true) :
    edgeExp SR SC π m wR wC (SR.set o r) = edgeExp SR SC π m wR wC o +
      (π (SR.blk o) r + π (SR.blk o) (SR.idx o)) *
        (edgeGrade SR SC π m o + π (SR.blk o) (SR.idx o) + 1 + wR) := by
  simp only [edgeExp, edgeGrade, SR.idx_set o r hl, hI.idx_set' o r, SR.blk_set o r, hI.blk_set' o r, hm o r]
  generalize π (SR.blk o) r = a, π (SR.blk o) (SR.idx o) = b, π (SC.blk o) (SC.idx o) = c, m o = e
  revert a b c e wR wC
  decide

omit [Fintype O] [DecidableEq O] [DecidableEq Blk] in
/-- Resetting a live column changes the edge exponent by `(π (SC.blk o) r + π (SC.blk o) (SC.idx
    o)) * (edgeGrade SR SC π m o + π (SC.blk o) (SC.idx o) + 1 + wC)`. -/
theorem edgeExp_set_col (hI : Indep SR SC) (hm : ∀ o r, m (SC.set o r) = m o) (o : O) (r : Fin B)
    (hl : SC.live o = true) :
    edgeExp SR SC π m wR wC (SC.set o r) = edgeExp SR SC π m wR wC o +
      (π (SC.blk o) r + π (SC.blk o) (SC.idx o)) *
        (edgeGrade SR SC π m o + π (SC.blk o) (SC.idx o) + 1 + wC) := by
  simp only [edgeExp, edgeGrade, SC.idx_set o r hl, hI.idx_set o r, SC.blk_set o r, hI.blk_set o r, hm o r]
  generalize π (SC.blk o) r = a, π (SR.blk o) (SR.idx o) = b, π (SC.blk o) (SC.idx o) = c, m o = e
  revert a b c e wR wC
  decide

end Exponent

end IdxShift

end SymPlGH.Evaluation.Ordinary.TypedRecord
