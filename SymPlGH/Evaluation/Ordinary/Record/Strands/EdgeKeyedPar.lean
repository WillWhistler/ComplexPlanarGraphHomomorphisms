module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedImpl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeTwist
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedSign
public import SymPlGH.Algebra.Super.Statements
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The keyed block of an edge with odd matrix units

See Lemmas 17.20 and 17.27.

With odd matrix units an edge carries the units of its input to the images of the units of its output under a super
anti-isomorphism with the sign `(-1)^(π_p (π_p + π_q))` of the supertranspose and the parity operator of the output to
the power `π_p + π_q`. In the gauge the parity operator of a letter is the diagonal sign of a coordinate parity `Γc`
(read through the letter columns); the block of the edge then carries, with that sign and that power, the units of the
slots of the input to the images of the units of the slots of the output (`edge_comm_implRow_par`,
`edge_comm_implCol_par`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

namespace IdxShift

variable {O I Blk : Type} {B : ℕ} [Fintype O] [DecidableEq O] [DecidableEq Blk]

/-- **A unit of a slot past the diagonal sign, on one block**: when the exponent changes along the moves of the index
of the live coordinates of the block `j` by the parity change times `g`, the old parity, one and `w`, the sign moves
past the unit of the block as the parity operator to the power of the parity change, times a scalar. -/
theorem op_mul_sign_b (S : IdxShift O Blk B) (π : Fin B → ZMod 2) (g α : O → ZMod 2) (w : ZMod 2) (j : Blk)
    (hα : ∀ o r, S.live o = true → S.blk o = j →
      α (S.set o r) = α o + (π r + π (S.idx o)) * (g o + π (S.idx o) + 1 + w))
    (r s : Fin B) :
    S.op j r s * signDiag α =
      sgn ((π r + π s) * (π s + 1 + w)) • (signDiag α * S.op j r s * signDiag (fun o => (π r + π s) * g o)) := by
  ext o' o
  simp only [signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, op]
  simp only [Matrix.of_apply]
  split_ifs with h
  · obtain ⟨hl, hb, hs, rfl⟩ := h
    rw [hα o r hl hb, hs]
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

/-- **A unit through a homogeneous implementer past the diagonal sign, with a shifted exponent**: when the implementer
has degree `w i` at the block `i` and the exponent changes along the moves of the index of the live coordinates of the
image block by the parity change times `g`, the old parity, one, `w i` and `c`, the scalar of the move is the sign of
the supertranspose times the sign of `c` times the parity change. -/
theorem conj_mul_sign_c (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (g α : O → ZMod 2) (w : Blk → ZMod 2)
    (c : ZMod 2) (J : UnitImpl Blk B) (i : Blk)
    (hα : ∀ o r, S.live o = true → S.blk o = J.blk i →
      α (S.set o r) = α o + (π (J.blk i) r + π (J.blk i) (S.idx o)) *
        (g o + π (J.blk i) (S.idx o) + 1 + (w i + c)))
    (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) (p q : Fin B) :
    J.conj S.op i p q * signDiag α =
      sgn ((π i p + c) * (π i p + π i q)) •
        (signDiag α * J.conj S.op i p q * signDiag (fun o => (π i p + π i q) * g o)) := by
  unfold UnitImpl.conj
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : J.W i r p * J.Wi i q s = 0
  · rw [h, zero_smul, zero_smul, smul_zero]
  · have hr := hW i r p (left_ne_zero_of_mul h)
    have hs := hWi i q s (right_ne_zero_of_mul h)
    have k1 : ∀ a b w : ZMod 2, a + w + (b + w) = a + b := by decide
    have k2 : ∀ a b w c : ZMod 2, (a + b) * (b + w + 1 + (w + c)) = (a + c) * (a + b) := by decide
    have hδ : π (J.blk i) r + π (J.blk i) s = π i p + π i q := by rw [hr, hs]; exact k1 _ _ _
    have hc : (π (J.blk i) r + π (J.blk i) s) * (π (J.blk i) s + 1 + (w i + c)) = (π i p + c) * (π i p + π i q) := by
      rw [hδ, hs]; exact k2 _ _ _ _
    rw [op_mul_sign_b S (π (J.blk i)) g α (w i + c) (J.blk i) hα, hc, hδ, smul_comm]

/-- **The block of a source times the diagonal sign commutes with the units through the implementer**, for the
shifted exponent of `conj_mul_sign_c` and any matrix on the input. -/
theorem twist_comm_c (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (g α : O → ZMod 2) (w : Blk → ZMod 2)
    (c : ZMod 2) (J : UnitImpl Blk B) (i : Blk)
    (hα : ∀ o r, S.live o = true → S.blk o = J.blk i →
      α (S.set o r) = α o + (π (J.blk i) r + π (J.blk i) (S.idx o)) *
        (g o + π (J.blk i) (S.idx o) + 1 + (w i + c)))
    (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) [Fintype I] [DecidableEq I] (K : Matrix O I ℂ)
    (Y : Matrix I I ℂ) (p q : Fin B)
    (hS : J.conj S.op i p q * signDiag (fun o => (π i p + π i q) * g o) * K =
      sgn ((π i p + c) * (π i p + π i q)) • (K * Y)) :
    J.conj S.op i p q * (signDiag α * K) = (signDiag α * K) * Y := by
  rw [← Matrix.mul_assoc, conj_mul_sign_c S π g α w c J i hα hW hWi p q, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (J.conj S.op i p q), hS, Matrix.mul_smul, smul_smul, ← sgn_add]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [h2, sgn_zero, one_smul, Matrix.mul_assoc]

omit [Fintype O] in
/-- **The signed diagonal units through an implementer homogeneous on a block**: the units `E_pp` of the block `i`
through the implementer, weighted by the signs of their indices, are the signed diagonal units of the image block times
the sign of the degree at `i`. -/
theorem conj_diag_sign_b (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (w : Blk → ZMod 2) (J : UnitImpl Blk B)
    (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i) (i : Blk) :
    ∑ p, sgn (π i p) • J.conj S.op i p p = sgn (w i) • ∑ r, sgn (π (J.blk i) r) • S.op (J.blk i) r r := by
  have hc : ∀ r s', ∑ p, sgn (π i p) * (J.W i r p * J.Wi i p s') =
      if r = s' then sgn (w i) * sgn (π (J.blk i) r) else 0 := by
    intro r s'
    have e : ∀ p, sgn (π i p) * (J.W i r p * J.Wi i p s') =
        sgn (π (J.blk i) r + w i) * (J.W i r p * J.Wi i p s') := fun p => by
      by_cases h0 : J.W i r p = 0
      · rw [h0, zero_mul, mul_zero, mul_zero]
      · have hp : π i p = π (J.blk i) r + w i := by
          rw [hW i r p h0, add_add_self_zmod2]
        rw [hp]
    rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.mul_sum]
    have hWW := congrFun (congrFun (J.mul_inv i) r) s'
    rw [Matrix.mul_apply] at hWW
    rw [hWW, Matrix.one_apply, sgn_add]
    split_ifs <;> ring
  unfold UnitImpl.conj
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hc]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s' _ hs'
    simp [Ne.symm hs']
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **The blocks and the parities of the indices across a block commuting with the units through an implementer
homogeneous on blocks**: at a nonzero entry whose input coordinate is live, the output coordinate is live, sits on the
image block of the block of the input, and the parity of its index is that of the index of the input moved by the
degree at the block of the input. -/
theorem parity_of_comm_b (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (w : Blk → ZMod 2) (J : UnitImpl Blk B)
    (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i) [Fintype I] [DecidableEq I] (S' : IdxShift I Blk B)
    (K : Matrix O I ℂ) (hK : ∀ i p, J.conj S.op i p p * K = K * S'.op i p p) (o : O) (x : I) (hne : K o x ≠ 0)
    (hlx : S'.live x = true) :
    S.live o = true ∧ S.blk o = J.blk (S'.blk x) ∧
      π (S.blk o) (S.idx o) = π (S'.blk x) (S'.idx x) + w (S'.blk x) := by
  set i := S'.blk x
  have hsum : (∑ p, sgn (π i p) • J.conj S.op i p p) * K = K * ∑ p, sgn (π i p) • S'.op i p p := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hK]
  rw [conj_diag_sign_b S π w J hW i, Matrix.smul_mul] at hsum
  have e := congrFun (congrFun hsum o) x
  rw [Matrix.smul_apply, diag_sign_mul_apply, smul_eq_mul] at e
  have hR : (K * ∑ p, sgn (π i p) • S'.op i p p) o x = sgn (π i (S'.idx x)) * K o x := by
    rw [Matrix.mul_sum, Matrix.sum_apply]
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_op_apply]
    rw [Finset.sum_eq_single (S'.idx x)]
    · simp only [hlx, true_and, i, ite_true, S'.set_idx]
    · intro p _ hp
      split_ifs with h'
      · exact absurd h'.2.2.symm hp
      · rw [mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hR] at e
  split_ifs at e with h
  · refine ⟨h.1, h.2, ?_⟩
    rw [h.2]
    rw [← mul_assoc, ← sgn_add] at e
    have := sgn_injective (mul_right_cancel₀ hne e)
    rw [← this, add_comm (w i), add_add_self_zmod2]
  · exact absurd (e.symm.trans (mul_zero _)) (mul_ne_zero (sgn_ne_zero _) hne)

/-- **A unit of a slot past a diagonal sign linear in the moves**: when the exponent changes along the moves of the
index by `λ` times the parity change, the sign moves past the unit with the scalar `(-1)^(λ (π r + π s))`. -/
theorem op_mul_signDiag_lin (S : IdxShift O Blk B) (π : Fin B → ZMod 2) (β : O → ZMod 2) (lam : ZMod 2) (j : Blk)
    (hβ : ∀ o r, S.live o = true → S.blk o = j → β (S.set o r) = β o + lam * (π r + π (S.idx o))) (r s : Fin B) :
    S.op j r s * signDiag β = sgn (lam * (π r + π s)) • (signDiag β * S.op j r s) := by
  ext o' o
  simp only [signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, op, Matrix.of_apply]
  split_ifs with h
  · obtain ⟨hl, hb, hs, rfl⟩ := h
    rw [hβ o r hl hb, hs, sgn_add]
    linear_combination (-(sgn (β o))) * sgn_mul_self (lam * (π r + π s))
  · simp

/-- **A unit through a homogeneous implementer past a diagonal sign linear in the moves.** -/
theorem conj_mul_signDiag_lin (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (β : O → ZMod 2) (lam : ZMod 2)
    (w : Blk → ZMod 2)
    (hβ : ∀ o r, S.live o = true → β (S.set o r) = β o + lam * (π (S.blk o) r + π (S.blk o) (S.idx o)))
    (J : UnitImpl Blk B) (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) (i : Blk) (p q : Fin B) :
    J.conj S.op i p q * signDiag β = sgn (lam * (π i p + π i q)) • (signDiag β * J.conj S.op i p q) := by
  unfold UnitImpl.conj
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : J.W i r p * J.Wi i q s = 0
  · rw [h, zero_smul, zero_smul, smul_zero]
  · have k1 : ∀ a b w : ZMod 2, a + w + (b + w) = a + b := by decide
    have hδ : π (J.blk i) r + π (J.blk i) s = π i p + π i q := by
      rw [hW i r p (left_ne_zero_of_mul h), hWi i q s (right_ne_zero_of_mul h)]; exact k1 _ _ _
    rw [op_mul_signDiag_lin S (π (J.blk i)) β lam (J.blk i) (fun o r hl hb => hb ▸ hβ o r hl), hδ, smul_comm]

/-- **A block times a diagonal sign linear in the moves commutes with the units through the implementer** when the
block does so with the sign `(-1)^(λ (π p + π q))`. -/
theorem twist_comm_lin (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (β : O → ZMod 2) (lam : ZMod 2)
    (w : Blk → ZMod 2)
    (hβ : ∀ o r, S.live o = true → β (S.set o r) = β o + lam * (π (S.blk o) r + π (S.blk o) (S.idx o)))
    (J : UnitImpl Blk B) (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) [Fintype I] [DecidableEq I] (K : Matrix O I ℂ)
    (Y : Matrix I I ℂ) (i : Blk) (p q : Fin B)
    (hS : J.conj S.op i p q * K = sgn (lam * (π i p + π i q)) • (K * Y)) :
    J.conj S.op i p q * (signDiag β * K) = (signDiag β * K) * Y := by
  rw [← Matrix.mul_assoc, conj_mul_signDiag_lin S π β lam w hβ J hW hWi i p q, Matrix.smul_mul, Matrix.mul_assoc,
    hS, Matrix.mul_smul, smul_smul, ← sgn_add]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [h2, sgn_zero, one_smul, Matrix.mul_assoc]

/-- **A unit of a slot commutes with a diagonal sign of a function of the index of an independent slot.** -/
theorem op_comm_signDiag_indep (S T : IdxShift O Blk B) (hI : Indep S T) (f : Blk → Fin B → ZMod 2) (j : Blk)
    (r s : Fin B) :
    T.op j r s * signDiag (fun o => f (S.blk o) (S.idx o)) =
      signDiag (fun o => f (S.blk o) (S.idx o)) * T.op j r s := by
  ext o' o
  simp only [signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, op, Matrix.of_apply]
  split_ifs with h
  · obtain ⟨-, -, -, rfl⟩ := h
    rw [hI.idx_set o r, hI.blk_set o r, mul_comm]
  · simp

/-- **The image of a unit through an implementer commutes with a diagonal sign of a function of the index of an
independent slot.** -/
theorem conj_comm_signDiag_indep (S T : IdxShift O Blk B) (hI : Indep S T) (f : Blk → Fin B → ZMod 2)
    (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) :
    J.conj T.op i p q * signDiag (fun o => f (S.blk o) (S.idx o)) =
      signDiag (fun o => f (S.blk o) (S.idx o)) * J.conj T.op i p q := by
  unfold UnitImpl.conj
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [op_comm_signDiag_indep S T hI f]

/-- **A diagonal sign linear in the moves past the image of a unit, from the right**: the scalar of
`conj_mul_signDiag_lin` on the other side. -/
theorem signDiag_mul_conj_lin (S : IdxShift O Blk B) (π : Blk → Fin B → ZMod 2) (β : O → ZMod 2) (lam : ZMod 2)
    (w : Blk → ZMod 2)
    (hβ : ∀ o r, S.live o = true → β (S.set o r) = β o + lam * (π (S.blk o) r + π (S.blk o) (S.idx o)))
    (J : UnitImpl Blk B) (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) (i : Blk) (p q : Fin B) :
    signDiag β * J.conj S.op i p q = sgn (lam * (π i p + π i q)) • (J.conj S.op i p q * signDiag β) := by
  have e := conj_mul_signDiag_lin S π β lam w hβ J hW hWi i p q
  have hD := signDiag_mul_self β
  calc signDiag β * J.conj S.op i p q = signDiag β * J.conj S.op i p q * signDiag β * signDiag β := by
        rw [Matrix.mul_assoc (signDiag β * J.conj S.op i p q), hD, Matrix.mul_one]
    _ = signDiag β * (J.conj S.op i p q * signDiag β) * signDiag β := by rw [Matrix.mul_assoc (signDiag β)]
    _ = sgn (lam * (π i p + π i q)) • (signDiag β * signDiag β * J.conj S.op i p q * signDiag β) := by
        rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (signDiag β) (signDiag β)]
    _ = sgn (lam * (π i p + π i q)) • (J.conj S.op i p q * signDiag β) := by rw [hD, Matrix.one_mul]

end IdxShift

/-- The transposed implementer is homogeneous of the degree of the implementer. -/
theorem UnitImpl.tr_W_par {Blk : Type} {B : ℕ} (J : UnitImpl Blk B) (π : Blk → Fin B → ZMod 2) (w : Blk → ZMod 2)
    (hWi : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) :
    ∀ i r p, J.tr.W i r p ≠ 0 → π (J.tr.blk i) r = π i p + w i :=
  fun i r p h => hWi i p r h

/-- The inverse implementer preserves the parities. -/
theorem UnitImpl.tr_Wi_par {Blk : Type} {B : ℕ} (J : UnitImpl Blk B) (π : Blk → Fin B → ZMod 2) (w : Blk → ZMod 2)
    (hW : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i) :
    ∀ i q s, J.tr.Wi i q s ≠ 0 → π (J.tr.blk i) s = π i q + w i :=
  fun i q s h => hW i s q h

/-- **An implementer of degree `w` at every block**, from the vanishing of its entries off that degree. -/
theorem UnitImpl.homog_of_deg {Blk : Type} {B : ℕ} (J : UnitImpl Blk B) (π : Blk → Fin B → ZMod 2) (w : Blk → ZMod 2)
    (h : ∀ i r p, π (J.blk i) r ≠ π i p + w i → J.W i r p = 0 ∧ J.Wi i p r = 0) :
    (∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i) ∧
      (∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i) :=
  ⟨fun i r p hne => by_contra fun hc => hne (h i r p hc).1, fun i q s hne => by_contra fun hc => hne (h i s q hc).2⟩

section PosOpMul

open LabelProp SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word

variable {n : ℕ} {dim : Fin n → ℕ}

/-- **The power of a parity operator on letter coordinates**: the diagonal sign of `e` times the coordinate parity. -/
abbrev parDiag (Γc : ∀ x : Fin n, Fin (dim x) → ZMod 2) (e : ZMod 2) :
    ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ :=
  fun x => gradingOp fun t => e * Γc x t

/-- The parity diagonal respects labels. -/
theorem parDiag_labels {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
    {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ : Fin n → L}
    (Γc : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2) (e : ZMod 2) (x : Fin n) (s s' : Fin (pdim Φ σ x))
    (h : parDiag Γc e x s s' ≠ 0) : coordLabels Φ σ x s = coordLabels Φ σ x s' := by
  by_cases hs : s = s'
  · rw [hs]
  · exact absurd (Matrix.diagonal_apply_ne _ hs) h

/-- A power of a parity operator commutes with a matrix commuting with the parity operator. -/
theorem parDiag_comm (Γc : ∀ x : Fin n, Fin (dim x) → ZMod 2) (e : ZMod 2) (x : Fin n)
    (Q : Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (hc : gradingOp (Γc x) * Q = Q * gradingOp (Γc x)) :
    parDiag Γc e x * Q = Q * parDiag Γc e x := by
  have h3 : e = 0 ∨ e = 1 := by revert e; decide
  rcases h3 with rfl | rfl
  · have h1 : parDiag Γc 0 x = 1 := by
      ext s s'
      simp [parDiag, gradingOp, sgn, Matrix.one_apply, Matrix.diagonal_apply]
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  · simpa [parDiag] using hc

/-- **The operator by position of a product of letter operators at one position** is the product of the operators by
position. -/
theorem posOp_single_mul (w : List (Fin n)) (m : ℕ) (A D : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
    posOp w (PosFam.single m (fun x => A x * D x)) = posOp w (PosFam.single m A) * posOp w (PosFam.single m D) := by
  rw [posOp_mul]
  congr 1
  funext k x
  simp only [PosFam.single, Pi.mul_apply]
  split_ifs
  · rfl
  · simp

end PosOpMul

section ShapeAtMul

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
open scoped Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

omit [Fintype J₀] [DecidableEq J₀] in
/-- Conjugating a product by an isometry is the product of the conjugations. -/
theorem isometry_conj_mul_conj {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (J : Matrix m k ℂ) (h : Jᴴ * J = 1)
    (A B : Matrix k k ℂ) : J * A * Jᴴ * (J * B * Jᴴ) = J * (A * B) * Jᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, h, Matrix.one_mul]

/-- The relative tensor products of two pairs of families multiply factorwise. -/
theorem relKron_mul {X Y : Word L} (A A' : ∀ a b, Matrix (Φ.Idx X a b) (Φ.Idx X a b) ℂ)
    (B B' : ∀ a b, Matrix (Φ.Idx Y a b) (Φ.Idx Y a b) ℂ) (a c : J₀) :
    relKron Φ A B a c * relKron Φ A' B' a c =
      relKron Φ (fun a b => A a b * A' a b) (fun a b => B a b * B' a b) a c := by
  simp only [relKron, Matrix.blockDiagonal'_mul, Matrix.mul_kronecker_mul]

/-- **The operators at one position of two families multiply to the operator of the product family.** -/
theorem shapeAt_mul (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (u : List (Fin n)) (m : ℕ) (a c : J₀),
      shapeAt Φ σ H u m a c * shapeAt Φ σ H' u m a c = shapeAt Φ σ (fun x a b => H x a b * H' x a b) u m a c
  | [], _, _, _ => Matrix.one_mul 1
  | x :: u, 0, a, c => by
    simp only [shapeAt]
    rw [isometry_conj_mul_conj _ (Φ.j_unitary _ _ a c).1, relKron_mul]
    simp only [Matrix.mul_one]
  | x :: u, m + 1, a, c => by
    simp only [shapeAt]
    rw [isometry_conj_mul_conj _ (Φ.j_unitary _ _ a c).1, relKron_mul]
    simp only [Matrix.mul_one, shapeAt_mul H H' u m]

/-- **The operator at a position of a word of a scaled family is the scaled operator.** -/
theorem shapeAt_smul (k : ℂ)
    (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (u : List (Fin n)) (m : ℕ), m < u.length → ∀ a c : J₀,
      shapeAt Φ σ (fun x a b => k • H x a b) u m a c = k • shapeAt Φ σ H u m a c
  | [], _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | x :: u, 0, _, a, c => by
    simp only [shapeAt, relKron, Matrix.smul_kronecker]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext ⟨b, i⟩ ⟨b', j⟩
    simp only [Matrix.blockDiagonal'_apply, Matrix.smul_apply]
    split_ifs <;> simp
  | x :: u, m + 1, hm, a, c => by
    have ih : ∀ a b, shapeAt Φ σ (fun x a b => k • H x a b) u m a b = k • shapeAt Φ σ H u m a b :=
      shapeAt_smul k H u m (by simp only [List.length_cons] at hm; omega)
    simp only [shapeAt, relKron, ih, Matrix.kronecker_smul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext ⟨b, i⟩ ⟨b', j⟩
    simp only [Matrix.blockDiagonal'_apply, Matrix.smul_apply]
    split_ifs <;> simp

/-- **The operator at a position of the identity family is the identity.** -/
theorem shapeAt_ones : ∀ (u : List (Fin n)) (m : ℕ) (a c : J₀),
    shapeAt Φ σ (fun x a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)) u m a c = 1
  | [], _, _, _ => rfl
  | x :: u, 0, a, c => by
    have e : relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ))
        (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c = 1 := by
      simp only [relKron, Matrix.one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    simp only [shapeAt]
    rw [e, Matrix.mul_one, (Φ.j_unitary _ _ a c).2]
  | x :: u, m + 1, a, c => by
    have ih : shapeAt Φ σ (fun x a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)) u m =
        fun _ _ => 1 := funext fun a => funext fun c => shapeAt_ones u m a c
    have e : relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ))
        (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c = 1 := by
      simp only [relKron, Matrix.one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    simp only [shapeAt]
    rw [ih, e, Matrix.mul_one, (Φ.j_unitary _ _ a c).2]

end ShapeAtMul

section FactorOnSupport

variable {S O I : Type} {n m : ℕ} {key : Fin m → Prop} [DecidablePred key] {φ : Fin m → Fin n × Fin n → ℂ}
  {pos : Fin m → S → S → Fin n × Fin n} {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- **A keyed block times numbers agreeing on its support with a factor of the key positions is keyed.** -/
theorem KeyedBy.mul_of_supp (h : KeyedBy key pos B sO sI) (hφ : ∀ j x, φ j x ≠ 0) (c : O → I → ℂ)
    (hc : ∀ o i, B o i ≠ 0 → c o i = keyFactor key φ (fun j => pos j (sO o) (sI i))) :
    KeyedBy key pos (fun o i => c o i * B o i) sO sI := by
  have e : (fun o i => c o i * B o i) = fun o i => keyFactor key φ (fun j => pos j (sO o) (sI i)) * B o i := by
    funext o i
    by_cases h0 : B o i = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hc o i h0]
  rw [e]
  exact h.mul_keyFactor hφ

/-- **The rank one of a keyed block survives numbers agreeing on its support with a factor of the key
positions.** -/
theorem KeysSep.mul_of_supp {c₀ : Fin m} (h : KeysSep key c₀ pos B sO sI) (c : O → I → ℂ)
    (hc : ∀ o i, B o i ≠ 0 → c o i = keyFactor key φ (fun j => pos j (sO o) (sI i))) :
    KeysSep key c₀ pos (fun o i => c o i * B o i) sO sI := by
  have e : (fun o i => c o i * B o i) = fun o i => keyFactor key φ (fun j => pos j (sO o) (sI i)) * B o i := by
    funext o i
    by_cases h0 : B o i = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hc o i h0]
  rw [e]
  exact h.mul_keyFactor

end FactorOnSupport

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section PortsPar

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)

omit [Fintype J₀] [DecidableEq J₀] [DecidableEq G] [NeZero k] [NeZero sd] [Fintype Blk] [DecidableEq Blk]
  [DecidablePred Acts] in
/-- The complex image of a bit sign is the sign. -/
theorem map_bitSign_eq_sgn {Kf : Type} [CommRing Kf] (κ : Kf →+* ℂ) (z : ZMod 2) : κ (bitSign z) = sgn z := by
  unfold bitSign sgn
  split_ifs <;> simp

omit [DecidableEq G] [NeZero k] [NeZero sd] [Fintype Blk] [DecidableEq Blk] [DecidablePred Acts] in
/-- On a word of one letter the power of the parity operator at its position is the diagonal sign of the coordinate
parity of the letter. -/
theorem posOp_one_parDiag (x : Fin n) (Γc : ∀ y : Fin n, Fin (pdim Φ σ y) → ZMod 2) (e : ZMod 2) :
    posOp [x] (PosFam.single 0 (parDiag Γc e)) =
      IdxShift.signDiag (fun o : WordIdx (pdim Φ σ) [x] => e * Γc x o.1) := by
  ext ⟨t, u⟩ ⟨t', u'⟩
  rw [posOp_cons_apply, posOp_nil_apply]
  cases u
  cases u'
  simp only [PosFam.single, ite_true, parDiag, gradingOp, IdxShift.signDiag, Matrix.diagonal_apply, Prod.mk.injEq,
    and_true, mul_one]


/-- **The nonzero entries of an edge with odd units through its two implementers, with the signs of its crossings, are
keyed at the reversal pairs and the carrier, with rank one at the reversal pairs** (Lemmas 17.20 and 17.27): when the
units of the slots of the output carried by `JΨ` and the transposed `JΦ` times the powers of the parity operator
commute with the block against those of the input with the sign of the supertranspose (`hW`, `hV`), the block is even
(`hev`), the implementers are homogeneous of degrees `wR`, `wC`, the coordinate parity is that of the two indices and
a parity `mT` kept by the slots (`hΓ`, `hmR`, `hmC`), and the parities `parI` of the strands read the parities of the
indices on the row and column strands, zero on the unit strand and `mT` on the multiplicity strand, each up to a
constant (`cR`, `cC`, `cM`), then the block times the signs `edgeSign` of the five crossings of its input is keyed as
the block of an even edge. -/
theorem edge_keyedW_par {Kf : Type} [CommRing Kf] (κ : Kf →+* ℂ) (b : Bool) (JΨ JΦ : UnitImpl Blk B) (x : Fin n)
    (hX : Acts x) (hsx : s x = 4) {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x]) (ho0 : 0 < wo.length)
    (hi0 : 0 < wi.length) (hao : Acts wo[0]) (hai : Acts wi[0])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (π : Blk → Fin B → ZMod 2) (wR wC : Blk → ZMod 2)
    (hWΨ : ∀ i r p, JΨ.W i r p ≠ 0 → π (JΨ.blk i) r = π i p + wR i)
    (hWiΨ : ∀ i q s, JΨ.Wi i q s ≠ 0 → π (JΨ.blk i) s = π i q + wR i)
    (hWΦ : ∀ i r p, JΦ.W i r p ≠ 0 → π (JΦ.blk i) r = π i p + wC i)
    (hWiΦ : ∀ i q s, JΦ.Wi i q s ≠ 0 → π (JΦ.blk i) s = π i q + wC i)
    (Γc : ∀ y : Fin n, Fin (pdim Φ σ y) → ZMod 2) (mT : Fin (pdim Φ σ x) → ZMod 2)
    (hΓ : ∀ t, Γc x t = π ((Srow x hX).blk t) ((Srow x hX).idx t) + π ((Scol x hX).blk t) ((Scol x hX).idx t) + mT t)
    (hmR : ∀ t r, mT ((Srow x hX).set t r) = mT t) (hmC : ∀ t r, mT ((Scol x hX).set t r) = mT t)
    (hW : ∀ i p q, JΨ.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q *
        posOp wo (PosFam.single 0 (parDiag Γc (π i p + π i q))) * K =
      sgn (π i p * (π i p + π i q)) • (K * (wordShift Acts Scol wi 0 hi0 hai).op i p q))
    (hV : ∀ i p q, JΦ.tr.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q *
        posOp wo (PosFam.single 0 (parDiag Γc (π i q + π i p))) * K =
      sgn (π i q * (π i q + π i p)) • (K * (wordShift Acts Srow wi 0 hi0 hai).op i p q))
    (hev : posOp wo (PosFam.single 0 (parDiag Γc 1)) * K = K * posOp wi (PosFam.single 0 (parDiag Γc 1)))
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = gR ((Scol x hX).idx t))
    (htCi : ∀ t, Qi 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gC ((Srow x hX).idx t))
    (parI : Fin k → ZMod 2) (par : Fin sd → ZMod 2) (hpar : ∀ g j, par (crd (g, j)) = parI j)
    (cR cC cM : ZMod 2)
    (hpR : ∀ t, Qi 0 x t → parI (gR ((Scol x hX).idx t)) = π ((Scol x hX).blk t) ((Scol x hX).idx t) + cR)
    (hpC : ∀ t, Qi 0 x t → parI (gC ((Srow x hX).idx t)) = π ((Srow x hX).blk t) ((Srow x hX).idx t) + cC)
    (hpU : ∀ t, Qi 0 x t → parI (tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩) = 0)
    (hpM : ∀ t, Qi 0 x t → parI (tupT Φ σ s tup x t ⟨if b then 2 else 1, by split <;> omega⟩) = mT t + cM) :
    KeyedBy (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (edgePos crd)
        (fun o i => κ (edgeSign par (toListS s wi (tupCoords Φ σ crd s gr tup wi i))) * K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (if b then 2 else 1) (edgePos crd)
        (fun o i => κ (edgeSign par (toListS s wi (tupCoords Φ σ crd s gr tup wi i))) * K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX with hSRo
  set SCo := wordShift Acts Scol [x] 0 h0 hX with hSCo
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x] 0 h0 hX hX
  set m' : WordIdx (pdim Φ σ) [x] → ZMod 2 := fun o => mT o.1 with hm'
  set g := IdxShift.edgeGrade SRo SCo π m' with hg
  set wRo : WordIdx (pdim Φ σ) [x] → ZMod 2 := fun o => wR (JΨ.blk.symm (SRo.blk o)) with hwRo
  set wCo : WordIdx (pdim Φ σ) [x] → ZMod 2 := fun o => wC (JΦ.blk.symm (SCo.blk o)) with hwCo
  set α : WordIdx (pdim Φ σ) [x] → ZMod 2 := fun o => IdxShift.edgeExp SRo SCo π m' (wRo o) (wCo o + 1) o with hα
  have hD : ∀ e, posOp [x] (PosFam.single 0 (parDiag Γc e)) = IdxShift.signDiag (fun o => e * g o) := fun e => by
    rw [posOp_one_parDiag]
    congr 1
    funext o
    rw [hΓ]
    rfl
  set K' := IdxShift.signDiag α * K with hK'
  have hK'a : ∀ o i, K' o i = sgn (α o) * K o i := fun o i => by
    simp only [hK', IdxShift.signDiag, Matrix.diagonal_mul]
  have hW' : ∀ i p q, JΨ.conj SRo.op i p q * K' = K' * (wordShift Acts Scol [x] 0 h0 hX).op i p q :=
    fun i p q => IdxShift.twist_comm_c SRo π g α wR 0 JΨ i
      (fun o r hl hb => by
        have e1 : wRo (SRo.set o r) = wRo o := by simp only [hwRo, SRo.blk_set]
        have e2 : wCo (SRo.set o r) = wCo o := by simp only [hwCo, hInd.blk_set' o r]
        have e3 : wRo o = wR i := by simp only [hwRo, hb, Equiv.symm_apply_apply]
        show IdxShift.edgeExp SRo SCo π m' (wRo (SRo.set o r)) (wCo (SRo.set o r) + 1) (SRo.set o r) =
          IdxShift.edgeExp SRo SCo π m' (wRo o) (wCo o + 1) o + _
        rw [e1, e2, IdxShift.edgeExp_set_row SRo SCo π m' (wRo o) (wCo o + 1) hInd (fun o r => hmR o.1 r) o r hl,
          e3, add_zero, hb])
      hWΨ hWiΨ K _ p q (by rw [← hD, add_zero]; exact hW i p q)
  have k1 : ∀ a c : ZMod 2, (a + 1) * (a + c) = c * (c + a) := by decide
  have hV' : ∀ i p q, JΦ.tr.conj SCo.op i p q * K' = K' * (wordShift Acts Srow [x] 0 h0 hX).op i p q :=
    fun i p q => IdxShift.twist_comm_c SCo π g α wC 1 JΦ.tr i
      (fun o r hl hb => by
        have e1 : wRo (SCo.set o r) = wRo o := by simp only [hwRo, hInd.blk_set o r]
        have e2 : wCo (SCo.set o r) = wCo o := by simp only [hwCo, SCo.blk_set]
        have e3 : wCo o = wC i := by
          simp only [hwCo]
          rw [show SCo.blk o = JΦ.blk i from hb, Equiv.symm_apply_apply]
        show IdxShift.edgeExp SRo SCo π m' (wRo (SCo.set o r)) (wCo (SCo.set o r) + 1) (SCo.set o r) =
          IdxShift.edgeExp SRo SCo π m' (wRo o) (wCo o + 1) o + _
        rw [e1, e2, IdxShift.edgeExp_set_col SRo SCo π m' (wRo o) (wCo o + 1) hInd (fun o r => hmC o.1 r) o r hl,
          e3, show SCo.blk o = JΦ.tr.blk i from hb])
      (UnitImpl.tr_W_par JΦ π wC hWiΦ) (UnitImpl.tr_Wi_par JΦ π wC hWΦ) K _ p q
      (by rw [k1, add_comm (π i p) (π i q), ← hD]; exact hV i p q)
  have hnz' : ∀ o i, K' o i ≠ 0 → WordIn Qo [x] o ∧ WordIn Qi [x] i := fun o i h =>
    hnz o i (right_ne_zero_of_mul (by rwa [hK'a] at h))
  obtain ⟨hk1, hk2⟩ := edge_keyedW crd Srow Scol b JΨ JΦ.tr x hX hsx rfl rfl h0 h0 hX hX K' hind hW' hV' Qo Qi hnz'
    hQR hQC βR βC hβ hkRx hkCx hunit hbRx hbCx hinjx fR gR fC gC hfRi hgRi hfCi hgCi htR htC htRi htCi
  set φ : Fin 4 → Fin k × Fin k → ℂ := fun j P =>
    if j = 0 then sgn (cR + cM * (wR (JΨ.blk.symm βR) + wC (JΦ.blk.symm βC)) +
      wR (JΨ.blk.symm βR) * wC (JΦ.blk.symm βC) + wR (JΨ.blk.symm βR) + cR * cM + cR * cC + cM * cC +
      (1 + cM + cC) * parI P.2)
    else if j = (if b then 2 else 1) then
      sgn ((wR (JΨ.blk.symm βR) + wC (JΦ.blk.symm βC) + cR + cC) * parI P.2)
    else if j = 3 then sgn ((cR + cM) * parI P.2) else 1 with hφ
  have hfun : (fun o i => κ (edgeSign par (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i))) * K o i) =
      fun o i => keyFactor (fun j : Fin 4 => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) φ
        (fun j => edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i))) * K' o i := by
    funext o i
    rw [hK'a]
    by_cases hK0 : K o i = 0
    · rw [hK0, mul_zero, mul_zero, mul_zero]
    have hne' : K' o i ≠ 0 := by rw [hK'a]; exact mul_ne_zero (IdxShift.sgn_ne_zero _) hK0
    obtain ⟨hQo, hQi⟩ := hnz o i hK0
    have hQi0 : Qi 0 x i.1 := hQi.1
    have hQo0 : Qo 0 x o.1 := hQo.1
    have hlC : (wordShift Acts Scol [x] 0 h0 hX).live i = true := (hbCx 0).2.live i.1 hQi0
    have hlR : (wordShift Acts Srow [x] 0 h0 hX).live i = true := (hbRx 0).2.live i.1 hQi0
    obtain ⟨-, hbr, hr'⟩ := IdxShift.parity_of_comm_b SRo π wR JΨ hWΨ (wordShift Acts Scol [x] 0 h0 hX) K'
      (fun i' p => hW' i' p p) o i hne' hlC
    obtain ⟨-, hbc, hc'⟩ := IdxShift.parity_of_comm_b SCo π wC JΦ.tr (UnitImpl.tr_W_par JΦ π wC hWiΦ)
      (wordShift Acts Srow [x] 0 h0 hX) K' (fun i' p => hV' i' p p) o i hne' hlR
    have hbR : SRo.blk o = βR := (hβ o.1 hQo0).1
    have hbC : SCo.blk o = βC := (hβ o.1 hQo0).2
    have ha : wR ((wordShift Acts Scol [x] 0 h0 hX).blk i) = wR (JΨ.blk.symm βR) := by
      rw [← hbR, hbr, Equiv.symm_apply_apply]
    have hc0 : wC ((wordShift Acts Srow [x] 0 h0 hX).blk i) = wC (JΦ.blk.symm βC) := by
      rw [← hbC, show SCo.blk o = JΦ.blk ((wordShift Acts Srow [x] 0 h0 hX).blk i) from hbc,
        Equiv.symm_apply_apply]
    have hwRo' : wRo o = wR (JΨ.blk.symm βR) := by simp only [hwRo, hbR]
    have hwCo' : wCo o = wC (JΦ.blk.symm βC) := by simp only [hwCo, hbC]
    have hsR : (wordShift Acts Scol [x] 0 h0 hX).blk i = JΨ.blk.symm βR := by
      rw [Equiv.eq_symm_apply, ← hbR, hbr]
    have hsC : (wordShift Acts Srow [x] 0 h0 hX).blk i = JΦ.blk.symm βC := by
      rw [Equiv.eq_symm_apply, ← hbC]
      exact hbc.symm
    have hsR' : (Scol x hX).blk i.1 = JΨ.blk.symm βR := hsR
    have hsC' : (Srow x hX).blk i.1 = JΦ.blk.symm βC := hsC
    rw [ha, hsR] at hr'
    rw [hc0, hsC] at hc'
    have hev' : g o = g i := by
      have e := congrFun (congrFun hev o) i
      rw [hD] at e
      simp only [IdxShift.signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, one_mul] at e
      rw [mul_comm (K o i)] at e
      exact IdxShift.sgn_injective (mul_right_cancel₀ hK0 e)
    have hr'' : π ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) =
        π (JΨ.blk.symm βR) ((Scol x hX).idx i.1) + wR (JΨ.blk.symm βR) := hr'
    have hc'' : π ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) =
        π (JΦ.blk.symm βC) ((Srow x hX).idx i.1) + wC (JΦ.blk.symm βC) := hc'
    have hev'' : π ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) + π ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) +
        mT o.1 = π (JΦ.blk.symm βC) ((Srow x hX).idx i.1) + π (JΨ.blk.symm βR) ((Scol x hX).idx i.1) + mT i.1 := by
      have e : π ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) + π ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) +
          mT o.1 = π ((Srow x hX).blk i.1) ((Srow x hX).idx i.1) + π ((Scol x hX).blk i.1) ((Scol x hX).idx i.1) +
            mT i.1 := hev'
      rw [e, show (Srow x hX).blk i.1 = JΦ.blk.symm βC from hsC, show (Scol x hX).blk i.1 = JΨ.blk.symm βR from hsR]
    have hαo : α o = π ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) * π ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) +
        mT o.1 * (π ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) + π ((Scol x hX).blk o.1) ((Scol x hX).idx o.1)) +
          (1 + wR (JΨ.blk.symm βR)) * π ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) +
          (1 + (wC (JΦ.blk.symm βC) + 1)) * π ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) := by
      show IdxShift.edgeExp SRo SCo π m' (wRo o) (wCo o + 1) o = _
      rw [hwRo', hwCo']
      rfl
    suffices hs : κ (edgeSign par (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i))) =
        keyFactor (fun j : Fin 4 => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) φ
          (fun j => edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
            (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i))) * sgn (α o) by
      rw [hs, mul_assoc]
    have hRi := htCi i.1 hQi0
    have hCi := htRi i.1 hQi0
    have hUi := hpU i.1 hQi0
    have hMi := hpM i.1 hQi0
    rw [hαo]
    simp only [keyFactor, edgePos_coords crd x hsx, Fin.prod_univ_four]
    rw [toListS_one_four crd x hsx]
    simp only [edgeSign, List.getD_cons_succ, List.getD_cons_zero, hpar, map_mul, map_bitSign_eq_sgn]
    cases b
    all_goals
      simp only [Bool.false_eq_true, ite_false, ite_true] at hUi hMi
      simp [hφ, hRi, hCi, hpR _ hQi0, hpC _ hQi0, hUi, hMi, hsR', hsC']
    all_goals
      simp only [← sgn_add]
      congr 1
      have k : ∀ a b c d e f : ZMod 2, a + b + c = d + e + f → c = a + b + d + e + f := by decide
      rw [k _ _ _ _ _ _ hev'', hr'', hc'']
      generalize π (JΨ.blk.symm βR) ((Scol x hX).idx i.1) = X
      generalize π (JΦ.blk.symm βC) ((Srow x hX).idx i.1) = Y
      generalize mT i.1 = E
      generalize wR (JΨ.blk.symm βR) = a
      generalize wC (JΦ.blk.symm βC) = c
      generalize cR = e
      generalize cC = f
      generalize cM = h
      revert X Y E a c e f h
      decide
  rw [hfun]
  exact ⟨hk1.mul_keyFactor fun j P => by
      simp only [hφ]
      split_ifs <;> first | exact IdxShift.sgn_ne_zero _ | exact one_ne_zero,
    hk2.mul_keyFactor⟩

/-- **The nonzero entries of a field insertion with odd units through its two implementers are keyed as those of an
even insertion** (Lemma 17.27): when the row
units of the output carried by `JL` commute with the block against those of the input with the sign
`(-1)^(λ (π_p + π_q))` of the line ending there (`hW`), the column units without sign (`hV`), `JL` is homogeneous of
degree `wL` and the parities `parI` of the row strand of the output read the parities of the indices up to a constant,
as `evenField_keyedW_of_agree`. -/
theorem evenField_keyedW_par (JL JR : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2)
    (hsx : s x = 2) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (π : Blk → Fin B → ZMod 2) (lam : ZMod 2) (wL : Blk → ZMod 2)
    (hWL : ∀ i r p, JL.W i r p ≠ 0 → π (JL.blk i) r = π i p + wL i)
    (hWiL : ∀ i q s, JL.Wi i q s ≠ 0 → π (JL.blk i) s = π i q + wL i)
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      sgn (lam * (π i p + π i q)) • (K * (wordShift Acts Srow wi 1 hi1 hai).op i p q))
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (hβ : ∀ t t', Qo 0 x t → Qo 0 x t' → (Srow x hX).blk t = (Srow x hX).blk t' ∧
      (Scol x hX).blk t = (Scol x hX).blk t')
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨1, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨1, by omega⟩ = gC ((Scol x hX).idx t))
    (parI : Fin k → ZMod 2) (c : ZMod 2)
    (hpR : ∀ t, Qo 0 x t → parI (fR ((Srow x hX).idx t)) = π ((Srow x hX).blk t) ((Srow x hX).idx t) + c) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX with hSRo
  set SCo := wordShift Acts Scol [x] 0 h0 hX with hSCo
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x] 0 h0 hX hX
  set β : WordIdx (pdim Φ σ) [x] → ZMod 2 := fun o => (fun j r => lam * π j r) (SRo.blk o) (SRo.idx o) with hβdef
  have k2 : ∀ l a b : ZMod 2, l * a = l * b + l * (a + b) := by decide
  have hβR : ∀ o r, SRo.live o = true →
      β (SRo.set o r) = β o + lam * (π (SRo.blk o) r + π (SRo.blk o) (SRo.idx o)) := fun o r hl => by
    simp only [hβdef, SRo.idx_set o r hl, SRo.blk_set o r]
    exact k2 _ _ _
  set K' := IdxShift.signDiag β * K with hK'
  have hK'a : ∀ o i, K' o i = sgn (β o) * K o i := fun o i => by
    simp only [hK', IdxShift.signDiag, Matrix.diagonal_mul]
  have hW' : ∀ i p q, JL.conj SRo.op i p q * K' = K' * (wordShift Acts Srow [z, x] 1 h1 hX).op i p q :=
    fun i p q => IdxShift.twist_comm_lin SRo π β lam wL hβR JL hWL hWiL K _ i p q (hW i p q)
  have hV' : ∀ i p q, JR.conj SCo.op i p q * K' = K' * (wordShift Acts Scol [z, x] 1 h1 hX).op i p q :=
    fun i p q => by
      rw [hK', ← Matrix.mul_assoc, IdxShift.conj_comm_signDiag_indep SRo SCo hInd (fun j r => lam * π j r) JR,
        Matrix.mul_assoc, hV i p q, Matrix.mul_assoc]
  have hnz' : ∀ o i, K' o i ≠ 0 → WordIn Qo [x] o ∧ WordIn Qi [z, x] i := fun o i h =>
    hnz o i (right_ne_zero_of_mul (by rwa [hK'a] at h))
  obtain ⟨hk1, hk2⟩ := evenField_keyedW_of_agree crd Srow Scol JL JR z x hX hsz hsx hz rfl rfl h0 h1 hX hX K' hind
    hW' hV' Qo Qi hnz' hQR hQC hβ hkRx hkCx hbRx hbCx hinjx hinjz fR gR fC gC hfRi hgRi hfCi hgCi htR htC htRi htCi
  have hK : (fun o i => K o i) = fun o i => sgn (β o) * K' o i := by
    funext o i
    rw [hK'a, ← mul_assoc, sgn_mul_self, one_mul]
  rw [hK]
  set φ : Fin 3 → Fin k × Fin k → ℂ := fun j P => if j = 1 then sgn (lam * (parI P.1 + c)) else 1 with hφ
  have hφ0 : ∀ j P, φ j P ≠ 0 := fun j P => by
    simp only [hφ]
    split_ifs <;> first | exact IdxShift.sgn_ne_zero _ | exact one_ne_zero
  have hc : ∀ o i, K' o i ≠ 0 → sgn (β o) = keyFactor (fun j : Fin 3 => j = 1 ∨ j = 0 ∨ j = 2) φ
      (fun j => evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i))) := fun o i h => by
    have hQo : Qo 0 x o.1 := (hnz' o i h).1.1
    have hR := htR o.1 hQo
    simp only [keyFactor, evenFieldPos_coords crd z x hsz hsx, Fin.prod_univ_three]
    simp [hφ, hR, hpR _ hQo]
    congr 1
    have k : ∀ l a c : ZMod 2, l * a = l * (a + c + c) := by decide
    exact k _ _ _
  exact ⟨hk1.mul_of_supp hφ0 _ hc, hk2.mul_of_supp _ hc⟩

/-- **The nonzero entries of an odd field with odd units through its two implementers are keyed as those of an even
odd field** (Lemma 17.27): as `evenField_keyedW_par`, through `oddField_keyedW`. -/
theorem oddField_keyedW_par (JL JR : UnitImpl Blk B) (z a x : Fin n) (hA : Acts a) (hX : Acts x) (hsz : s z = 2)
    (hsa : s a = 2) (hsx : s x = 4) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, a]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (π : Blk → Fin B → ZMod 2) (lam : ZMod 2) (wL : Blk → ZMod 2)
    (hWL : ∀ i r p, JL.W i r p ≠ 0 → π (JL.blk i) r = π i p + wL i)
    (hWiL : ∀ i q s, JL.Wi i q s ≠ 0 → π (JL.blk i) s = π i q + wL i)
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      sgn (lam * (π i p + π i q)) • (K * (wordShift Acts Srow wi 1 hi1 hai).op i p q))
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hkRa : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjx : ∀ m, TupInj tup x (Qo m x)) (hinja : ∀ m, TupInj tup a (Qi m a)) (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 a t → tupT Φ σ s tup a t ⟨0, by omega⟩ = gR ((Srow a hA).idx t))
    (htCi : ∀ t, Qi 1 a t → tupT Φ σ s tup a t ⟨1, by omega⟩ = gC ((Scol a hA).idx t))
    (parI : Fin k → ZMod 2) (c : ZMod 2)
    (hpR : ∀ t, Qo 0 x t → parI (fR ((Srow x hX).idx t)) = π ((Srow x hX).blk t) ((Srow x hX).idx t) + c) :
    KeyedBy (fun j => j = 1 ∨ j = 3 ∨ j = 2) (oddFieldPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 3 ∨ j = 2) 3 (oddFieldPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, a] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX with hSRo
  set SCo := wordShift Acts Scol [x] 0 h0 hX with hSCo
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x] 0 h0 hX hX
  set β : WordIdx (pdim Φ σ) [x] → ZMod 2 := fun o => (fun j r => lam * π j r) (SRo.blk o) (SRo.idx o) with hβdef
  have k2 : ∀ l a b : ZMod 2, l * a = l * b + l * (a + b) := by decide
  have hβR : ∀ o r, SRo.live o = true →
      β (SRo.set o r) = β o + lam * (π (SRo.blk o) r + π (SRo.blk o) (SRo.idx o)) := fun o r hl => by
    simp only [hβdef, SRo.idx_set o r hl, SRo.blk_set o r]
    exact k2 _ _ _
  set K' := IdxShift.signDiag β * K with hK'
  have hK'a : ∀ o i, K' o i = sgn (β o) * K o i := fun o i => by
    simp only [hK', IdxShift.signDiag, Matrix.diagonal_mul]
  have hW' : ∀ i p q, JL.conj SRo.op i p q * K' = K' * (wordShift Acts Srow [z, a] 1 h1 hA).op i p q :=
    fun i p q => IdxShift.twist_comm_lin SRo π β lam wL hβR JL hWL hWiL K _ i p q (hW i p q)
  have hV' : ∀ i p q, JR.conj SCo.op i p q * K' = K' * (wordShift Acts Scol [z, a] 1 h1 hA).op i p q :=
    fun i p q => by
      rw [hK', ← Matrix.mul_assoc, IdxShift.conj_comm_signDiag_indep SRo SCo hInd (fun j r => lam * π j r) JR,
        Matrix.mul_assoc, hV i p q, Matrix.mul_assoc]
  have hnz' : ∀ o i, K' o i ≠ 0 → WordIn Qo [x] o ∧ WordIn Qi [z, a] i := fun o i h =>
    hnz o i (right_ne_zero_of_mul (by rwa [hK'a] at h))
  obtain ⟨hk1, hk2⟩ := oddField_keyedW crd Srow Scol JL JR z a x hA hX hsz hsa hsx hz rfl rfl h0 h1 hX hA K' hind
    hW' hV' Qo Qi hnz' hQR hQC βR βC hβ hkRx hkCx hkRa hkCa hbRx hbCx hbRa hbCa hinjx hinja hinjz fR gR fC gC
    hfRi hgRi hfCi hgCi htR htC htRi htCi
  have hK : (fun o i => K o i) = fun o i => sgn (β o) * K' o i := by
    funext o i
    rw [hK'a, ← mul_assoc, sgn_mul_self, one_mul]
  rw [hK]
  set φ : Fin 4 → Fin k × Fin k → ℂ := fun j P => if j = 1 then sgn (lam * (parI P.1 + c)) else 1 with hφ
  have hφ0 : ∀ j P, φ j P ≠ 0 := fun j P => by
    simp only [hφ]
    split_ifs <;> first | exact IdxShift.sgn_ne_zero _ | exact one_ne_zero
  have hc : ∀ o i, K' o i ≠ 0 → sgn (β o) = keyFactor (fun j : Fin 4 => j = 1 ∨ j = 3 ∨ j = 2) φ
      (fun j => oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i))) := fun o i h => by
    have hQo : Qo 0 x o.1 := (hnz' o i h).1.1
    have hR := htR o.1 hQo
    simp only [keyFactor, oddFieldPos_coords crd z a x hsz hsa hsx, Fin.prod_univ_four]
    simp [hφ, hR, hpR _ hQo]
    congr 1
    have k : ∀ l a c : ZMod 2, l * a = l * (a + c + c) := by decide
    exact k _ _ _
  exact ⟨hk1.mul_of_supp hφ0 _ hc, hk2.mul_of_supp _ hc⟩

/-- **The nonzero entries of an odd leaf with odd units through its implementer are keyed as those of an even odd
leaf** (Lemma 17.27): when after the block the images under `J` of the row units of its `X` act, with the sign
`(-1)^(λ (π_p + π_q))` of its line, as the column units with exchanged indices (`hW`), `J` is homogeneous of degree
`w`, and the parities of the row strand of the input read the parities of the indices up to a constant, as
`oddLeaf_keyedW`. -/
theorem oddLeaf_keyedW_par (J : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [z, x])
    (hi1 : 1 < wi.length) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (π : Blk → Fin B → ZMod 2) (lam : ZMod 2) (w : Blk → ZMod 2)
    (hWJ : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWiJ : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i)
    (hW : ∀ i p q, K * J.conj (fun j r s => (wordShift Acts Srow wi 1 hi1 hai).op j r s) i p q =
      sgn (lam * (π i p + π i q)) • (K * (wordShift Acts Scol wi 1 hi1 hai).op i q p))
    (Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qi wi i)
    (hQR : ∀ t r, Qi 1 x t → Qi 1 x ((Srow x hX).set t r))
    (βb : Blk) (hβ : ∀ t, Qi 1 x t → (Srow x hX).blk t = βb)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qi m x)) (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fC fR : Fin B → Fin k) (hfCi : Function.Injective fC) (hfRi : Function.Injective fR)
    (htR : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (parI : Fin k → ZMod 2) (c : ZMod 2)
    (hpR : ∀ t, Qi 1 x t → parI (fR ((Srow x hX).idx t)) = π ((Srow x hX).blk t) ((Srow x hX).idx t) + c) :
    KeyedBy (fun j => j = 1 ∨ j = 2) (oddLeafPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 2) 1 (oddLeafPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SRi := wordShift Acts Srow [z, x] 1 h1 hX with hSRi
  set SCi := wordShift Acts Scol [z, x] 1 h1 hX with hSCi
  have hInd : IdxShift.Indep SRi SCi := wordShift_indep_same Acts Srow Scol hind [z, x] 1 h1 hX hX
  set β : WordIdx (pdim Φ σ) [z, x] → ZMod 2 := fun i => (fun j r => lam * π j r) (SRi.blk i) (SRi.idx i) with hβdef
  have k2 : ∀ l a b : ZMod 2, l * a = l * b + l * (a + b) := by decide
  have hβR : ∀ o r, SRi.live o = true →
      β (SRi.set o r) = β o + lam * (π (SRi.blk o) r + π (SRi.blk o) (SRi.idx o)) := fun o r hl => by
    simp only [hβdef, SRi.idx_set o r hl, SRi.blk_set o r]
    exact k2 _ _ _
  set K' := K * IdxShift.signDiag β with hK'
  have hK'a : ∀ o i, K' o i = K o i * sgn (β i) := fun o i => by
    simp only [hK', IdxShift.signDiag, Matrix.mul_diagonal]
  have hss : ∀ e : ZMod 2, sgn e * sgn e = 1 := sgn_mul_self
  have hW' : ∀ i p q, K' * J.conj SRi.op i p q = K' * SCi.op i q p := fun i p q => by
    have hcm : SCi.op i q p * IdxShift.signDiag β = IdxShift.signDiag β * SCi.op i q p :=
      IdxShift.op_comm_signDiag_indep SRi SCi hInd (fun j r => lam * π j r) i q p
    rw [hK', Matrix.mul_assoc, IdxShift.signDiag_mul_conj_lin SRi π β lam w hβR J hWJ hWiJ i p q, Matrix.mul_smul,
      ← Matrix.mul_assoc, hW i p q, Matrix.smul_mul, smul_smul, hss, one_smul, Matrix.mul_assoc, hcm,
      ← Matrix.mul_assoc]
  have hnz' : ∀ o i, K' o i ≠ 0 → WordIn Qi [z, x] i := fun o i h =>
    hnz o i (left_ne_zero_of_mul (by rwa [hK'a] at h))
  obtain ⟨hk1, hk2⟩ := oddLeaf_keyedW crd Srow Scol J z x hX hsz hsx hz rfl rfl h1 hX K' hind hW' Qi hnz' hQR βb hβ
    hkRx hkCx hbRx hbCx hinjx hinjz fC fR hfCi hfRi htR htC
  have hK : (fun o i => K o i) = fun o i => sgn (β i) * K' o i := by
    funext o i
    rw [hK'a, mul_comm (K o i), ← mul_assoc, sgn_mul_self, one_mul]
  rw [hK]
  set φ : Fin 3 → Fin k × Fin k → ℂ := fun j P => if j = 2 then sgn (lam * (parI P.2 + c)) else 1 with hφ
  have hφ0 : ∀ j P, φ j P ≠ 0 := fun j P => by
    simp only [hφ]
    split_ifs <;> first | exact IdxShift.sgn_ne_zero _ | exact one_ne_zero
  have hc : ∀ o i, K' o i ≠ 0 → sgn (β i) = keyFactor (fun j : Fin 3 => j = 1 ∨ j = 2) φ
      (fun j => oddLeafPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i))) := fun o i h => by
    have hQi : Qi 1 x i.2.1 := (hnz' o i h).2.1
    have hR := htR i.2.1 hQi
    simp only [keyFactor, oddLeafPos_coords crd z x hsz hsx, Fin.prod_univ_three]
    simp [hφ, hR, hpR _ hQi]
    congr 1
    have k : ∀ l a c : ZMod 2, l * a = l * (a + c + c) := by decide
    exact k _ _ _
  exact ⟨hk1.mul_of_supp hφ0 _ hc, hk2.mul_of_supp _ hc⟩

/-- **The nonzero entries of a line exchange with odd units through its two implementers are keyed as those of an
even exchange** (Lemma 17.27): when the units of the `X` of the output carried by `JL` and `JR` commute with the
block against those of the input with the sign `(-1)^(λ (π p + π q))` of a line of parity `λ` (`hW`, `hV`), the
implementers are homogeneous, and the parities `parI` of the row and column strands of the output read the parities of
the indices up to constants: the diagonal sign `(-1)^(λ (π_row + π_col))` of the output makes the intertwining plain,
and it is a factor of the key positions. -/
theorem exch_keyedW_par_plain (b : Bool) (JL JR : UnitImpl Blk B) (x z : Fin n) (hX : Acts x) (hsx : s x = 4)
    (hsz : s z = 2) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x, z]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (π : Blk → Fin B → ZMod 2) (lam : ZMod 2) (wL wR : Blk → ZMod 2)
    (hWL : ∀ i r p, JL.W i r p ≠ 0 → π (JL.blk i) r = π i p + wL i)
    (hWiL : ∀ i q s, JL.Wi i q s ≠ 0 → π (JL.blk i) s = π i q + wL i)
    (hWR : ∀ i r p, JR.W i r p ≠ 0 → π (JR.blk i) r = π i p + wR i)
    (hWiR : ∀ i q s, JR.Wi i q s ≠ 0 → π (JR.blk i) s = π i q + wR i)
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      sgn (lam * (π i p + π i q)) • (K * (wordShift Acts Srow wi 1 hi1 hai).op i p q))
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      sgn (lam * (π i p + π i q)) • (K * (wordShift Acts Scol wi 1 hi1 hai).op i p q))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qo m z) ∧ TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = gC ((Scol x hX).idx t))
    (parI : Fin k → ZMod 2) (cR cC : ZMod 2)
    (hpR : ∀ t, Qo 0 x t → parI (fR ((Srow x hX).idx t)) = π ((Srow x hX).blk t) ((Srow x hX).idx t) + cR)
    (hpC : ∀ t, Qo 0 x t → parI (fC ((Scol x hX).idx t)) = π ((Scol x hX).blk t) ((Scol x hX).idx t) + cC) :
    KeyedBy (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (exchPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (if b then 2 else 1) (exchPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x, z] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x, z] 0 h0 hX with hSRo
  set SCo := wordShift Acts Scol [x, z] 0 h0 hX with hSCo
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x, z] 0 h0 hX hX
  set β : WordIdx (pdim Φ σ) [x, z] → ZMod 2 := fun o =>
    lam * (π (SRo.blk o) (SRo.idx o) + π (SCo.blk o) (SCo.idx o)) with hβdef
  have k2 : ∀ l a b c : ZMod 2, l * (a + c) = l * (b + c) + l * (a + b) := by decide
  have k3 : ∀ l a b c : ZMod 2, l * (c + a) = l * (c + b) + l * (a + b) := by decide
  have hβR : ∀ o r, SRo.live o = true →
      β (SRo.set o r) = β o + lam * (π (SRo.blk o) r + π (SRo.blk o) (SRo.idx o)) := fun o r hl => by
    simp only [hβdef, SRo.idx_set o r hl, hInd.idx_set' o r, SRo.blk_set o r, hInd.blk_set' o r]
    exact k2 _ _ _ _
  have hβC : ∀ o r, SCo.live o = true →
      β (SCo.set o r) = β o + lam * (π (SCo.blk o) r + π (SCo.blk o) (SCo.idx o)) := fun o r hl => by
    simp only [hβdef, SCo.idx_set o r hl, hInd.idx_set o r, SCo.blk_set o r, hInd.blk_set o r]
    exact k3 _ _ _ _
  set K' := IdxShift.signDiag β * K with hK'
  have hK'a : ∀ o i, K' o i = sgn (β o) * K o i := fun o i => by
    simp only [hK', IdxShift.signDiag, Matrix.diagonal_mul]
  have hW' : ∀ i p q, JL.conj SRo.op i p q * K' = K' * (wordShift Acts Srow [z, x] 1 h1 hX).op i p q :=
    fun i p q => IdxShift.twist_comm_lin SRo π β lam wL hβR JL hWL hWiL K _ i p q (hW i p q)
  have hV' : ∀ i p q, JR.conj SCo.op i p q * K' = K' * (wordShift Acts Scol [z, x] 1 h1 hX).op i p q :=
    fun i p q => IdxShift.twist_comm_lin SCo π β lam wR hβC JR hWR hWiR K _ i p q (hV i p q)
  have hnz' : ∀ o i, K' o i ≠ 0 → WordIn Qo [x, z] o ∧ WordIn Qi [z, x] i := fun o i h =>
    hnz o i (right_ne_zero_of_mul (by rwa [hK'a] at h))
  obtain ⟨hk1, hk2⟩ := exch_keyedW (gr := gr) crd Srow Scol b JL JR x z hX hsx hsz hz rfl rfl h0 h1 hX hX K' hind hW'
    hV' Qo Qi
    hnz' hQR hQC βR βC hβ hkRx hkCx hunit hbRx hbCx hinjx hinjz fR gR fC gC hfRi hgRi hfCi hgCi htR htC htRi htCi
  have hK : (fun o i => K o i) = fun o i => sgn (β o) * K' o i := by
    funext o i
    rw [hK'a, ← mul_assoc, sgn_mul_self, one_mul]
  rw [hK]
  set φ : Fin 6 → Fin k × Fin k → ℂ := fun j P =>
    if j = 0 then sgn (lam * (parI P.1 + cR)) else if j = 3 then sgn (lam * (parI P.1 + cC)) else 1 with hφ
  have hφ0 : ∀ j P, φ j P ≠ 0 := fun j P => by
    simp only [hφ]
    split_ifs <;> first | exact IdxShift.sgn_ne_zero _ | exact one_ne_zero
  have hc : ∀ o i, K' o i ≠ 0 → sgn (β o) = keyFactor (fun j : Fin 6 => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) φ
      (fun j => exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i))) := fun o i h => by
    have hQo : Qo 0 x o.1 := (hnz' o i h).1.1
    have hR := htR o.1 hQo
    have hC := htC o.1 hQo
    simp only [keyFactor, exchPos_coords crd x z hsx hsz, Fin.prod_univ_six]
    cases b
    all_goals
      simp [hφ, hR, hC, hpR _ hQo, hpC _ hQo]
      simp only [← sgn_add]
      congr 1
      have k : ∀ l A C e f : ZMod 2, l * (A + C) = l * (A + e + e) + l * (C + f + f) := by decide
      exact k _ _ _ _ _
  exact ⟨hk1.mul_of_supp hφ0 _ hc, hk2.mul_of_supp _ hc⟩

/-- **The crossings of a line on zero slots carry no sign**: on a word whose first letter has two strands at the zero
slot, a strand parity vanishing at the zero slot gives the sign one to the crossings of a line exchange. -/
theorem exchSg_eq_one_of_line {Kf : Type} [CommRing Kf] (par : Fin sd → ZMod 2) (z : Fin n) (hsz : s z = 2)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) (hp0 : ∀ g, par (crd (g, 0)) = 0) (w : List (Fin n))
    (hw : ∃ rest, w = z :: rest) (i : WordIdx (pdim Φ σ) w) :
    exchSg (K := Kf) par (toListS s w (tupCoords Φ σ crd s gr tup w i)) = 1 := by
  obtain ⟨rest, rfl⟩ := hw
  rw [toListS_tupCoords_cons, ofFn_of_eq_two hsz]
  simp only [exchSg, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, hz, hp0, zero_mul, bitSign_zero,
    mul_one]

end PortsPar

section CutRoles
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)

open scoped Notation.PΦ_2_strands Notation.CoreT Notation.MTup Notation.GPt Notation.GPg

variable (hexM : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hL : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)
  (hliveA : ∀ s : Fin (pdim PΦ (someL σ') (ρ.letter .even)), liveT P gg σ' liveI (ρ.letter .even) s = true)
  (hptXlive : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → liveT P gg σ' liveI (ρ.letter (.odd b)) s = true)
  (blkXv : Bool → Fin d → Blk × Blk)
  (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coreT P gg σ' fam blkX multX (ρ.letter (.odd b)) s).2.2.1 = blkXv b v)

open scoped Notation.CutRow Notation.CutCol Notation.MFr Notation.WO Notation.WI Notation.FA

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k) (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).1)
  (hptXl : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
    coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s = coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s')
  (hXr : ∀ b v i r s, letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)))
  (hXc : ∀ b v i r s, letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)))

open scoped Notation.RowL Notation.ColL Notation.RowPt Notation.ColPt Notation.PtL Notation.SRA Notation.SCA
  Notation.SRX Notation.SCX Notation.TIP Notation.KRA Notation.KCA Notation.KRX Notation.KCX Notation.SHR Notation.SHC
  Notation.TCM

variable (Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hPgl : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hPgR : ∀ i r s x v, letterOps (ActsT ρ) CutRow i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutRow i r s x)
  (hPgC : ∀ i r s x v, letterOps (ActsT ρ) CutCol i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutCol i r s x)

open scoped Notation.EKl

variable (π : Blk → Fin B → ZMod 2) (Γc : ∀ x : Fin T.letters, Fin (pdim PΦ (someL σ') x) → ZMod 2)
  (hΓt : ∀ x v, gradingOp (Γc x) * GPt x v = GPt x v * gradingOp (Γc x))
  (hΓg : ∀ x v, gradingOp (Γc x) * Pg x v = Pg x v * gradingOp (Γc x))

include hexM hinjA hinjX hL hR hptXl hXr hXc hPgl hPgR hPgC hΓt hΓg in
/-- **An edge with odd units through an implementer on the row slots of its output** (Lemma 17.20): when its coupon
family carries the right units of its input, the indices exchanged, to the images under `J` of the left units of its
output times the power `π_p + π_q` of the parity operator, with the sign of the supertranspose, in the gauge, its
block carries the units of the column slot of the input, with that sign, to the images under `J` of the units of the
row slot of the output times the power of the diagonal sign of the coordinate parity at the slot. -/
theorem edge_comm_implRow_par (k : CompiledRole N W) (J : UnitImpl Blk B) (τ : Config d) (l : J₀) (m m' : ℕ)
    (hm : m < (WO k).length) (hm' : m' < (WI k).length) (ho : ActsT ρ (WO k)[m]) (hi : ActsT ρ (WI k)[m'])
    (i : Blk) (p q : Fin B)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs),
      shapeAt PΦ (someL σ') (fun x a b => sgn (π i p * (π i p + π i q)) • (gUnits gg σ' (unitConjF J ML) i p q x a b *
          colBlocks PΦ (someL σ') (parDiag Γc (π i p + π i q)) x a b)) (WO k) m l (EKl k τ l) *
          (FA k) z r l (EKl k τ l) =
        (FA k) z r l (EKl k τ l) * shapeAt PΦ (someL σ') (gUnits gg σ' MR i q p) (WI k) m' l (EKl k τ l)) :
    J.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO k) m hm ho).op j r s) i p q *
        posOp (WO k) (PosFam.single m (parDiag Γc (π i p + π i q))) *
        guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l =
      sgn (π i p * (π i p + π i q)) • (guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        (wordShift (ActsT ρ) CutCol (WI k) m' hm' hi).op i p q) := by
  set sg := sgn (π i p * (π i p + π i q)) with hsg
  set D := parDiag Γc (π i p + π i q) with hD
  set Lo : ∀ x : Fin T.letters, Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ :=
    fun x => ∑ rs : Fin B × Fin B, (sg * (J.W i rs.1 p * J.Wi i q rs.2)) •
      (letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2 x * D x) with hLo
  have hDl := parDiag_labels (Φ := PΦ) (σ := someL σ') Γc (π i p + π i q)
  have hLl : ∀ x s s', Lo x s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
    intro x s s' h
    simp only [hLo, Matrix.sum_apply] at h
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hrs
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hrs)
    exact ((RowL (J.blk i) rs.1 rs.2) x s t (left_ne_zero_of_mul ht)).trans
      (hDl x t s' (right_ne_zero_of_mul ht))
  have hDt : ∀ x v, D x * GPt x v = GPt x v * D x := fun x v => parDiag_comm Γc _ x _ (hΓt x v)
  have hDg : ∀ x v, D x * Pg x v = Pg x v * D x := fun x v => parDiag_comm Γc _ x _ (hΓg x v)
  have hLt : ∀ x v, Lo x * GPt x v = GPt x v * Lo x := fun x v => by
    have hr : ∀ r s, letterOps (ActsT ρ) CutRow (J.blk i) r s x * GPt x v =
        GPt x v * letterOps (ActsT ρ) CutRow (J.blk i) r s x := fun r s => (RowPt (J.blk i) r s) x v
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hDt x v]
    simp only [← Matrix.mul_assoc, hr]
  have hLg : ∀ x v, Lo x * Pg x v = Pg x v * Lo x := fun x v => by
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hDg x v]
    simp only [← Matrix.mul_assoc, hPgR (J.blk i) _ _ x v]
  set H' : ∀ x : Fin T.letters, ∀ a b : J₀, Matrix (R.Idx (.letter (someL σ' x)) a b)
      (R.Idx (.letter (someL σ' x)) a b) ℂ := fun x a b => sg • (gUnits gg σ' (unitConjF J ML) i p q x a b *
        colBlocks PΦ (someL σ') D x a b) with hH'
  have hcol : colBlocks PΦ (someL σ') Lo (WO k)[m] = H' (WO k)[m] := by
    funext a b
    have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2)
        (WO k)[m] a b = gUnits gg σ' ML (J.blk i) rs.1 rs.2 (WO k)[m] a b := fun rs =>
      congrFun (congrFun (colBlocks_cutRow_eq ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL
        (J.blk i) rs.1 rs.2 _ ho) a) b
    have eD : ∀ rs : Fin B × Fin B, (letterCol PΦ (someL σ') (WO k)[m] a b)ᴴ *
        (letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2 (WO k)[m] * D (WO k)[m]) *
        letterCol PΦ (someL σ') (WO k)[m] a b =
          gUnits gg σ' ML (J.blk i) rs.1 rs.2 (WO k)[m] a b * colBlocks PΦ (someL σ') D (WO k)[m] a b := fun rs => by
      rw [← e rs]
      simp only [colBlocks]
      rw [Matrix.mul_assoc _ _ (letterCol PΦ (someL σ') _ a b), Matrix.mul_assoc (letterOps _ _ _ _ _ _),
        mul_letterCol_of_labels PΦ (someL σ') _ (D _) (hDl _) a b]
      simp only [Matrix.mul_assoc]
    simp only [colBlocks] at eD ⊢
    simp only [hH', hLo, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, eD]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_smul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΨ := guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl k τ l Lo _ hLl (ColL i p q) hLt hLg (ColPt i p q)
    (hPgC i p q) m m' (by
      rw [shapeAt_congr PΦ (someL σ') _ _ _ m hm hcol, SHC i p q _ m' hm' hi]
      exact hF _ _)
  rw [posOp_single_op (ActsT ρ) CutCol i p q _ m' hm' hi, hLo,
    posOp_single_sum (fun rs : Fin B × Fin B => sg * (J.W i rs.1 p * J.Wi i q rs.2))
      (fun rs x => letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2 x * D x) _ m hm] at hΨ
  simp only [posOp_single_mul, posOp_single_op (ActsT ρ) CutRow _ _ _ _ m hm ho] at hΨ
  rw [← hΨ]
  have hss : sg * sg = 1 := by
    rw [hsg, ← sgn_add]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [h2, sgn_zero]
  unfold UnitImpl.conj
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, hss, one_mul]

include hexM hinjA hinjX hL hR hptXl hXr hXc hPgl hPgR hPgC hΓt hΓg in
/-- **An edge with odd units through an implementer on the column slots of its output** (Lemma 17.20): when its coupon
family carries the left units of its input, the indices exchanged, to the images under `J` of the right units of its
output times the power `π_q + π_p` of the parity operator, with the sign of the supertranspose, in the gauge, its
block carries the units of the row slot of the input, with that sign, to the images under the transposed implementer
of the units of the column slot of the output times the power of the diagonal sign of the coordinate parity at the
slot. -/
theorem edge_comm_implCol_par (k : CompiledRole N W) (J : UnitImpl Blk B) (τ : Config d) (l : J₀) (m m' : ℕ)
    (hm : m < (WO k).length) (hm' : m' < (WI k).length) (ho : ActsT ρ (WO k)[m]) (hi : ActsT ρ (WI k)[m'])
    (i : Blk) (p q : Fin B)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs),
      shapeAt PΦ (someL σ') (fun x a b => sgn (π i q * (π i q + π i p)) • (gUnits gg σ' (unitConjF J MR) i q p x a b *
          colBlocks PΦ (someL σ') (parDiag Γc (π i q + π i p)) x a b)) (WO k) m l (EKl k τ l) *
          (FA k) z r l (EKl k τ l) =
        (FA k) z r l (EKl k τ l) * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI k) m' l (EKl k τ l)) :
    J.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO k) m hm ho).op j r s) i p q *
        posOp (WO k) (PosFam.single m (parDiag Γc (π i q + π i p))) *
        guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l =
      sgn (π i q * (π i q + π i p)) • (guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        (wordShift (ActsT ρ) CutRow (WI k) m' hm' hi).op i p q) := by
  set sg := sgn (π i q * (π i q + π i p)) with hsg
  set D := parDiag Γc (π i q + π i p) with hD
  set Lo : ∀ x : Fin T.letters, Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ :=
    fun x => ∑ rs : Fin B × Fin B, (sg * (J.W i rs.1 q * J.Wi i p rs.2)) •
      (letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1 x * D x) with hLo
  have hDl := parDiag_labels (Φ := PΦ) (σ := someL σ') Γc (π i q + π i p)
  have hLl : ∀ x s s', Lo x s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
    intro x s s' h
    simp only [hLo, Matrix.sum_apply] at h
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hrs
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hrs)
    exact ((ColL (J.blk i) rs.2 rs.1) x s t (left_ne_zero_of_mul ht)).trans
      (hDl x t s' (right_ne_zero_of_mul ht))
  have hDt : ∀ x v, D x * GPt x v = GPt x v * D x := fun x v => parDiag_comm Γc _ x _ (hΓt x v)
  have hDg : ∀ x v, D x * Pg x v = Pg x v * D x := fun x v => parDiag_comm Γc _ x _ (hΓg x v)
  have hLt : ∀ x v, Lo x * GPt x v = GPt x v * Lo x := fun x v => by
    have hr : ∀ r s, letterOps (ActsT ρ) CutCol (J.blk i) r s x * GPt x v =
        GPt x v * letterOps (ActsT ρ) CutCol (J.blk i) r s x := fun r s => (ColPt (J.blk i) r s) x v
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hDt x v]
    simp only [← Matrix.mul_assoc, hr]
  have hLg : ∀ x v, Lo x * Pg x v = Pg x v * Lo x := fun x v => by
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hDg x v]
    simp only [← Matrix.mul_assoc, hPgC (J.blk i) _ _ x v]
  set H' : ∀ x : Fin T.letters, ∀ a b : J₀, Matrix (R.Idx (.letter (someL σ' x)) a b)
      (R.Idx (.letter (someL σ' x)) a b) ℂ := fun x a b => sg • (gUnits gg σ' (unitConjF J MR) i q p x a b *
        colBlocks PΦ (someL σ') D x a b) with hH'
  have hcol : colBlocks PΦ (someL σ') Lo (WO k)[m] = H' (WO k)[m] := by
    funext a b
    have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1)
        (WO k)[m] a b = gUnits gg σ' MR (J.blk i) rs.1 rs.2 (WO k)[m] a b := fun rs =>
      congrFun (congrFun (colBlocks_cutCol_eq ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR
        (J.blk i) rs.2 rs.1 _ ho) a) b
    have eD : ∀ rs : Fin B × Fin B, (letterCol PΦ (someL σ') (WO k)[m] a b)ᴴ *
        (letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1 (WO k)[m] * D (WO k)[m]) *
        letterCol PΦ (someL σ') (WO k)[m] a b =
          gUnits gg σ' MR (J.blk i) rs.1 rs.2 (WO k)[m] a b * colBlocks PΦ (someL σ') D (WO k)[m] a b := fun rs => by
      rw [← e rs]
      simp only [colBlocks]
      rw [Matrix.mul_assoc _ _ (letterCol PΦ (someL σ') _ a b), Matrix.mul_assoc (letterOps _ _ _ _ _ _),
        mul_letterCol_of_labels PΦ (someL σ') _ (D _) (hDl _) a b]
      simp only [Matrix.mul_assoc]
    simp only [colBlocks] at eD ⊢
    simp only [hH', hLo, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, eD]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_smul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΨ := guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl k τ l Lo _ hLl (RowL i p q) hLt hLg (RowPt i p q)
    (hPgR i p q) m m' (by
      rw [shapeAt_congr PΦ (someL σ') _ _ _ m hm hcol, SHR i p q _ m' hm' hi]
      exact hF _ _)
  rw [posOp_single_op (ActsT ρ) CutRow i p q _ m' hm' hi, hLo,
    posOp_single_sum (fun rs : Fin B × Fin B => sg * (J.W i rs.1 q * J.Wi i p rs.2))
      (fun rs x => letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1 x * D x) _ m hm] at hΨ
  simp only [posOp_single_mul, posOp_single_op (ActsT ρ) CutCol _ _ _ _ m hm ho] at hΨ
  rw [← hΨ]
  have hss : sg * sg = 1 := by
    rw [hsg, ← sgn_add]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [h2, sgn_zero]
  unfold UnitImpl.conj UnitImpl.tr
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, hss, one_mul, Matrix.transpose_apply, Matrix.transpose_apply, mul_comm (J.Wi i p s)]

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hΓt hΓg in
/-- **The nonzero entries of the block of an edge with odd units through its two implementers, with the signs of its
crossings, are keyed at the reversal pairs and the carrier, with rank one at the reversal pairs**
(Lemmas 17.20 and 17.27): when its coupon family carries the units of its input to the images under
`JΨ` and `JΦ` of the units of its
output times the powers of the parity operator with the sign of the supertranspose (`hF`), is even (`hFev`), the
implementers are homogeneous for `π` of degrees `wR`, `wC`, the coordinate parity of the typed `X` is that of its two
indices and a parity `mT` kept by the slots (`hΓ`, `hmR`, `hmC`), and the strand parities read `π` on the row and
column strands, zero on the unit strand and `mT` on the multiplicity strand. -/
theorem edge_hkW_par [Fintype Blk] (κ : Lp.K →+* ℂ) (b : Bool) (JΨ JΦ : UnitImpl Blk B)
    (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀) (wR wC : Blk → ZMod 2)
    (hWΨ : ∀ i r p, JΨ.W i r p ≠ 0 → π (JΨ.blk i) r = π i p + wR i)
    (hWiΨ : ∀ i q s, JΨ.Wi i q s ≠ 0 → π (JΨ.blk i) s = π i q + wR i)
    (hWΦ : ∀ i r p, JΦ.W i r p ≠ 0 → π (JΦ.blk i) r = π i p + wC i)
    (hWiΦ : ∀ i q s, JΦ.Wi i q s ≠ 0 → π (JΦ.blk i) s = π i q + wC i)
    (parI : Fin n → ZMod 2)
    (hΓ : ∀ t, Γc (ρ.letter (.odd b)) t = π ((CutRow (ρ.letter (.odd b)) (Or.inr ⟨b, rfl⟩)).blk t)
    ((CutRow (ρ.letter (.odd b)) (Or.inr ⟨b, rfl⟩)).idx t) +
      π ((CutCol (ρ.letter (.odd b)) (Or.inr ⟨b, rfl⟩)).blk t) ((CutCol (ρ.letter (.odd b)) (Or.inr ⟨b, rfl⟩)).idx t) +
        parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
          ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩))
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (π i p * (π i p + π i q)) • (gUnits gg σ' (unitConjF JΨ ML) i p q x a b *
          colBlocks PΦ (someL σ') (parDiag Γc (π i p + π i q)) x a b)) (WO (.edge b)) 0 l
            (EKl (.edge b) (v, v₁, v₂) l) * (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) =
          (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i q p) (WI (.edge b)) 0 l (EKl (.edge b) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ')
        (fun x a b => sgn (π i q * (π i q + π i p)) • (gUnits gg σ' (unitConjF JΦ MR) i q p x a b *
          colBlocks PΦ (someL σ') (parDiag Γc (π i q + π i p)) x a b)) (WO (.edge b)) 0 l
            (EKl (.edge b) (v, v₁, v₂) l) * (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) =
          (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.edge b)) 0 l (EKl (.edge b) (v, v₁, v₂) l))
    (hFev : ∀ (z : List (Fin d)) (r : TagRefs),
      shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (parDiag Γc 1)) (WO (.edge b)) 0 l
          (EKl (.edge b) (v, v₁, v₂) l) * (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) =
        (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (parDiag Γc 1)) (WI (.edge b)) 0 l
            (EKl (.edge b) (v, v₁, v₂) l))
    (par : Fin sd → ZMod 2) (hpar : ∀ g j, par (crd (g, j)) = parI j)
    (hpE : ∀ l' j r, parI (encE (l', j, r)) = π j r)
    (hpU : ∀ t, PortSet ρ PΦ σ' GPt 1 (fun _ => v) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)) 0
        (ρ.letter (.odd b)) t →
      parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
        ⟨if b then 1 else 2, by have := sOf_odd ρ b; split <;> omega⟩) = 0) :
    KeyedBy (cutEdgeKeys b) (edgePos crd)
        (fun o i => κ (edgeSign par (tupStrands crd MFr MTup i)) *
          guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) ∧
      KeysSep (cutEdgeKeys b) (if b then 2 else 1) (edgePos crd)
        (fun o i => κ (edgeSign par (tupStrands crd MFr MTup i)) *
          guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l with hGdef
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  set mT : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))) → ZMod 2 := fun t =>
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
      ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩) with hmT
  have hc0 : (⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩ : Fin (sOf ρ (ρ.letter (.odd b)))) ≠
      ⟨0, by rw [sOf_odd]; omega⟩ := by cases b <;> simp
  have hc3 : (⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩ : Fin (sOf ρ (ρ.letter (.odd b)))) ≠
      ⟨3, by rw [sOf_odd]; omega⟩ := by cases b <;> simp
  have hmR : ∀ t r, mT ((CutRow (ρ.letter (.odd b)) (Or.inr ⟨b, rfl⟩)).set t r) = mT t := fun t r => by
    simp only [hmT]
    rw [(KRX b hX) t r _ hc0]
  have hmC : ∀ t r, mT ((CutCol (ρ.letter (.odd b)) (Or.inr ⟨b, rfl⟩)).set t r) = mT t := fun t r => by
    simp only [hmT]
    rw [(KCX b hX) t r _ hc3]
  have hwo := edge_output ρ b
  have hwi := edge_input ρ b
  have ho0 : 0 < (WO (.edge b)).length := by rw [hwo]; simp
  have hi0 : 0 < (WI (.edge b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.edge b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hai0 : ActsT ρ (WI (.edge b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  have hW := fun i p q => edge_comm_implRow_par ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX
    ML MR Fam hexM hinjA hinjX hL hR hptXl hXr hXc Pg hPgl hPgR hPgC π Γc hΓt hΓg (.edge b) JΨ (v, v₁, v₂) l 0 0
    ho0 hi0 hao0 hai0 i p q (fun z r => (hF z r i p q).1)
  have hV := fun i p q => edge_comm_implCol_par ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX
    ML MR Fam hexM hinjA hinjX hL hR hptXl hXr hXc Pg hPgl hPgR hPgC π Γc hΓt hΓg (.edge b) JΦ (v, v₁, v₂) l 0 0
    ho0 hi0 hao0 hai0 i p q (fun z r => (hF z r i p q).2)
  have hev : posOp (WO (.edge b)) (PosFam.single 0 (parDiag Γc 1)) * G =
      G * posOp (WI (.edge b)) (PosFam.single 0 (parDiag Γc 1)) :=
    guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.edge b) (v, v₁, v₂) l _ _
      (parDiag_labels (Φ := PΦ) (σ := someL σ') Γc 1) (parDiag_labels (Φ := PΦ) (σ := someL σ') Γc 1)
      (fun x v => parDiag_comm Γc _ x _ (hΓt x v)) (fun x v => parDiag_comm Γc _ x _ (hΓg x v))
      (fun x v => parDiag_comm Γc _ x _ (hΓt x v)) (fun x v => parDiag_comm Γc _ x _ (hΓg x v)) 0 0 (hFev _ _)
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)) 0
      (ρ.letter (.odd b)) t → (CoreT _ t).2.2.1 = blkXv b v₁ := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht
  exact edge_keyedW_par crd CutRow CutCol κ b JΨ JΦ (ρ.letter (.odd b)) hX (sOf_odd ρ b) hwo hwi ho0 hi0 hao0 hai0 G
    (fun y h h' => cut_indep ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX y h h') π wR wC
    hWΨ hWiΨ hWΦ hWiΦ Γc mT hΓ hmR hmC hW hV hev
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)))
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)))
    (fun o i h => ports_one_one ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) _ _ hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩)))) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))) _) l o i h)
    (fun t r ht => portSet_cutRow_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr 1 _ _
      0 _ hX t r ht)
    (fun t r ht => portSet_cutCol_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXc 1 _ _
      0 _ hX t r ht)
    (blkXv b v₁).1 (blkXv b v₁).2 (fun t ht => ⟨congrArg Prod.fst (hbl t ht), congrArg Prod.snd (hbl t ht)⟩)
    (KRX b hX) (KCX b hX)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t t' _ rfl)
    (fun m => ⟨SRX b hX _ _ _ m, SRX b hX _ _ _ m⟩) (fun m => ⟨SCX b hX _ _ _ m, SCX b hX _ _ _ m⟩)
    (fun m => ⟨TIP _ _ _ _ m, TIP _ _ _ _ m⟩)
    (fun r => encE (l, (blkXv b v₁).1, r)) (fun r => encE (EKl (.edge b) (v, v₁, v₂) l, (blkXv b v).2, r))
    (fun r => encE (EKl (.edge b) (v, v₁, v₂) l, (blkXv b v₁).2, r)) (fun r => encE (l, (blkXv b v).1, r))
    (encE_label_injective encE l _) (encE_label_injective encE _ _) (encE_label_injective encE _ _)
    (encE_label_injective encE l _)
    (fun t ht => portSet_tupT_rowX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 1 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_colX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 1 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_colX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 1 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_rowX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 1 _ _ 0 t ht _ rfl)
    parI par hpar 0 0 0
    (fun t ht => by
      rw [hpE, add_zero]
      exact congrArg (fun j => π j _)
        (congrArg Prod.snd (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht)).symm)
    (fun t ht => by
      rw [hpE, add_zero]
      exact congrArg (fun j => π j _)
        (congrArg Prod.fst (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht)).symm)
    hpU fun t _ => (add_zero _).symm

include hexM hinjA hinjX hL hptXl hXr hPgl hPgR in
/-- **A guarded role through an implementer on the row slots, with a sign** (Lemma 17.27): when its coupon
family, at
the label of its left face and the end of its input, carries the left units of the letter at the position `m'` of its
input to the images under `J` of the left units of the letter at the position `m` of its output, in the gauge, its
block carries the units of the row slot of the input to the images under `J` of the units of the row slot of the
output, with the sign. -/
theorem guard_comm_implRow_sgn (k : CompiledRole N W) (J : UnitImpl Blk B) (τ : Config d) (l : J₀) (m m' : ℕ)
    (hm : m < (WO k).length) (hm' : m' < (WI k).length) (ho : ActsT ρ (WO k)[m]) (hi : ActsT ρ (WI k)[m'])
    (i : Blk) (p q : Fin B) (sg : ℂ) (hss : sg * sg = 1)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs),
      shapeAt PΦ (someL σ') (fun x a b => sg • gUnits gg σ' (unitConjF J ML) i p q x a b) (WO k) m l (EKl k τ l) *
          (FA k) z r l (EKl k τ l) =
        (FA k) z r l (EKl k τ l) * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI k) m' l (EKl k τ l)) :
    J.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO k) m hm ho).op j r s) i p q *
        guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l =
      sg • (guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        (wordShift (ActsT ρ) CutRow (WI k) m' hm' hi).op i p q) := by
  set Lo : ∀ x : Fin T.letters, Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ :=
    fun x => ∑ rs : Fin B × Fin B, (sg * (J.W i rs.1 p * J.Wi i q rs.2)) •
      letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2 x
    with hLo
  have hLl : ∀ x s s', Lo x s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
    intro x s s' h
    simp only [hLo, Matrix.sum_apply] at h
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at hrs
    exact (RowL (J.blk i) rs.1 rs.2) x s s' (right_ne_zero_of_mul hrs)
  have hLt : ∀ x v, Lo x * GPt x v = GPt x v * Lo x := fun x v => by
    have hr : ∀ r s, letterOps (ActsT ρ) CutRow (J.blk i) r s x * GPt x v =
        GPt x v * letterOps (ActsT ρ) CutRow (J.blk i) r s x := fun r s => (RowPt (J.blk i) r s) x v
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hr]
  have hLg : ∀ x v, Lo x * Pg x v = Pg x v * Lo x := fun x v => by
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hPgR (J.blk i) _ _ x v]
  have hcol : colBlocks PΦ (someL σ') Lo (WO k)[m] =
      fun a b => sg • gUnits gg σ' (unitConjF J ML) i p q (WO k)[m] a b := by
    funext a b
    have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2)
        (WO k)[m] a b = gUnits gg σ' ML (J.blk i) rs.1 rs.2 (WO k)[m] a b := fun rs =>
      congrFun (congrFun (colBlocks_cutRow_eq ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL
        (J.blk i) rs.1 rs.2 _ ho) a) b
    simp only [colBlocks] at e ⊢
    simp only [hLo, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_smul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΨ := guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl k τ l Lo _ hLl (RowL i p q) hLt hLg (RowPt i p q)
    (hPgR i p q) m m' (by
      rw [shapeAt_congr PΦ (someL σ') _ (fun x a b => sg • gUnits gg σ' (unitConjF J ML) i p q x a b) _ m hm hcol,
        SHR i p q _ m' hm' hi]
      exact hF _ _)
  rw [posOp_single_op (ActsT ρ) CutRow i p q _ m' hm' hi, hLo,
    posOp_single_sum (fun rs : Fin B × Fin B => sg * (J.W i rs.1 p * J.Wi i q rs.2))
      (fun rs => letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2) _ m hm] at hΨ
  simp only [posOp_single_op (ActsT ρ) CutRow _ _ _ _ m hm ho] at hΨ
  rw [← hΨ]
  unfold UnitImpl.conj
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, hss, one_mul]

include hexM hinjA hinjX hR hptXl hXc hPgl hPgC in
/-- **A guarded role through an implementer on the column slots, with a sign** (Lemma 17.27): when its
coupon family,
at the label of its left face and the end of its input, carries the right units of the letter at the position `m'` of
its input to the images under `J` of the right units of the letter at the position `m` of its output, in the gauge,
its block carries the units of the column slot of the input to the images under the transposed implementer of the
units of the column slot of the output, with the sign. -/
theorem guard_comm_implCol_sgn (k : CompiledRole N W) (J : UnitImpl Blk B) (τ : Config d) (l : J₀) (m m' : ℕ)
    (hm : m < (WO k).length) (hm' : m' < (WI k).length) (ho : ActsT ρ (WO k)[m]) (hi : ActsT ρ (WI k)[m'])
    (i : Blk) (p q : Fin B) (sg : ℂ) (hss : sg * sg = 1)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs),
      shapeAt PΦ (someL σ') (fun x a b => sg • gUnits gg σ' (unitConjF J MR) i q p x a b) (WO k) m l (EKl k τ l) *
          (FA k) z r l (EKl k τ l) =
        (FA k) z r l (EKl k τ l) * shapeAt PΦ (someL σ') (gUnits gg σ' MR i q p) (WI k) m' l (EKl k τ l)) :
    J.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO k) m hm ho).op j r s) i p q *
        guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l =
      sg • (guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        (wordShift (ActsT ρ) CutCol (WI k) m' hm' hi).op i p q) := by
  set Lo : ∀ x : Fin T.letters, Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ :=
    fun x => ∑ rs : Fin B × Fin B, (sg * (J.W i rs.1 q * J.Wi i p rs.2)) •
      letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1 x
    with hLo
  have hLl : ∀ x s s', Lo x s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
    intro x s s' h
    simp only [hLo, Matrix.sum_apply] at h
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at hrs
    exact (ColL (J.blk i) rs.2 rs.1) x s s' (right_ne_zero_of_mul hrs)
  have hLt : ∀ x v, Lo x * GPt x v = GPt x v * Lo x := fun x v => by
    have hr : ∀ r s, letterOps (ActsT ρ) CutCol (J.blk i) r s x * GPt x v =
        GPt x v * letterOps (ActsT ρ) CutCol (J.blk i) r s x := fun r s => (ColPt (J.blk i) r s) x v
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hr]
  have hLg : ∀ x v, Lo x * Pg x v = Pg x v * Lo x := fun x v => by
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hPgC (J.blk i) _ _ x v]
  have hcol : colBlocks PΦ (someL σ') Lo (WO k)[m] =
      fun a b => sg • gUnits gg σ' (unitConjF J MR) i q p (WO k)[m] a b := by
    funext a b
    have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1)
        (WO k)[m] a b = gUnits gg σ' MR (J.blk i) rs.1 rs.2 (WO k)[m] a b := fun rs =>
      congrFun (congrFun (colBlocks_cutCol_eq ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR
        (J.blk i) rs.2 rs.1 _ ho) a) b
    simp only [colBlocks] at e ⊢
    simp only [hLo, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_smul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΨ := guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl k τ l Lo _ hLl (ColL i p q) hLt hLg (ColPt i p q)
    (hPgC i p q) m m' (by
      rw [shapeAt_congr PΦ (someL σ') _ (fun x a b => sg • gUnits gg σ' (unitConjF J MR) i q p x a b) _ m hm hcol,
        SHC i p q _ m' hm' hi]
      exact hF _ _)
  rw [posOp_single_op (ActsT ρ) CutCol i p q _ m' hm' hi, hLo,
    posOp_single_sum (fun rs : Fin B × Fin B => sg * (J.W i rs.1 q * J.Wi i p rs.2))
      (fun rs => letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1) _ m hm] at hΨ
  simp only [posOp_single_op (ActsT ρ) CutCol _ _ _ _ m hm ho] at hΨ
  rw [← hΨ]
  unfold UnitImpl.conj UnitImpl.tr
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, hss, one_mul, Matrix.transpose_apply, Matrix.transpose_apply, mul_comm (J.Wi i p s)]

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC in
/-- **The nonzero entries of the block of a line exchange with odd units through its two implementers are keyed at the
row and the column of its `X` and the carrier, with rank one at the row and the column** (Lemma 17.27), when its
coupon family carries the left and the right units of the `X` of its input to the images under `JL` and `JR` of those
of its output with the sign `(-1)^(λ (π_p + π_q))` (`hF`), the implementers are homogeneous of degrees `wL`, `wR`, the
strand parities read `π` on the row and column strands and zero on the unit strand, and the projectors of the tags of
a typed `X` lie on one pair of blocks (`hptXblk`). -/
theorem exch_hkW_plain [Fintype Blk] (ℓ : LineLetter N) (b : Bool) (JL JR : UnitImpl Blk B)
    (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀)
    (lam : ZMod 2) (wL wR : Blk → ZMod 2)
    (hWL : ∀ i r p, JL.W i r p ≠ 0 → π (JL.blk i) r = π i p + wL i)
    (hWiL : ∀ i q s, JL.Wi i q s ≠ 0 → π (JL.blk i) s = π i q + wL i)
    (hWR : ∀ i r p, JR.W i r p ≠ 0 → π (JR.blk i) r = π i p + wR i)
    (hWiR : ∀ i q s, JR.Wi i q s ≠ 0 → π (JR.blk i) s = π i q + wR i)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (π i p + π i q)) • gUnits gg σ' (unitConjF JL ML) i p q x a b)
          (WO (.exch ℓ b)) 0 l (EKl (.exch ℓ b) (v, v₁, v₂) l) *
          (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) =
        (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.exch ℓ b)) 1 l (EKl (.exch ℓ b) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (π i p + π i q)) • gUnits gg σ' (unitConjF JR MR) i p q x a b)
          (WO (.exch ℓ b)) 0 l (EKl (.exch ℓ b) (v, v₁, v₂) l) *
          (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) =
        (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.exch ℓ b)) 1 l (EKl (.exch ℓ b) (v, v₁, v₂) l))
    (parI : Fin n → ZMod 2) (hpE : ∀ l' j r, parI (encE (l', j, r)) = π j r) :
    KeyedBy (cutExchKeys ℓ b) (exchPos crd)
        (fun o i =>
          guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) ∧
      KeysSep (cutExchKeys ℓ b) (if b then 2 else 1) (exchPos crd)
        (fun o i =>
          guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l with hGdef
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := exch_output ρ ℓ b
  have hwi := exch_input ρ ℓ b
  have ho0 : 0 < (WO (.exch ℓ b)).length := by rw [hwo]; simp
  have hi1 : 1 < (WI (.exch ℓ b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.exch ℓ b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hai1 : ActsT ρ (WI (.exch ℓ b))[1] := by rw [getElem_of_eq' hwi]; exact hX
  set Lo : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, (tagSteps tagTr v₁ : Equiv.Perm J₀) • l)
    else ((tagSteps tagTr v₁ : Equiv.Perm J₀) • l, EKl (.exch ℓ b) (v, v₁, v₂) l) with hLo
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR ℓ • l) else (lineR ℓ • l, EKl (.exch ℓ b) (v, v₁, v₂) l)
    with hLi
  have hW : ∀ i p q, JL.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.exch ℓ b)) 0 ho0 hao0).op j r s) i p q *
      G = sgn (lam * (π i p + π i q)) • (G * (wordShift (ActsT ρ) CutRow (WI (.exch ℓ b)) 1 hi1 hai1).op i p q) :=
      fun i p q =>
    guard_comm_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML Fam hexM hinjA
      hinjX hL hptXl hXr Pg hPgl hPgR (.exch ℓ b) JL (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p q _
      (sgn_mul_self _) (fun z r => (hF z r i p q).1)
  have hV : ∀ i p q, JR.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.exch ℓ b)) 0 ho0 hao0).op j r s)
      i p q * G =
        sgn (lam * (π i p + π i q)) • (G * (wordShift (ActsT ρ) CutCol (WI (.exch ℓ b)) 1 hi1 hai1).op i p q) :=
      fun i p q =>
    guard_comm_implCol_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX MR Fam hexM hinjA
      hinjX hR hptXl hXc Pg hPgl hPgC (.exch ℓ b) JR (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p q _
      (sgn_mul_self _) (fun z r => (add_comm (π i q) (π i p)) ▸ (hF z r i q p).2)
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 2 (fun _ => v₁) Lo 0 (ρ.letter (.odd b)) t →
      (CoreT _ t).2.2.1 = blkXv b v₁ := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 0 t ht
  exact exch_keyedW_par_plain crd CutRow CutCol b JL JR.tr (ρ.letter (.odd b)) (ρ.letter (CompiledLetter.ofLine ℓ)) hX
    (sOf_odd ρ b) (sOf_ofLine ρ ℓ)
    (fun t j => cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA ℓ t j)
    hwo hwi ho0 hi1 hao0 hai1 G
    (fun y h h' => cut_indep ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX y h h') π lam wL wR
    hWL hWiL (UnitImpl.tr_W_par JR π wR hWiR) (UnitImpl.tr_Wi_par JR π wR hWR) hW hV
    (PortSet ρ PΦ σ' GPt 2 (fun _ => v₁) Lo) (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_exch ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines TCM (.exch ℓ b) ℓ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (exch_inPort ρ roleOf GPt Pg hinj ℓ b _) (exch_outPort ρ roleOf GPt Pg hinj ℓ b _) l o i h)
    (fun t r ht => portSet_cutRow_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr 2 _ _
      0 _ hX t r ht)
    (fun t r ht => portSet_cutCol_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXc 2 _ _
      0 _ hX t r ht)
    (blkXv b v₁).1 (blkXv b v₁).2 (fun t ht => ⟨congrArg Prod.fst (hbl t ht), congrArg Prod.snd (hbl t ht)⟩)
    (KRX b hX) (KCX b hX)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t t' _ rfl)
    (fun m => ⟨SRX b hX _ _ _ m, SRX b hX _ _ _ m⟩) (fun m => ⟨SCX b hX _ _ _ m, SCX b hX _ _ _ m⟩)
    (fun m => ⟨TIP _ _ _ _ m, TIP _ _ _ _ m⟩) (fun m => ⟨TIP _ _ _ _ m, TIP _ _ _ _ m⟩)
    (fun r => encE ((Lo 0).1, (blkXv b v₁).1, r))
    (fun r => encE ((Li 1).1, (blkXv b v).1, r))
    (fun r => encE ((Lo 0).2, (blkXv b v₁).2, r))
    (fun r => encE ((Li 1).2, (blkXv b v).2, r))
    (encE_label_injective encE _ _) (encE_label_injective encE _ _) (encE_label_injective encE _ _)
    (encE_label_injective encE _ _)
    (fun t ht => portSet_tupT_rowX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 2 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_colX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 2 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_rowX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 2 _ _ 1 t ht _ rfl)
    (fun t ht => portSet_tupT_colX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 2 _ _ 1 t ht _ rfl)
    parI 0 0
    (fun t ht => by
      rw [hpE, add_zero]
      exact congrArg (fun j => π j _)
        (congrArg Prod.fst (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 0 t ht)).symm)
    (fun t ht => by
      rw [hpE, add_zero]
      exact congrArg (fun j => π j _)
        (congrArg Prod.snd (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 0 t ht)).symm)

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC in
/-- **The nonzero entries of the block of the insertion of an even field with odd units through its two implementers
are keyed at the row and the column of its `A` and the line, with rank one at the row and the column** (Lemma 17.27),
when its coupon family carries the left and the right units of the `A` of its input to the images under `JL` and `JR`
of those of its output, the left ones with the sign `(-1)^(λ (π_p + π_q))` of its line (`hF`), and `JL` is homogeneous
of degree `wL`. -/
theorem evenField_hkW_par [Fintype Blk] (r₀ : Fin N) (JL JR : UnitImpl Blk B) (v v₁ v₂ : Fin d) (l : J₀)
    (lam : ZMod 2) (wL : Blk → ZMod 2)
    (hWL : ∀ i r p, JL.W i r p ≠ 0 → π (JL.blk i) r = π i p + wL i)
    (hWiL : ∀ i q s, JL.Wi i q s ≠ 0 → π (JL.blk i) s = π i q + wL i)
    (blkA : Gy (someL σ' (ρ.letter .even)) → Blk)
    (hblkA : ∀ t, (coreT P gg σ' fam blkX multX (ρ.letter .even) t).2.2.1 =
      (blkA (coreT P gg σ' fam blkX multX _ t).2.1, blkA (ιA _ (coreT P gg σ' fam blkX multX _ t).2.1)))
    (parI : Fin n → ZMod 2) (hpI : ∀ l' r, parI (encA (ρ.letter .even) (l', tagIx (ρ.letter .even) v₁, r)) =
      π (blkA (tagIx (ρ.letter .even) v₁)) r)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (π i p + π i q)) • gUnits gg σ' (unitConjF JL ML) i p q x a b)
          (WO (.evenField r₀)) 0 l
            (EKl (.evenField r₀) (v, v₁, v₂) l) * (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) =
          (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.evenField r₀)) 1 l
              (EKl (.evenField r₀) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' (unitConjF JR MR) i p q) (WO (.evenField r₀)) 0 l
            (EKl (.evenField r₀) (v, v₁, v₂) l) * (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) =
          (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.evenField r₀)) 1 l
              (EKl (.evenField r₀) (v, v₁, v₂) l)) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd)
        (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.evenField r₀) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd)
        (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.evenField r₀) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.evenField r₀) (v, v₁, v₂) l with hGdef
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := evenField_output ρ r₀
  have hwi : (WI (.evenField r₀)) = [ρ.letter (CompiledLetter.ofLine (r₀, false)), ρ.letter .even] :=
    evenField_input ρ r₀
  have ho0 : 0 < (WO (.evenField r₀)).length := by rw [hwo]; simp
  have hi1 : 1 < (WI (.evenField r₀)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.evenField r₀))[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hai1 : ActsT ρ (WI (.evenField r₀))[1] := by rw [getElem_of_eq' hwi]; exact hA
  set Lo : ℕ → J₀ × J₀ := fun _ => (l, EKl (.evenField r₀) (v, v₁, v₂) l) with hLo
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR (r₀, false) • l)
    else (lineR (r₀, false) • l, EKl (.evenField r₀) (v, v₁, v₂) l) with hLi
  have hW : ∀ i p q, JL.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.evenField r₀)) 0 ho0 hao0).op j r s)
      i p q * G =
        sgn (lam * (π i p + π i q)) • (G * (wordShift (ActsT ρ) CutRow (WI (.evenField r₀)) 1 hi1 hai1).op i p q) :=
      fun i p q =>
    guard_comm_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML Fam hexM hinjA
      hinjX hL hptXl hXr Pg hPgl hPgR (.evenField r₀) JL (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p q _
      (sgn_mul_self _) (fun z r => (hF z r i p q).1)
  have hV : ∀ i p q, JR.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.evenField r₀)) 0 ho0 hao0).op j r s)
      i p q * G = G * (wordShift (ActsT ρ) CutCol (WI (.evenField r₀)) 1 hi1 hai1).op i p q := fun i p q =>
    guard_comm_implCol ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX MR Fam hexM hinjA hinjX
      hR hptXl hXc Pg hPgl hPgC (.evenField r₀) JR (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1
      (fun z r i p q => (hF z r i p q).2) i p q
  have hcore : ∀ t t', PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo 0 (ρ.letter .even) t →
      PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo 0 (ρ.letter .even) t' → (CoreT _ t).2.2 = (CoreT _ t').2.2 :=
    fun t t' ht ht' => portSet_core_A ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hliveA hA 1 _ _ 0
      t t' ht ht'
  exact evenField_keyedW_par crd CutRow CutCol JL JR.tr (ρ.letter (CompiledLetter.ofLine (r₀, false)))
    (ρ.letter .even) hA (sOf_ofLine ρ (r₀, false)) (sOf_even ρ)
    (fun t j => cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (r₀, false) t j)
    hwo hwi ho0 hi1 hao0 hai1 G
    (fun y h h' => cut_indep ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX y h h') π lam wL
    hWL hWiL hW hV
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo) (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_line_one ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines (.evenField r₀) (r₀, false) _ _ hwi hwo (v, v₁, v₂)
      (inPort_line ρ roleOf GPt Pg hinj _ (Or.inl ⟨r₀, rfl⟩) _)
      (outPort_field ρ roleOf GPt Pg hinj _ (Or.inl ⟨r₀, rfl⟩) _) l o i h)
    (fun t r ht => portSet_cutRow_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr 1 _ _
      0 _ hA t r ht)
    (fun t r ht => portSet_cutCol_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXc 1 _ _
      0 _ hA t r ht)
    (fun t t' ht ht' => ⟨congrArg (fun p => p.1.1) (hcore t t' ht ht'),
      congrArg (fun p => p.1.2) (hcore t t' ht ht')⟩)
    (KRA hA) (KCA hA) (fun m => ⟨SRA hA _ _ _ m, SRA hA _ _ _ m⟩) (fun m => ⟨SCA hA _ _ _ m, SCA hA _ _ _ m⟩)
    (fun m => ⟨TIP _ _ _ _ m, TIP _ _ _ _ m⟩) (fun m => TIP _ _ _ _ m)
    (fun r => encA (ρ.letter .even) ((Lo 0).1, tagIx (ρ.letter .even) v₁, r))
    (fun r => encA (ρ.letter .even) ((Li 1).1, tagIx (ρ.letter .even) v, r))
    (fun r => encA (ρ.letter .even) ((Lo 0).2, ιA _ (tagIx (ρ.letter .even) v₁), r))
    (fun r => encA (ρ.letter .even) ((Li 1).2, ιA _ (tagIx (ρ.letter .even) v), r))
    (encA_label_injective (σ' := σ') (encA := encA) _ _ _) (encA_label_injective (σ' := σ') (encA := encA) _ _ _)
    (encA_label_injective (σ' := σ') (encA := encA) _ _ _) (encA_label_injective (σ' := σ') (encA := encA) _ _ _)
    (fun t ht => portSet_tupT_rowA ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX hA 1 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_colA ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX hA 1 _ _ 0 t ht _ (by simp))
    (fun t ht => portSet_tupT_rowA ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX hA 2 _ _ 1 t ht _ rfl)
    (fun t ht => portSet_tupT_colA ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX hA 2 _ _ 1 t ht _ (by simp))
    parI 0 (fun t ht => by
      rw [hpI, add_zero]
      have e : (coreT P gg σ' fam blkX multX (ρ.letter .even) t).2.2.1.1 = blkA (tagIx (ρ.letter .even) v₁) := by
        rw [hblkA t, famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))]
      exact congrArg (fun j => π j _) e.symm)

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC in
/-- **The nonzero entries of the block of the insertion of an odd field with odd units through its two implementers
are keyed at the row and the column of its `X` against those of the `A` of its input and at the multiplicity strand of
the `X`, with rank one at the row and the column** (Lemma 17.27), when its coupon family carries the left and
the right units of the `A` of its input to the images under `JL` and `JR` of those of its output `X`, the left ones
with the sign `(-1)^(λ (π_p + π_q))` of its line (`hF`), `JL` is homogeneous of degree `wL`, and the projectors of the
tags of a typed `X` lie on one pair of blocks (`hptXblk`). -/
theorem oddField_hkW_par [Fintype Blk] (r₀ : Fin N) (b : Bool) (JL JR : UnitImpl Blk B)
    (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀)
    (lam : ZMod 2) (wL : Blk → ZMod 2)
    (hWL : ∀ i r p, JL.W i r p ≠ 0 → π (JL.blk i) r = π i p + wL i)
    (hWiL : ∀ i q s, JL.Wi i q s ≠ 0 → π (JL.blk i) s = π i q + wL i)
    (parI : Fin n → ZMod 2) (hpI : ∀ l' j r, parI (encE (l', j, r)) = π j r)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (π i p + π i q)) • gUnits gg σ' (unitConjF JL ML) i p q x a b)
          (WO (.oddField r₀ b)) 0 l
            (EKl (.oddField r₀ b) (v, v₁, v₂) l) * (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) =
          (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.oddField r₀ b)) 1 l
              (EKl (.oddField r₀ b) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' (unitConjF JR MR) i p q) (WO (.oddField r₀ b)) 0 l
            (EKl (.oddField r₀ b) (v, v₁, v₂) l) * (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) =
          (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.oddField r₀ b)) 1 l
              (EKl (.oddField r₀ b) (v, v₁, v₂) l)) :
    KeyedBy (fun j => j = 1 ∨ j = 3 ∨ j = 2) (oddFieldPos crd)
        (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) ∧
      KeysSep (fun j => j = 1 ∨ j = 3 ∨ j = 2) 3 (oddFieldPos crd)
        (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l with hGdef
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := oddField_output ρ r₀ b
  have hwi : (WI (.oddField r₀ b)) = [ρ.letter (CompiledLetter.ofLine (r₀, !b)), ρ.letter .even] :=
    oddField_input ρ r₀ b
  have ho0 : 0 < (WO (.oddField r₀ b)).length := by rw [hwo]; simp
  have hi1 : 1 < (WI (.oddField r₀ b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.oddField r₀ b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hai1 : ActsT ρ (WI (.oddField r₀ b))[1] := by rw [getElem_of_eq' hwi]; exact hA
  set Lo : ℕ → J₀ × J₀ := fun _ => (l, EKl (.oddField r₀ b) (v, v₁, v₂) l) with hLo
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR (r₀, !b) • l)
    else (lineR (r₀, !b) • l, EKl (.oddField r₀ b) (v, v₁, v₂) l) with hLi
  have hW : ∀ i p q, JL.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.oddField r₀ b)) 0 ho0 hao0).op j r s)
      i p q * G =
        sgn (lam * (π i p + π i q)) • (G * (wordShift (ActsT ρ) CutRow (WI (.oddField r₀ b)) 1 hi1 hai1).op i p q) :=
      fun i p q =>
    guard_comm_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML Fam hexM hinjA
      hinjX hL hptXl hXr Pg hPgl hPgR (.oddField r₀ b) JL (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p q _
      (sgn_mul_self _) (fun z r => (hF z r i p q).1)
  have hV : ∀ i p q, JR.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.oddField r₀ b)) 0 ho0 hao0).op j r s)
      i p q * G = G * (wordShift (ActsT ρ) CutCol (WI (.oddField r₀ b)) 1 hi1 hai1).op i p q := fun i p q =>
    guard_comm_implCol ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX MR Fam hexM hinjA hinjX
      hR hptXl hXc Pg hPgl hPgC (.oddField r₀ b) JR (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1
      (fun z r i p q => (hF z r i p q).2) i p q
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo 0 (ρ.letter (.odd b)) t →
      (CoreT _ t).2.2.1 = blkXv b v₁ := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht
  exact oddField_keyedW_par crd CutRow CutCol JL JR.tr (ρ.letter (CompiledLetter.ofLine (r₀, !b))) (ρ.letter .even)
    (ρ.letter (.odd b)) hA hX (sOf_ofLine ρ (r₀, !b)) (sOf_even ρ) (sOf_odd ρ b)
    (fun t j => cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (r₀, !b) t j)
    hwo hwi ho0 hi1 hao0 hai1 G
    (fun y h h' => cut_indep ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX y h h') π lam wL
    hWL hWiL hW hV
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo) (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_line_one ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines (.oddField r₀ b) (r₀, !b) _ _ hwi hwo (v, v₁, v₂)
      (inPort_line ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨r₀, b, rfl⟩)) _)
      (outPort_field ρ roleOf GPt Pg hinj _ (Or.inr ⟨r₀, b, rfl⟩) _) l o i h)
    (fun t r ht => portSet_cutRow_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr 1 _ _
      0 _ hX t r ht)
    (fun t r ht => portSet_cutCol_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXc 1 _ _
      0 _ hX t r ht)
    (blkXv b v₁).1 (blkXv b v₁).2 (fun t ht => ⟨congrArg Prod.fst (hbl t ht), congrArg Prod.snd (hbl t ht)⟩)
    (KRX b hX) (KCX b hX) (KRA hA) (KCA hA) (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m)
    (fun m => SRA hA _ _ _ m) (fun m => SCA hA _ _ _ m) (fun m => TIP _ _ _ _ m) (fun m => TIP _ _ _ _ m)
    (fun m => TIP _ _ _ _ m)
    (fun r => encE ((Lo 0).1, (blkXv b v₁).1, r))
    (fun r => encA (ρ.letter .even) ((Li 1).1, tagIx (ρ.letter .even) v, r))
    (fun r => encE ((Lo 0).2, (blkXv b v₁).2, r))
    (fun r => encA (ρ.letter .even) ((Li 1).2, ιA _ (tagIx (ρ.letter .even) v), r))
    (encE_label_injective encE _ _) (encA_label_injective (σ' := σ') (encA := encA) _ _ _)
    (encE_label_injective encE _ _) (encA_label_injective (σ' := σ') (encA := encA) _ _ _)
    (fun t ht => portSet_tupT_rowX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 1 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_colX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 1 _ _ 0 t ht _ rfl)
    (fun t ht => portSet_tupT_rowA ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX hA 2 _ _ 1 t ht _ rfl)
    (fun t ht => portSet_tupT_colA ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX hA 2 _ _ 1 t ht _ (by simp))
    parI 0 (fun t ht => by
      rw [hpI, add_zero]
      exact congrArg (fun j => π j _)
        (congrArg Prod.fst (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht)).symm)

include hexM hinjA hinjX hL hR hptXl hXr hXc hPgl hPgR hPgC in
/-- **A guarded role pairing two slots of its input through an implementer, with a sign** (Lemma 17.27): when, after
its coupon family, the images under `J` of the left units of the letter at the position `m` of its input act as the
right units of the letter at the position `m'`, in the gauge, after its block the images under `J` of the units of the
row slot at `m` act as the units of the column slot at `m'` with exchanged indices, with the sign. -/
theorem guard_in_implRow_sgn (k : CompiledRole N W) (J : UnitImpl Blk B) (τ : Config d) (l : J₀) (m m' : ℕ)
    (hm : m < (WI k).length) (hm' : m' < (WI k).length) (ho : ActsT ρ (WI k)[m]) (hi : ActsT ρ (WI k)[m'])
    (i : Blk) (p q : Fin B) (sg : ℂ) (hss : sg * sg = 1)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs),
      (FA k) z r l (EKl k τ l) *
          shapeAt PΦ (someL σ') (fun x a b => sg • gUnits gg σ' (unitConjF J ML) i p q x a b) (WI k) m l (EKl k τ l) =
        (FA k) z r l (EKl k τ l) * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI k) m' l (EKl k τ l)) :
    guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        J.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WI k) m hm ho).op j r s) i p q =
      sg • (guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        (wordShift (ActsT ρ) CutCol (WI k) m' hm' hi).op i q p) := by
  set Lo : ∀ x : Fin T.letters, Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ :=
    fun x => ∑ rs : Fin B × Fin B, (sg * (J.W i rs.1 p * J.Wi i q rs.2)) •
      letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2 x
    with hLo
  have hLl : ∀ x s s', Lo x s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
    intro x s s' h
    simp only [hLo, Matrix.sum_apply] at h
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at hrs
    exact (RowL (J.blk i) rs.1 rs.2) x s s' (right_ne_zero_of_mul hrs)
  have hLt : ∀ x v, Lo x * GPt x v = GPt x v * Lo x := fun x v => by
    have hr : ∀ r s, letterOps (ActsT ρ) CutRow (J.blk i) r s x * GPt x v =
        GPt x v * letterOps (ActsT ρ) CutRow (J.blk i) r s x := fun r s => (RowPt (J.blk i) r s) x v
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hr]
  have hLg : ∀ x v, Lo x * Pg x v = Pg x v * Lo x := fun x v => by
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hPgR (J.blk i) _ _ x v]
  have hcol : colBlocks PΦ (someL σ') Lo (WI k)[m] =
      fun a b => sg • gUnits gg σ' (unitConjF J ML) i p q (WI k)[m] a b := by
    funext a b
    have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2)
        (WI k)[m] a b = gUnits gg σ' ML (J.blk i) rs.1 rs.2 (WI k)[m] a b := fun rs =>
      congrFun (congrFun (colBlocks_cutRow_eq ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL
        (J.blk i) rs.1 rs.2 _ ho) a) b
    simp only [colBlocks] at e ⊢
    simp only [hLo, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_smul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΨ := guard_in ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl k τ l Lo _ hLl (ColL i q p) hLt hLg (ColPt i q p)
    (hPgC i q p) m m' (by
      rw [shapeAt_congr PΦ (someL σ') _ (fun x a b => sg • gUnits gg σ' (unitConjF J ML) i p q x a b) _ m hm hcol,
        SHC i q p _ m' hm' hi]
      exact hF _ _)
  rw [posOp_single_op (ActsT ρ) CutCol i q p _ m' hm' hi, hLo,
    posOp_single_sum (fun rs : Fin B × Fin B => sg * (J.W i rs.1 p * J.Wi i q rs.2))
      (fun rs => letterOps (ActsT ρ) CutRow (J.blk i) rs.1 rs.2) _ m hm] at hΨ
  simp only [posOp_single_op (ActsT ρ) CutRow _ _ _ _ m hm ho] at hΨ
  rw [← hΨ]
  unfold UnitImpl.conj
  simp only [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, hss, one_mul]

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC in
/-- **The nonzero entries of the block of an odd leaf with odd units through its implementer are keyed at the
multiplicity strand of its `X` and at the letter pairing its column and its row, with rank one at
that letter** (Lemma 17.27), when after its coupon family the images under `J` of the left units of
its `X` act, with the sign
`(-1)^(λ (π_p + π_q))` of its line, as the right units (`hF`), `J` is homogeneous of degree `w`, and the projectors of
the tags of a typed `X` lie on one pair of blocks (`hptXblk`). -/
theorem oddLeaf_hkW_par [Fintype Blk] (r₀ : Fin N) (b : Bool) (J : UnitImpl Blk B) (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀)
    (lam : ZMod 2) (w : Blk → ZMod 2) (hWJ : ∀ i r p, J.W i r p ≠ 0 → π (J.blk i) r = π i p + w i)
    (hWiJ : ∀ i q s, J.Wi i q s ≠ 0 → π (J.blk i) s = π i q + w i)
    (parI : Fin n → ZMod 2) (hpI : ∀ l' j r, parI (encE (l', j, r)) = π j r)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      (FA (.oddLeaf r₀ b)) z r l (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (π i p + π i q)) • gUnits gg σ' (unitConjF J ML) i p q x a b)
            (WI (.oddLeaf r₀ b)) 1 l (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l) =
        (FA (.oddLeaf r₀ b)) z r l (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.oddLeaf r₀ b)) 1 l
            (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l)) :
    KeyedBy (fun j => j = 1 ∨ j = 2) (oddLeafPos crd)
        (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) ∧
      KeysSep (fun j => j = 1 ∨ j = 2) 1 (oddLeafPos crd)
        (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l o i)
        (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l with hGdef
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := oddLeaf_output ρ r₀ b
  have hwi : (WI (.oddLeaf r₀ b)) = [ρ.letter (CompiledLetter.ofLine (r₀, b)), ρ.letter (.odd b)] :=
    oddLeaf_input ρ r₀ b
  have hi1 : 1 < (WI (.oddLeaf r₀ b)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WI (.oddLeaf r₀ b))[1] := by rw [getElem_of_eq' hwi]; exact hX
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR (r₀, b) • l) else (lineR (r₀, b) • l, l) with hLi
  have hW : ∀ i p q, G * J.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WI (.oddLeaf r₀ b)) 1 hi1 hai1).op j r s)
      i p q =
        sgn (lam * (π i p + π i q)) • (G * (wordShift (ActsT ρ) CutCol (WI (.oddLeaf r₀ b)) 1 hi1 hai1).op i q p) :=
      fun i p q =>
    guard_in_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML MR Fam hexM hinjA
      hinjX hL hR hptXl hXr hXc Pg hPgl hPgR hPgC (.oddLeaf r₀ b) J (v, v₁, v₂) l 1 1 hi1 hi1 hai1 hai1 i p q _
      (sgn_mul_self _) (fun z r => hF z r i p q)
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li 1 (ρ.letter (.odd b)) t →
      (CoreT _ t).2.2.1 = blkXv b v := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 1 t ht
  exact oddLeaf_keyedW_par crd CutRow CutCol J (ρ.letter (CompiledLetter.ofLine (r₀, b))) (ρ.letter (.odd b)) hX
    (sOf_ofLine ρ (r₀, b)) (sOf_odd ρ b)
    (fun t j => cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (r₀, b) t j)
    hwo hwi hi1 hai1 G
    (fun y h h' => cut_indep ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX y h h') π lam w hWJ hWiJ hW
    (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_line_zero ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines (.oddLeaf r₀ b) (r₀, b) _ hwi hwo (v, v₁, v₂)
      (inPort_line ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr ⟨r₀, b, rfl⟩)) _) l o i h)
    (fun t r ht => portSet_cutRow_set ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr 2 _ _
      1 _ hX t r ht)
    (blkXv b v).1 (fun t ht => congrArg Prod.fst (hbl t ht))
    (KRX b hX) (KCX b hX) (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m) (fun m => TIP _ _ _ _ m)
    (fun m => TIP _ _ _ _ m)
    (fun r => encE ((Li 1).2, (blkXv b v).2, r)) (fun r => encE ((Li 1).1, (blkXv b v).1, r))
    (encE_label_injective encE _ _) (encE_label_injective encE _ _)
    (fun t ht => portSet_tupT_rowX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 2 _ _ 1 t ht _ rfl)
    (fun t ht => portSet_tupT_colX ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX blkXv hptXblk b hX 2 _ _ 1 t ht _ rfl)
    parI 0 (fun t ht => by
      rw [hpI, add_zero]
      exact congrArg (fun j => π j _)
        (congrArg Prod.fst (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 1 t ht)).symm)

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
