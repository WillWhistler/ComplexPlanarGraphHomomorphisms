module

public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# The own passage of a current on the envelope of a field range

Section 14 (field currents, the shore `A_L`): the block of the own passage
of `conj(M_f)` from `x` to `z`, read on the orthonormal vectors `J y_C`, gives the compression of the
unitary own passage to `A_L ⊗ J(Y_f)` as the unitary `J chi^Y_ab J^*`: the own passage maps `A_L ⊗ J(Y_f)`
onto `J(Y_f) ⊗ A_L`, and `J` intertwines.

* `mul_eq_of_compression`: a projection whose compression to the range of an isometry is a projection maps that
  range into itself and acts there as its compression.
* `currentPassage_envelope_slide`: the blocks of the own passage of a current, `q |J^* e_(x z)><J^* e_(x z)|`,
  restricted to an envelope `J^* V` of a range `V` inside the current, are the blocks of a passage `P` of the
  range, when the rows of `V` are read by the compressed probe vectors of `P` up to phases of modulus one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix ComplexOrder

/-- **A projection compressed to a projection slides through the isometry** (Section 14): if `B` is an orthogonal
projection, `W` an isometry and `W^* B W = Q` an orthogonal projection, then `B W = W Q`. -/
theorem mul_eq_of_compression {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (B : Matrix X X ℂ) (Q : Matrix Y Y ℂ) (W : Matrix X Y ℂ) (hB : B.IsHermitian) (hBi : IsIdempotentElem B)
    (hQ : Q.IsHermitian) (hQi : IsIdempotentElem Q) (iso : Wᴴ * W = 1) (comp : Wᴴ * B * W = Q) :
    B * W = W * Q := by
  have zero : (B * W - W * Q)ᴴ * (B * W - W * Q) = 0 := by
    have e1 : Wᴴ * Bᴴ * (B * W) = Q := by
      rw [hB.eq, Matrix.mul_assoc, ← Matrix.mul_assoc B, hBi.eq, ← Matrix.mul_assoc, comp]
    have e2 : Wᴴ * Bᴴ * (W * Q) = Q := by
      first | rw [hB.eq, ← Matrix.mul_assoc, comp, hQi.eq] | (rw [hB.eq, ← Matrix.mul_assoc, comp]; dsimp only; rw [hQi.eq])
    have e3 : Qᴴ * Wᴴ * (B * W) = Q := by
      first | rw [hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, comp, hQi.eq] | (rw [hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, comp]; dsimp only; rw [hQi.eq])
    have e4 : Qᴴ * Wᴴ * (W * Q) = Q := by
      rw [hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, iso, Matrix.one_mul, hQi.eq]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, e4]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp zero)

/-- **Compressions proportional to a resolution slide** (Section 14): let the blocks `B z` (for one input colour)
be orthogonal projections summing to the identity, `Q z` orthogonal projections, pairwise orthogonal and summing to
the identity, and `W` an isometry. If every compression `W^* B z W` is a multiple of `Q z`, then `B z W = W Q z`
for every `z`. -/
theorem slide_of_proportional_compressions {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (B : Z → Matrix X X ℂ) (Q : Z → Matrix Y Y ℂ) (W : Matrix X Y ℂ)
    (hB : ∀ z, (B z).IsHermitian) (hBi : ∀ z, IsIdempotentElem (B z)) (Bsum : ∑ z, B z = 1)
    (hQ : ∀ z, (Q z).IsHermitian) (Qprod : ∀ z z', Q z * Q z' = if z = z' then Q z else 0) (Qsum : ∑ z, Q z = 1)
    (iso : Wᴴ * W = 1) (prop : ∀ z, ∃ c : ℂ, Wᴴ * B z * W = c • Q z) (z₀ : Z) :
    B z₀ * W = W * Q z₀ := by
  choose lam hlam using prop
  have sum : ∑ z, lam z • Q z = ∑ z, Q z := by
    rw [Qsum, ← iso]
    simp only [← hlam, ← Matrix.sum_mul, ← Matrix.mul_sum, Bsum, Matrix.mul_one]
  have pick := congrArg (· * Q z₀) sum
  simp only [Matrix.sum_mul, Matrix.smul_mul, Qprod] at pick
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at pick
  have comp : Wᴴ * B z₀ * W = Q z₀ := by rw [hlam, pick]
  have Qi : IsIdempotentElem (Q z₀) := by
    have := Qprod z₀ z₀
    simp only [ite_true] at this
    exact this
  exact mul_eq_of_compression _ _ _ (hB z₀) (hBi z₀) (hQ z₀) Qi iso comp

variable {C M A : Type} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M] [Fintype A] [DecidableEq A]

/-- **The own passage of a current on the envelope of a field range** (Section 14, the shore `A_L`): let `J` be the
isometric chart of a current whose own passage, with `conj(scale) scale = q`, is a passage of projections, `V` an
isometric range inside the current, and `P` a passage of projections on the index of `V` with rank-one blocks
`q^{-1} |u_(x z)><u_(x z)|`. If every row `conj(V_(x z))` is a multiple of `u_(x z)`, the blocks of the own passage
of the current, restricted to the envelope `J^* V`, are the blocks of `P`. -/
theorem currentPassage_envelope_slide (q : ℂ) (scale : ℂ) (hs : star scale * scale = q)
    (J : Matrix (C × C) M ℂ) (own : CheckerboardBlockProjections (checkerboardCurrentOppositePassage scale J))
    (V : Matrix (C × C) A ℂ) (contained : J * Jᴴ * V = V) (Viso : Vᴴ * V = 1)
    (P : Matrix (A × C) (C × A) ℂ) (blocks : CheckerboardBlockProjections P)
    (u : C → C → A → ℂ) (hP : ∀ z x, passageBlock P z x = q⁻¹ • vecMulVec (u x z) (star (u x z)))
    (parallel : ∀ x z, ∃ c : ℂ, ∀ a, star (V (x, z) a) = c * u x z a)
    (z x : C) :
    passageBlock (checkerboardCurrentOppositePassage scale J) z x * (Jᴴ * V) =
      (Jᴴ * V) * passageBlock P z x := by
  have W_iso : (Jᴴ * V)ᴴ * (Jᴴ * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc J,
      contained, Viso]
  have qreal : star q = q := by rw [← hs, star_mul', star_star, mul_comm]
  refine slide_of_proportional_compressions (fun z => passageBlock (checkerboardCurrentOppositePassage scale J) z x)
    (fun z => passageBlock P z x) (Jᴴ * V) (fun z => own.hermitian z x) (fun z => own.idempotent z x)
    (own.columnSum x) (fun z => blocks.hermitian z x) (fun z z' => blocks.columnProduct x z z')
    (blocks.columnSum x) W_iso (fun z' => ?_) z
  obtain ⟨c, hc⟩ := parallel x z'
  refine ⟨q * q * (star c * c), ?_⟩
  have hB := checkerboardCurrentOppositePassage_block scale J x z'
  simp only at hB
  have row : ∀ a, ∑ g : M, star ((Jᴴ * V) g a) * star (J (x, z') g) = star (V (x, z') a) := by
    intro a
    have e := congrFun (congrFun (show J * (Jᴴ * V) = V by rw [← Matrix.mul_assoc, contained]) (x, z')) a
    rw [← e, Matrix.mul_apply, star_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [star_mul']; ring
  have col : ∀ b, ∑ h : M, J (x, z') h * (Jᴴ * V) h b = V (x, z') b := by
    intro b
    have e := congrFun (congrFun (show J * (Jᴴ * V) = V by rw [← Matrix.mul_assoc, contained]) (x, z')) b
    rw [← e, Matrix.mul_apply]
  change (Jᴴ * V)ᴴ * passageBlock (checkerboardCurrentOppositePassage scale J) z' x * (Jᴴ * V) = _
  rw [hB, hP, hs]
  generalize Jᴴ * V = Wm at row col ⊢
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.star_apply, star_star]
  have lhs : ∀ h : M, (∑ g : M, star (Wm g a) * (q * (star (J (x, z') g) * J (x, z') h))) =
      q * star (V (x, z') a) * J (x, z') h := by
    intro h
    rw [← row a, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  simp only [lhs]
  have rhs : (∑ h : M, q * star (V (x, z') a) * J (x, z') h * Wm h b) = q * star (V (x, z') a) * V (x, z') b := by
    rw [← col b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [rhs]
  have hb : V (x, z') b = star c * star (u x z' b) := by
    have := congrArg star (hc b); rw [star_star, star_mul'] at this; exact this
  rw [hc a, hb]
  by_cases hq : q = 0
  · subst hq; simp
  · have key : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
    linear_combination (-(q * c * u x z' a * star c * star (u x z' b))) * key

end SymPlGH.CopyPartition
