module

public import SymPlGH.Evaluation.Odd.Record.ChainGrow

/-!
# The terms of the record at fixed labels

Lemma 13.27 (at a branch `(π_g ⊗ π_h) δ π_k^*` vanishes unless `k = gh`).

By the selection rule (`atUnit_resolve_twisted`) the value at the unit of the term of an
expression at fixed labels is the product of the label conditions of rule 1 and the composite of
the values of its parts:
* identities: `[g = 1] · 1`; readers: `[g = 1] · Θ_i`;
* composites: `[top g · top f = ℓ] · X_g X_f`;
* tensor products: `[top f · top g = ℓ] · (X_f ⊗ I)(c_u^{-1}(I_u ⊗ X_g)c_u)`, reindexed.

* `twisted_mul`, `twisted_one_mat`, `twisted_extendRight`, `twisted_submatrix`, `twisted_wordReader`.
* `atUnit_term_id`, `atUnit_term_read`, `atUnit_term_comp`, `atUnit_term_tensor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

section Twisted

variable {Y V W Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W]
  [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- Twisted maps compose, multiplying the twists. -/
theorem twisted_mul {Z : Matrix (R.Reg × W) (R.Reg × V) L.K} {X : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    {g f : R.Perms} (hZ : R.Twisted laws g Z) (hX : R.Twisted laws f X) :
    R.Twisted laws (g * f) (Z * X) := by
  intro x
  rw [Matrix.mul_assoc, hX x, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, Matrix.mulVec_mulVec,
    ← laws.slotAction_mul]

/-- The identity is twisted by the identity. -/
theorem twisted_one_mat : R.Twisted laws 1 (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) := by
  intro x
  rw [laws.slotAction_one, Matrix.one_mulVec, Matrix.one_mul, Matrix.mul_one]

/-- Right extension preserves the twist. -/
theorem twisted_extendRight {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} {h : R.Perms}
    (hX : R.Twisted laws h X) : R.Twisted laws h (R.extendRight X W) := by
  intro x
  ext ⟨r, v, w⟩ ⟨b, y, w'⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  have h1 := congrFun (congrFun (hX x) (r, v)) (b, y)
  rw [mul_kron_one_apply', kron_one_mul_apply''] at h1
  simp only [extendRight, Matrix.of_apply]
  by_cases hw : w = w'
  · subst hw
    simp only [ite_true, mul_one]
    exact h1
  · simp [hw]

/-- Reindexing preserves the twist. -/
theorem twisted_submatrix {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} {h : R.Perms}
    (hX : R.Twisted laws h X) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    R.Twisted laws h (X.submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY)) := by
  intro x
  ext ⟨r, v⟩ ⟨b, y⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  have h1 := congrFun (congrFun (hX x) (r, eV v)) (b, eY y)
  rw [mul_kron_one_apply', kron_one_mul_apply''] at h1
  simpa using h1

/-- **The readers are left linear** (Lemma 13.19, opened points: bimodule projections). -/
theorem twisted_wordReader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.Twisted laws 1 (R.wordReader a i) := by
  intro x
  rw [laws.slotAction_one, Matrix.one_mulVec]
  ext ⟨r, y, u⟩ ⟨b, y', u'⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  simp only [wordReader, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, Equiv.prodPUnit_apply, leftMulR, regAlgebra, Matrix.of_apply]
  have hl : ∀ a₀, ∑ t, R.reader a i (r, y) (t, y') * R.mul t (a₀, b) =
      ∑ s, R.mul r (a₀, s) * R.reader a i (s, y) (b, y') := by
    intro a₀
    rw [laws.reader_left a i (r, y) a₀ b y']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y₁ _ hy; simp [hy]
    · simp
  calc ∑ q, R.reader a i (r, y) (q, y') * ∑ a₀, R.mul q (a₀, b) * x a₀
        = ∑ a₀, x a₀ * ∑ t, R.reader a i (r, y) (t, y') * R.mul t (a₀, b) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p', (∑ a₀, R.mul r (a₀, p') * x a₀) * R.reader a i (p', y) (b, y') := by
          simp only [hl, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Twisted

section Rules

/-- The value at the unit of the term of an expression at its labels. -/
abbrev termX {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K :=
  atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
    R.signatureMat R.resolution R.readerCount R.wordReader e ℓ)

/-- The term of an expression is twisted by its top label. -/
theorem twisted_termX {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.Twisted laws (R.topLabel e ℓ) (R.termX laws e ℓ) :=
  fun x => R.term_twistedLeft laws e ℓ x

/-- The unit reading of the term of an identity is the identity at the trivial label and zero
otherwise. -/
theorem atUnit_term_id (w : List (Fin R.letters)) (g : R.Perms) :
    R.termX laws (Expr.id w) g = if (1 : R.Perms) = g then 1 else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g)
    (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) w)
      (wordPassage (R.refPassage laws) w) 1)) = _
  rw [completion_eq_leftExtend, conjugate_one,
    R.atUnit_resolve_twisted (R.twisted_one_mat laws) g]

/-- The unit reading of the term of a reader is the word reader at its label. -/
theorem atUnit_term_read (a : Fin R.letters) (ℓ : R.Perms × Fin (R.readerCount a)) :
    R.termX laws (Expr.read a) ℓ = if (1 : R.Perms) = ℓ.1 then R.wordReader a ℓ.2 else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution ℓ.1)
    (leftExtend (R.regAlgebra laws) (R.wordReader a ℓ.2))) = _
  rw [R.atUnit_resolve_twisted (R.twisted_wordReader laws a ℓ.2) ℓ.1]

/-- The unit reading of the term of a composite is the product of the terms at matching labels. -/
theorem atUnit_term_comp {u v w : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) :
    R.termX laws (Expr.comp f g) ℓ =
      if R.topLabel g ℓ.2.2 * R.topLabel f ℓ.2.1 = ℓ.1 then
        R.termX laws g ℓ.2.2 * R.termX laws f ℓ.2.1 else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution ℓ.1)
    (compNode (R.regAlgebra laws) _ _)) = _
  rw [R.compNode_term_eq laws, R.atUnit_resolve_twisted
    (R.twisted_mul laws (R.twisted_termX laws g ℓ.2.2) (R.twisted_termX laws f ℓ.2.1)) ℓ.1]

/-- The first-factor action of `X` times the inverse passage is the right extension times the
inverse first-factor passage. -/
theorem onFirst_mul_cinv {Y V V' : Type} [Fintype Y] [DecidableEq Y] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    onFirst (X * P.cinv) V' = R.extendRight X V' * passFirstInv P V' := by
  ext ⟨r, v, v'⟩ ⟨y, b, w'⟩
  simp only [onFirst, extendRight, passFirstInv, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The tensor conjugation is the right extension times the loop map of the unit reading. -/
theorem tensorConj_eq_loop {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V]
    [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']
    (P : RefPassage R.Reg Y L.K) (Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K)
    (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K) :
    tensorConj (R.regAlgebra laws) P Z X =
      R.extendRight (atUnit (R.regAlgebra laws) Z) V' * R.loopMap P (atUnit (R.regAlgebra laws) X) := by
  rw [tensorConj_eq, R.onFirst_mul_cinv, loopMap]
  simp only [Matrix.mul_assoc]

/-- The unit reading of the term of a tensor product is the reindexed product of the terms at
matching labels. -/
theorem atUnit_term_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) :
    R.termX laws (Expr.tensor f g) ℓ =
      if R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1 then
        (R.extendRight (R.termX laws f ℓ.2.1) (WordIdx R.letterDim v') *
          R.loopMap (wordPassage (R.refPassage laws) u) (R.termX laws g ℓ.2.2)).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
      else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution ℓ.1)
    ((leftExtend (R.regAlgebra laws) (tensorConj (R.regAlgebra laws)
      (wordPassage (R.refPassage laws) u) _ _)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')))) = _
  rw [R.leftExtend_submatrix laws, R.tensorConj_eq_loop laws]
  exact R.atUnit_resolve_twisted (R.twisted_submatrix laws
    (R.twisted_mul laws (R.twisted_extendRight laws (R.twisted_termX laws f ℓ.2.1))
      (R.twisted_loopMap laws _ (R.passLeft_wordPassage laws u) (fun h => R.slotComm_word laws h u)
        (R.twisted_termX laws g ℓ.2.2))) _ _) ℓ.1

end Rules

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
