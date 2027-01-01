module

public import SymPlGH.Evaluation.Odd.Codes.FrobCrossFwd

/-!
# The left multiplication by a vector at the first place and at a later place of a word (Section 13)

Section 13.

For a family of codes `Φ`, on the points of a word with a first letter:

* `FrobCodeFamily.placeMul_zero_apply`: at the first place, the product of the code beside the identity of the later
  letters;
* `FrobCodeFamily.placeMul_succ_apply`: at a later place, the vector crosses the first letter and the left
  multiplication of the later letters follows;
* `FrobCodeFamily.mat_wordProj_rest`: a diagram absorbs the identity of the later letters of its source;
* `FrobCodeFamily.mat_idRight_cons2_apply`, `FrobCodeFamily.mat_idLeft_apply`: the entries of a map beside the
  identity of a word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : FrobCodeFamily σ)

/-- The matrix of left multiplication at a later place of `c :: w`. -/
theorem mat_leftAt_succ (c : σ) (w : List σ) (q : ℕ) (hq : q + 1 < (c :: w).length) (s : σ)
    (h : (c :: w).get ⟨q + 1, hq⟩ = s) :
    mat (Φ.leftAt (c :: w) ⟨q + 1, hq⟩ s h) =
      mat (Φ.onRest c (Φ.leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)) * mat (Φ.onFirstTwo w (Φ.sym s c)) :=
  rfl

/-- The entry of the self-crossing of two codes acting on the front of a word is the entry of the
    cut self-crossing `T s c * (P ⊗ₖ P)` on the first two letters times the entry of the word
    projection of `w` on the rest. -/
theorem mat_onFirstTwo_sym_apply (s c : σ) (w : List σ) (h₁ : (Φ.code c).H) (a₁ : (Φ.code s).H) (v₁ : Φ.word w)
    (a : (Φ.code s).H) (h₀ : (Φ.code c).H) (v : Φ.word w) :
    mat (Φ.onFirstTwo w (Φ.sym s c)) ((wordHeadEquiv _ c (s :: w)).symm (h₁, (wordHeadEquiv _ s w).symm (a₁, v₁)))
        ((wordHeadEquiv _ s (c :: w)).symm (a, (wordHeadEquiv _ c w).symm (h₀, v))) =
      (Φ.T s c * ((Φ.code s).P ⊗ₖ (Φ.code c).P)) (h₁, a₁) (a, h₀) * Φ.wordProj w v₁ v :=
  rfl

/-- **A diagram absorbs the identity of the later letters of its source.** -/
theorem mat_wordProj_rest {s : σ} {w w' : List σ} (f : (⟨s :: w⟩ : Φ.Diag) ⟶ ⟨w'⟩) (z : Φ.word w')
    (a : (Φ.code s).H) (v : Φ.word w) :
    ∑ v₁, mat f z ((wordHeadEquiv _ s w).symm (a, v₁)) * Φ.wordProj w v₁ v =
      mat f z ((wordHeadEquiv _ s w).symm (a, v)) := by
  have h1 : ∀ (a' : (Φ.code s).H) (v' : Φ.word w), mat f z ((wordHeadEquiv _ s w).symm (a', v')) =
      ∑ a₂, ∑ v₂, mat f z ((wordHeadEquiv _ s w).symm (a₂, v₂)) * ((Φ.code s).P a₂ a' * Φ.wordProj w v₂ v') := by
    intro a' v'
    have e := congrFun (congrFun (Φ.mul_wordProj (mat_isDiagram f)) z) ((wordHeadEquiv _ s w).symm (a', v'))
    rw [Matrix.mul_apply, sum_wordOf_cons] at e
    exact e.symm
  have hP : ∀ v₂ : Φ.word w, ∑ v₁, Φ.wordProj w v₂ v₁ * Φ.wordProj w v₁ v = Φ.wordProj w v₂ v := by
    intro v₂
    have e := congrFun (congrFun (Φ.wordProj_mul (Φ.isDiagram_wordProj w)) v₂) v
    rw [Matrix.mul_apply] at e
    exact e
  calc ∑ v₁, mat f z ((wordHeadEquiv _ s w).symm (a, v₁)) * Φ.wordProj w v₁ v
      = ∑ v₁, (∑ a₂, ∑ v₂, mat f z ((wordHeadEquiv _ s w).symm (a₂, v₂)) *
          ((Φ.code s).P a₂ a * Φ.wordProj w v₂ v₁)) * Φ.wordProj w v₁ v :=
        Finset.sum_congr rfl fun v₁ _ => congrArg (· * Φ.wordProj w v₁ v) (h1 a v₁)
    _ = ∑ a₂, ∑ v₂, mat f z ((wordHeadEquiv _ s w).symm (a₂, v₂)) *
          ((Φ.code s).P a₂ a * ∑ v₁, Φ.wordProj w v₂ v₁ * Φ.wordProj w v₁ v) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine (sum_comm_three _).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        ring
    _ = mat f z ((wordHeadEquiv _ s w).symm (a, v)) := by
        simp only [hP]
        exact (h1 a v).symm

/-- **The left multiplication by a vector at a later place of a word**, on the points: the vector crosses the first
letter and the left multiplication of the later letters follows. -/
theorem placeMul_succ_apply (c : σ) (w : List σ) (q : ℕ) (hq : q + 1 < (c :: w).length) (s : σ)
    (h : (c :: w).get ⟨q + 1, hq⟩ = s) (ξ : (Φ.code s).H → ℂ) (h' : (Φ.code c).H) (v' : Φ.word w)
    (h₀ : (Φ.code c).H) (v : Φ.word w) :
    Φ.placeMul (c :: w) ⟨q + 1, hq⟩ s h ξ ((wordHeadEquiv _ c w).symm (h', v')) ((wordHeadEquiv _ c w).symm (h₀, v)) =
      ∑ h₁, ∑ a₁, (Φ.code c).P h' h₁ *
        mat (Φ.leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h) v' ((wordHeadEquiv _ s w).symm (a₁, v)) *
        ∑ a, (Φ.T s c * ((Φ.code s).P ⊗ₖ (Φ.code c).P)) (h₁, a₁) (a, h₀) * ξ a := by
  set X := Φ.T s c * ((Φ.code s).P ⊗ₖ (Φ.code c).P) with hX
  have e1 : ∀ a, mat (Φ.leftAt (c :: w) ⟨q + 1, hq⟩ s h) ((wordHeadEquiv _ c w).symm (h', v'))
      ((wordHeadEquiv _ s (c :: w)).symm (a, (wordHeadEquiv _ c w).symm (h₀, v))) =
      ∑ h₁, ∑ a₁, ∑ v₁, (Φ.code c).P h' h₁ *
        mat (Φ.leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h) v' ((wordHeadEquiv _ s w).symm (a₁, v₁)) *
        (X (h₁, a₁) (a, h₀) * Φ.wordProj w v₁ v) := by
    intro a
    rw [mat_leftAt_succ, Matrix.mul_apply (M := mat (Φ.onRest c _)), sum_wordOf_cons]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [sum_wordOf_cons]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [mat_onRest_apply, mat_onFirstTwo_sym_apply]
  rw [placeMul_apply]
  simp only [e1, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun h₁ _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a₁ _ => ?_)
  rw [← Φ.mat_wordProj_rest (Φ.leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h) v' a₁ v]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v₁ _ => ?_
  ring

/-- The matrix of left multiplication at the first place of `c :: w` is the word Kronecker product
    of the multiplication generator of `c` with the word projection of `w`. -/
theorem mat_leftAt_zero (c : σ) (w : List σ) (hp : 0 < (c :: w).length) (h : (c :: w).get ⟨0, hp⟩ = c) :
    mat (Φ.leftAt (c :: w) ⟨0, hp⟩ c h) = wordKron (Φ.mulGen c) (Φ.wordProj w) :=
  rfl

/-- **The left multiplication by a vector at the first place of a word**, on the points: the product of the code
beside the identity of the later letters. -/
theorem placeMul_zero_apply (c : σ) (w : List σ) (hp : 0 < (c :: w).length) (h : (c :: w).get ⟨0, hp⟩ = c)
    (ξ : (Φ.code c).H → ℂ) (h' : (Φ.code c).H) (v' : Φ.word w) (h₀ : (Φ.code c).H) (v : Φ.word w) :
    Φ.placeMul (c :: w) ⟨0, hp⟩ c h ξ ((wordHeadEquiv _ c w).symm (h', v')) ((wordHeadEquiv _ c w).symm (h₀, v)) =
      (∑ a, ((Φ.code c).P * (Φ.code c).m * ((Φ.code c).P ⊗ₖ (Φ.code c).P)) h' (a, h₀) * ξ a) *
        Φ.wordProj w v' v := by
  rw [placeMul_apply, mat_leftAt_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  show ((Φ.code c).P * (Φ.code c).m * ((Φ.code c).P ⊗ₖ (Φ.code c).P)) h' (a, h₀) * Φ.wordProj w v' v * ξ a = _
  ring

/-- The entry of a diagram on `c :: d :: u` extended by the identity on the right is the entry of
    the diagram on the first part times the entry of the word projection of `r` on the rest. -/
theorem mat_idRight_cons2_apply {c d : σ} {u u' : List σ} (g : (⟨c :: d :: u⟩ : Φ.Diag) ⟶ ⟨u'⟩) (r : List σ)
    (b : Φ.word u') (y : Φ.word r) (a : (Φ.code c).H) (a' : (Φ.code d).H) (x : Φ.word u) (y' : Φ.word r) :
    mat (Φ.idRight g r) ((wordAppend _ u' r).symm (b, y))
        ((wordHeadEquiv _ c (d :: (u ++ r))).symm (a, (wordHeadEquiv _ d (u ++ r)).symm
          (a', (wordAppend _ u r).symm (x, y')))) =
      mat g b ((wordHeadEquiv _ c (d :: u)).symm (a, (wordHeadEquiv _ d u).symm (a', x))) * Φ.wordProj r y y' := by
  show (mat g ⊗ₖ Φ.wordProj r) (wordAppend _ u' r ((wordAppend _ u' r).symm (b, y)))
    (wordAppend _ (c :: d :: u) r ((wordHeadEquiv _ c (d :: (u ++ r))).symm (a, (wordHeadEquiv _ d (u ++ r)).symm
      (a', (wordAppend _ u r).symm (x, y'))))) = _
  rw [Equiv.apply_symm_apply, wordAppend_cons2_symm]
  rfl

/-- The entry of a diagram extended by the identity on the left is the entry of the word projection
    of `u` on the first part times the entry of the diagram on the rest. -/
theorem mat_idLeft_apply (u : List σ) {w w' : List σ} (g : (⟨w⟩ : Φ.Diag) ⟶ ⟨w'⟩) (x' : Φ.word u) (z' : Φ.word w')
    (x : Φ.word u) (z : Φ.word w) :
    mat (Φ.idLeft u g) ((wordAppend _ u w').symm (x', z')) ((wordAppend _ u w).symm (x, z)) =
      Φ.wordProj u x' x * mat g z' z := by
  show (Φ.wordProj u ⊗ₖ mat g) (wordAppend _ u w' ((wordAppend _ u w').symm (x', z')))
    (wordAppend _ u w ((wordAppend _ u w).symm (x, z))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
