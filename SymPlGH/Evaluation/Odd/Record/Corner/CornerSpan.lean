module

public import SymPlGH.Evaluation.Odd.Record.RightLinVectors
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerJoin

/-!
# Spanning families of the corner from those of the halves

See Section 15.

* `rightLinVec_chainComp`: the chain composite of right-linear maps is right-linear.
* `value_chainComp`: its value at the unit is the first map applied to the value of the second.
* `mem_span_chainComp`: **every right-linear map `R → F(w₁ w₂)` is a combination of chain composites of right-linear
  maps** (each basis vector of `F(w₁ w₂)` is the value of `extend e ⋆ extend (1 ⊗ e')`).
* `corner_span_join`: **if `F₁` spans the corner `𝔇₁` applied to the right-linear maps of the first half and `F₂` that of
  the second, then the corners `𝔇 (f₁ ⋆ f₂)` span `𝔇` applied to the right-linear maps of `A ++ B`** (Lemma 15.24, with
  (P1) and the chain form (P3′) of the action of `D₁ ⊗ D₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker BigOperators

namespace RightLinVec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A chain composite of right-linear maps is right-linear.** -/
theorem rightLinVec_chainComp {w₁ w₂ : List (Fin R.letters)}
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws X₂) : R.RightLinVec laws (R.chainComp X₁ X₂) := by
  rw [chainComp_eq_atUnit (laws := laws) X₁ X₂]
  exact olin_otensor (olin_leftExtend_state (laws := laws) h₁) (olin_leftExtend_state (laws := laws) h₂)

/-- **The value of a chain composite.** -/
theorem value_chainComp {w₁ w₂ : List (Fin R.letters)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) (p : R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) :
    value (R.chainComp X₁ X₂) p =
      ∑ t, X₁ (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) (t, ()) *
        value X₂ (t, (appendEquiv R.letterDim w₁ w₂ p.2).2) := by
  simp only [value, chainComp, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The extension along a passage is additive. -/
theorem extend_add {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) (v v' : R.Reg × Y → L.K) :
    extend laws P (v + v') = extend laws P v + extend laws P v' := by
  ext p q
  simp [extend, Matrix.mulVec_add]

/-- The extension along a passage is homogeneous. -/
theorem extend_smul {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) (k : L.K)
    (v : R.Reg × Y → L.K) : extend laws P (k • v) = k • extend laws P v := by
  ext p q
  simp [extend, Matrix.mulVec_smul]

/-- The extension along a passage is additive over finite sums. -/
theorem extend_sum {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) {ι : Type} (s : Finset ι)
    (f : ι → R.Reg × Y → L.K) : extend laws P (∑ i ∈ s, f i) = ∑ i ∈ s, extend laws P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p q
    simp [extend]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extend_add, ih]

/-- The right-linear maps `R → F(w)` of the word `w`. -/
abbrev RL (w : List (Fin R.letters)) : Set (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :=
  {X | R.RightLinVec laws X}

/-- **Every right-linear map of a concatenated word is a combination of chain composites of right-linear maps.** -/
theorem mem_span_chainComp (w₁ w₂ : List (Fin R.letters))
    (Y : Matrix (R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) (R.Reg × Unit) L.K) (hY : R.RightLinVec laws Y) :
    Y ∈ Submodule.span L.K
      ((fun X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K ×
          Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K => R.chainComp X.1 X.2) ''
        (RL laws w₁ ×ˢ RL laws w₂)) := by
  classical
  set P := wordPassage (R.refPassage laws) (w₁ ++ w₂)
  set P₁ := wordPassage (R.refPassage laws) w₁
  set P₂ := wordPassage (R.refPassage laws) w₂
  -- the chain composite attached to a basis vector
  let ch : R.Reg × WordIdx R.letterDim (w₁ ++ w₂) → Matrix (R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) (R.Reg × Unit) L.K :=
    fun p => R.chainComp (extend laws P₁ (Pi.single (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) 1))
      (extend laws P₂ (fun q => R.unit q.1 * if q.2 = (appendEquiv R.letterDim w₁ w₂ p.2).2 then 1 else 0))
  have hch_mem : ∀ p, ch p ∈ (fun X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K ×
      Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K => R.chainComp X.1 X.2) ''
        (RL laws w₁ ×ˢ RL laws w₂) := fun p =>
    Set.mem_image_of_mem _ (Set.mk_mem_prod (rightLin_extend laws P₁ _) (rightLin_extend laws P₂ _))
  have hch_rl : ∀ p, R.RightLinVec laws (ch p) := fun p =>
    rightLinVec_chainComp laws (rightLin_extend laws P₁ _) (rightLin_extend laws P₂ _)
  have hch_val : ∀ p, value (ch p) = Pi.single p 1 := by
    intro p
    funext q
    rw [value_chainComp, value_extend]
    simp only [extend, Matrix.of_apply]
    have hv := congrFun (value_extend laws P₁ (Pi.single (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) 1)) (q.1, (appendEquiv R.letterDim w₁ w₂ q.2).1)
    simp only [value, extend, Matrix.of_apply] at hv
    calc ∑ t, (passRightAct (R.regAlgebra laws) P₁ (Pi.single t 1) *ᵥ
            Pi.single (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) 1) (q.1, (appendEquiv R.letterDim w₁ w₂ q.2).1) *
          (R.unit t * if (appendEquiv R.letterDim w₁ w₂ q.2).2 = (appendEquiv R.letterDim w₁ w₂ p.2).2 then 1 else 0)
        = (∑ t, R.unit t * (passRightAct (R.regAlgebra laws) P₁ (Pi.single t 1) *ᵥ
            Pi.single (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) 1) (q.1, (appendEquiv R.letterDim w₁ w₂ q.2).1)) *
          (if (appendEquiv R.letterDim w₁ w₂ q.2).2 = (appendEquiv R.letterDim w₁ w₂ p.2).2 then 1 else 0) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (Pi.single p (1 : L.K) : _ → L.K) q := by
          rw [hv]
          obtain ⟨q₁, q₂⟩ := q
          obtain ⟨p₁, p₂⟩ := p
          simp only [Pi.single_apply, Prod.mk.injEq]
          by_cases h1 : q₁ = p₁
          · by_cases h2 : q₂ = p₂
            · simp [h1, h2]
            · have h2' : appendEquiv R.letterDim w₁ w₂ q₂ ≠ appendEquiv R.letterDim w₁ w₂ p₂ :=
                fun h => h2 ((appendEquiv R.letterDim w₁ w₂).injective h)
              by_cases h3 : (appendEquiv R.letterDim w₁ w₂ q₂).1 = (appendEquiv R.letterDim w₁ w₂ p₂).1
              · have h4 : (appendEquiv R.letterDim w₁ w₂ q₂).2 ≠ (appendEquiv R.letterDim w₁ w₂ p₂).2 :=
                  fun h4 => h2' (Prod.ext h3 h4)
                simp [h1, h2, h3, h4]
              · simp [h1, h2, h3]
          · simp [h1]
  -- the right-linear map is the extension of its value
  have hY' := rightLin_eq_extend laws P Y hY
  have hval : value Y = ∑ p, value Y p • value (ch p) := by
    simp only [hch_val]
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hY', hval, extend_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [extend_smul, ← rightLin_eq_extend laws P (ch p) (hch_rl p)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hch_mem p))

end RightLinVec

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open scoped Kronecker BigOperators

namespace RightLinVec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The transported form**: every right-linear map of a word `w = w₁ w₂` is a combination of chain composites. -/
theorem mem_span_chainComp_cast (w₁ w₂ w : List (Fin R.letters)) (h : w = w₁ ++ w₂)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hY : R.RightLinVec laws Y) :
    Y ∈ Submodule.span L.K
      ((fun X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K ×
          Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K =>
          (R.chainComp X.1 X.2).submatrix
            (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) h))) id) ''
        (RL laws w₁ ×ˢ RL laws w₂)) := by
  subst h
  have := mem_span_chainComp laws w₁ w₂ Y hY
  convert this using 3
  ext X
  rfl

end RightLinVec

/-- The chain composite as a bilinear map. -/
def chainBil {L : ExactFieldPresentation} (R : RecordDatum L) {w₁ w₂ w : List (Fin R.letters)}
    (h : w = w₁ ++ w₂) :
    Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K →ₗ[L.K]
      Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K →ₗ[L.K]
        Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
  LinearMap.mk₂ L.K (fun X₁ X₂ => (R.chainComp X₁ X₂).submatrix
      (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) h))) id)
    (fun a a' b => by
      ext p q
      simp only [chainComp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib])
    (fun k a b => by
      ext p q
      simp only [chainComp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc])
    (fun a b b' => by
      ext p q
      simp only [chainComp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib])
    (fun k a b => by
      ext p q
      simp only [chainComp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_left_comm])

namespace VerificationData
open VerShared (chainOn classAverageOp clsL clsR opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
