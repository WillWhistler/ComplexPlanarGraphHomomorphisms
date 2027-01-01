module

public import SymPlGH.Paper.Section15StepsSymmetryCInstanceCross

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the passage of a letter through a word, one letter after the other

The passage of an object of grade zero `X` through an object `X'` is the product of the passages of Step 1 of the
letters, compressed by the inclusions of the two objects, and it passes a juxtaposition one object after the other.
For a fine class passing a juxtaposed string (`passThrough_append`), and for a string passing a juxtaposed string
(`stringCross_append_right`), the passage through `A B` is the passage through `A` followed by the passage through
`B`. So for a letter `a` of the calculus and a word `W`, the passage of the object `a` through the object `W`
(`objPassage`: the passage of the strings, compressed to the objects) is the passage of `a` through the letters of
`W`, one after the other (`wordCable_eq_objPassage`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes MarkedRectangularOperator
  SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **A fine class passes a juxtaposed string through the first string, then through the second.** -/
theorem passThrough_append (b : Bool) : ∀ (A B : List FineLetter) (y : stringWire d (A ++ B)) (u u' : fineWire d b)
    (x : stringWire d (A ++ B)),
    passThrough d b (A ++ B) (y, u) (u', x) = ∑ v, passThrough d b A ((stringAppendEquiv d A B y).1, v)
      (u', (stringAppendEquiv d A B x).1) * passThrough d b B ((stringAppendEquiv d A B y).2, u) (v, (stringAppendEquiv d A B x).2)
  | [], B, y, u, u', x => by
    change passThrough d b B (y, u) (u', x) = ∑ v : fineWire d b, (if v = u' then (1 : ℂ) else 0) *
      passThrough d b B (y, u) (v, x)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | m :: A, B, y, u, u', x => by
    obtain ⟨ym, y₀⟩ := y
    obtain ⟨xm, x₀⟩ := x
    change successiveCarrierPassage (finePass d b m.1) (passThrough d b (A ++ B)) ((ym, y₀), u) (u', (xm, x₀)) =
      ∑ v, successiveCarrierPassage (finePass d b m.1) (passThrough d b A)
          ((ym, (stringAppendEquiv d A B y₀).1), v) (u', (xm, (stringAppendEquiv d A B x₀).1)) *
        passThrough d b B ((stringAppendEquiv d A B y₀).2, u) (v, (stringAppendEquiv d A B x₀).2)
    rw [successiveCarrierPassage_entry]
    simp only [successiveCarrierPassage_entry, passThrough_append b A B, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A string passes a juxtaposed string through the first string, then through the second.** -/
theorem stringCross_append_right : ∀ (L A B : List FineLetter) (y' : stringWire d (A ++ B)) (y x : stringWire d L)
    (x' : stringWire d (A ++ B)),
    stringCross d L (A ++ B) (y', y) (x, x') = ∑ z, stringCross d L A ((stringAppendEquiv d A B y').1, z)
      (x, (stringAppendEquiv d A B x').1) * stringCross d L B ((stringAppendEquiv d A B y').2, y) (z, (stringAppendEquiv d A B x').2)
  | [], A, B, y', y, x, x' => by
    change (if y' = x' then (1 : ℂ) else 0) = ∑ _z : Unit,
      (if (stringAppendEquiv d A B y').1 = (stringAppendEquiv d A B x').1 then (1 : ℂ) else 0) *
        (if (stringAppendEquiv d A B y').2 = (stringAppendEquiv d A B x').2 then (1 : ℂ) else 0)
    rw [Fintype.sum_unique]
    by_cases h : y' = x'
    · subst h; simp
    · have h' : stringAppendEquiv d A B y' ≠ stringAppendEquiv d A B x' := fun e => h ((stringAppendEquiv d A B).injective e)
      rw [if_neg h]
      by_cases h1 : (stringAppendEquiv d A B y').1 = (stringAppendEquiv d A B x').1
      · have h2 : (stringAppendEquiv d A B y').2 ≠ (stringAppendEquiv d A B x').2 := fun e => h' (Prod.ext h1 e)
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  | l :: L₀, A, B, y', y, x, x' => by
    obtain ⟨u', s'⟩ := y
    obtain ⟨u, s⟩ := x
    rw [stringCross_cons]
    refine (successiveCablePassage_apply _ _ y' u' s' u s x').trans ?_
    rw [stringCross_cons, stringCross_cons]
    change _ = ∑ z : fineWire d l.1 × stringWire d L₀,
      successiveCablePassage (passThrough d l.1 A) (stringCross d L₀ A)
          ((stringAppendEquiv d A B y').1, (z.1, z.2)) ((u, s), (stringAppendEquiv d A B x').1) *
        successiveCablePassage (passThrough d l.1 B) (stringCross d L₀ B)
          ((stringAppendEquiv d A B y').2, (u', s')) ((z.1, z.2), (stringAppendEquiv d A B x').2)
    simp only [successiveCablePassage_apply, passThrough_append d l.1 A B, stringCross_append_right L₀ A B]
    rw [← (stringAppendEquiv d A B).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun wA _ => Finset.sum_congr rfl fun wB _ => Finset.sum_comm).trans ?_
    refine (Finset.sum_congr rfl fun wA _ => Finset.sum_comm).trans ?_
    refine (Finset.sum_congr rfl fun wA _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z₀ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun wB _ => Finset.sum_congr rfl fun wA _ => by ring)

/-- The input coordinates of the passage of a letter through a word: the letter, then the string of the word. -/
def passIn (a : Bool × List Bool) (W : List (Bool × List Bool)) (w : wordOf (famX d) ([a] ++ W)) :
    famX d a × stringWire d (wordString W) :=
  (w.1, wordStringEquiv d W w.2)

/-- The output coordinates of the passage of a letter through a word: the string of the word, then the letter. -/
def passOut (a : Bool × List Bool) (W : List (Bool × List Bool)) (w : wordOf (famX d) (W ++ [a])) :
    stringWire d (wordString W) × famX d a :=
  (wordStringEquiv d W (wordAppend (famX d) W [a] w).1, (wordAppend (famX d) W [a] w).2.1)

/-- **The passage of the string of a letter through the string of a word**, on the coordinates of the words. -/
def passWord (a : Bool × List Bool) (W : List (Bool × List Bool)) :
    Matrix (wordOf (famX d) (W ++ [a])) (wordOf (famX d) ([a] ++ W)) ℂ :=
  Matrix.of fun w' w => stringCross d (sideString a.1 a.2) (wordString W) (passOut d a W w') (passIn d a W w)

/-- **The passage of the object of grade zero of a letter through the object of a word**: the passage of their
strings, compressed to the objects. -/
def objPassage (a : Bool × List Bool) (W : List (Bool × List Bool)) :
    Matrix (wordOf (famX d) (W ++ [a])) (wordOf (famX d) ([a] ++ W)) ℂ :=
  wordPartProj d (W ++ [a]) * passWord d a W * wordPartProj d ([a] ++ W)

theorem passWord_nil (a : Bool × List Bool) :
    passWord d a [] = (1 : Matrix (wordOf (famX d) [a]) (wordOf (famX d) [a]) ℂ) := by
  ext ⟨x', ⟨⟩⟩ ⟨x, ⟨⟩⟩
  change stringPass d (fun b => emptyStrandPass (fineWire d b)) (sideString a.1 a.2) ((), x') (x, ()) =
    (1 : Matrix (famX d a × Unit) (famX d a × Unit) ℂ) (x', ()) (x, ())
  rw [stringPass_emptyPass]
  change (if x' = x then (1 : ℂ) else 0) = _
  simp [Matrix.one_apply]

theorem passWord_cons (a b : Bool × List Bool) (W : List (Bool × List Bool)) (yb : famX d b)
    (y' : wordOf (famX d) (W ++ [a])) (x : famX d a) (xb : famX d b) (w₀ : wordOf (famX d) W) :
    passWord d a (b :: W) (yb, y') (x, (xb, w₀)) =
      ∑ z, stringCross d (sideString a.1 a.2) (sideString b.1 b.2) (yb, z) (x, xb) * passWord d a W y' (z, w₀) := by
  change stringCross d (sideString a.1 a.2) (sideString b.1 b.2 ++ wordString W)
      ((stringAppendEquiv d (sideString b.1 b.2) (wordString W)).symm
        (yb, wordStringEquiv d W (wordAppend (famX d) W [a] y').1), (wordAppend (famX d) W [a] y').2.1)
      (x, (stringAppendEquiv d (sideString b.1 b.2) (wordString W)).symm (xb, wordStringEquiv d W w₀)) = _
  rw [stringCross_append_right]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- The coordinates of the middle of the passage of a letter through `b W`: `b a W`, regrouped. -/
def cableMidEquiv (a b : Bool × List Bool) (W : List (Bool × List Bool)) :
    famX d b × wordOf (famX d) ([a] ++ W) ≃ (famX d b × famX d a) × wordOf (famX d) W :=
  (Equiv.prodAssoc _ _ _).symm

/-- The input coordinates of the passage of a letter through `b W`: `a b W`, regrouped. -/
def cableInEquiv (a b : Bool × List Bool) (W : List (Bool × List Bool)) :
    famX d a × (famX d b × wordOf (famX d) W) ≃ (famX d a × famX d b) × wordOf (famX d) W :=
  (Equiv.prodAssoc _ _ _).symm

theorem passWord_cons_eq (a b : Bool × List Bool) (W : List (Bool × List Bool)) :
    passWord d a (b :: W) = (((1 : Matrix (famX d b) (famX d b) ℂ) ⊗ₖ passWord d a W :
        Matrix (famX d b × wordOf (famX d) (W ++ [a])) (famX d b × wordOf (famX d) ([a] ++ W)) ℂ) *
      (stringCross d (sideString a.1 a.2) (sideString b.1 b.2) ⊗ₖ
        (1 : Matrix (wordOf (famX d) W) (wordOf (famX d) W) ℂ)).submatrix (cableMidEquiv d a b W) (cableInEquiv d a b W)) := by
  refine Matrix.ext fun y x => ?_
  obtain ⟨yb, y'⟩ := y
  obtain ⟨xa, xb, w₀⟩ := x
  rw [passWord_cons]
  refine Eq.trans ?_ Matrix.mul_apply.symm
  rw [Fintype.sum_prod_type]
  change _ = ∑ kb : famX d b, ∑ k : famX d a × wordOf (famX d) W,
    ((1 : Matrix (famX d b) (famX d b) ℂ) yb kb * passWord d a W y' k) *
      (stringCross d (sideString a.1 a.2) (sideString b.1 b.2) (kb, k.1) (xa, xb) *
        (1 : Matrix (wordOf (famX d) W) (wordOf (famX d) W) ℂ) k.2 w₀)
  rw [Finset.sum_eq_single yb (fun kb _ hk => Finset.sum_eq_zero fun k _ => by
      rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul, zero_mul])
    (fun h => absurd (Finset.mem_univ yb) h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single w₀ (fun w _ hw => by rw [Matrix.one_apply_ne hw, mul_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ w₀) h)]
  rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
  ring

theorem wordPartProj_cons_in (a b : Bool × List Bool) (W : List (Bool × List Bool)) :
    (wordPartProj d ([a] ++ b :: W) : Matrix (famX d a × (famX d b × wordOf (famX d) W))
        (famX d a × (famX d b × wordOf (famX d) W)) ℂ) =
      ((famProj d a ⊗ₖ famProj d b) ⊗ₖ wordPartProj d W).submatrix (cableInEquiv d a b W) (cableInEquiv d a b W) := by
  ext ⟨x, xb, w⟩ ⟨x', xb', w'⟩
  change famProj d a x x' * (famProj d b xb xb' * wordPartProj d W w w') =
    famProj d a x x' * famProj d b xb xb' * wordPartProj d W w w'
  ring

theorem wordPartProj_cons_mid (a b : Bool × List Bool) (W : List (Bool × List Bool)) :
    (famProj d b ⊗ₖ wordPartProj d ([a] ++ W) : Matrix (famX d b × wordOf (famX d) ([a] ++ W))
        (famX d b × wordOf (famX d) ([a] ++ W)) ℂ) =
      ((famProj d b ⊗ₖ famProj d a) ⊗ₖ wordPartProj d W).submatrix (cableMidEquiv d a b W) (cableMidEquiv d a b W) := by
  ext ⟨xb, x, w⟩ ⟨xb', x', w'⟩
  change famProj d b xb xb' * (famProj d a x x' * wordPartProj d W w w') =
    famProj d b xb xb' * famProj d a x x' * wordPartProj d W w w'
  ring

theorem wordCable_cons_eq (a b : Bool × List Bool) (W : List (Bool × List Bool)) :
    wordCable d a (b :: W) = ((famProj d b ⊗ₖ wordCable d a W :
        Matrix (famX d b × wordOf (famX d) (W ++ [a])) (famX d b × wordOf (famX d) ([a] ++ W)) ℂ) *
      (xcross d (sideString a.1 a.2) (sideString b.1 b.2) ⊗ₖ wordPartProj d W).submatrix (cableMidEquiv d a b W)
        (cableInEquiv d a b W)) := by
  rw [wordCable]
  congr 1
  · ext ⟨xb, y⟩ ⟨xb', y'⟩
    change famProj d b xb xb' * (1 : Matrix Unit Unit ℂ) () () * wordCable d a W y y' = _
    rw [Matrix.one_apply_eq, mul_one]
    rfl

/-- **The passage of a letter through a word, one letter after the other, is the passage of the object of the letter
through the object of the word.** -/
theorem wordCable_eq_objPassage (a : Bool × List Bool) : ∀ W : List (Bool × List Bool),
    wordCable d a W = passWord d a W * wordPartProj d ([a] ++ W) ∧
      wordPartProj d (W ++ [a]) * wordCable d a W = wordCable d a W
  | [] => by
    refine ⟨?_, ?_⟩
    · rw [passWord_nil]
      exact (Matrix.one_mul _).symm
    · exact wordPartProj_idem d [a]
  | b :: W => by
    obtain ⟨ih1, ih2⟩ := wordCable_eq_objPassage a W
    have hx : ((famProj d b ⊗ₖ famProj d a) ⊗ₖ wordPartProj d W) *
        (xcross d (sideString a.1 a.2) (sideString b.1 b.2) ⊗ₖ wordPartProj d W) =
        (stringCross d (sideString a.1 a.2) (sideString b.1 b.2) ⊗ₖ (1 : Matrix (wordOf (famX d) W) (wordOf (famX d) W) ℂ)) *
          ((famProj d a ⊗ₖ famProj d b) ⊗ₖ wordPartProj d W) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, wordPartProj_idem, Matrix.one_mul, xcross_eq,
        ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, gradeZeroProj_idem, gradeZeroProj_idem, ← xcross_eq]
      rfl
    refine ⟨?_, ?_⟩
    · rw [wordCable_cons_eq, ih1, passWord_cons_eq, wordPartProj_cons_in]
      have e1 : (famProj d b ⊗ₖ (passWord d a W * wordPartProj d ([a] ++ W)) :
          Matrix (famX d b × wordOf (famX d) (W ++ [a])) (famX d b × wordOf (famX d) ([a] ++ W)) ℂ) =
          ((1 : Matrix (famX d b) (famX d b) ℂ) ⊗ₖ passWord d a W) * (famProj d b ⊗ₖ wordPartProj d ([a] ++ W)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [e1, wordPartProj_cons_mid, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, hx]
      exact (congrArg _ (Matrix.submatrix_mul_equiv _ _ _ _ _).symm).trans (Matrix.mul_assoc _ _ _).symm
    · have hP : (famProj d b ⊗ₖ wordPartProj d (W ++ [a])) * (famProj d b ⊗ₖ wordCable d a W) =
          famProj d b ⊗ₖ wordCable d a W := by
        rw [← Matrix.mul_kronecker_mul, gradeZeroProj_idem, ih2]
      rw [wordCable_cons_eq]
      exact (Matrix.mul_assoc _ _ _).symm.trans (congrArg (fun A => A * _) hP)

theorem wordCable_eq_objPassage' (a : Bool × List Bool) (W : List (Bool × List Bool)) :
    wordCable d a W = objPassage d a W := by
  obtain ⟨h1, h2⟩ := wordCable_eq_objPassage d a W
  rw [objPassage, ← h2, h1, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
