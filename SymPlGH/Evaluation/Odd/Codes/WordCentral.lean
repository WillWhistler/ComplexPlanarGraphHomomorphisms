module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainCopyNat
public import SymPlGH.Evaluation.Odd.Record.FullPowerRep

/-!
# Central vectors of the opened word algebra (Theorem 13.16 and Lemma 13.19)

Section 13 (the factors are multiplied slotwise, interleaved by the symmetries), Lemma 13.19 (the right
action through the passage of a carrier).

For a word `w` of a family of codes on their whole spaces and a carrier `W`, a vector `V` beside the carrier is
*central* at a column `u` of the word when the left multiplication by `u` agrees on `V` with the full right action of
`u` through the cable of `W` (`WordCentral`). The columns at which `V` is central are closed under the slotwise
product (`wordCentral_mul`: the right actions through the cable are an anti-representation commuting with the left
multiplications) and under linear combinations. On an appended word `b ++ a` every column is a combination of
products of a column of `b` beside the unit of `a` and the unit of `b` beside a column of `a`, so **`V` is central at
every column as soon as it is central at the columns of the two parts** (`wordCentral_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)
  {Y Q : Type} [Fintype Y] [DecidableEq Y] (W : F.Carrier Y)

/-- The slotwise product of a word on the pairs of points. -/
abbrev wordM (w : List σ) : Matrix (F.word w) (F.word w × F.word w) ℂ := wordPairMul (mat (F.wordMul w))

/-- **A vector beside a carrier is central at a column of the word**: the left multiplication by the column agrees on
it with the full right action of the column through the cable of the carrier. -/
def WordCentral (w : List σ) (V : Matrix (F.word w × Y) Q ℂ) (u : Matrix (F.word w) Unit ℂ) : Prop :=
  (frobeniusLeftAction (F.wordM w) u ⊗ₖ (1 : Matrix Y Y ℂ)) * V =
    (W.cable w)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) * W.cable w * V

/-- **The slotwise product of a word of codes on their whole spaces is a special dagger Frobenius algebra.** -/
theorem wordM_laws (w : List σ) (hP : F.wordProj w = 1) :
    SpecialDaggerFrobeniusMatrix (F.wordM w) (mat (F.wordUnit w)) 1 := by
  have h := (F.fullFrob w).toFrobCode.frob
  rw [show (F.fullFrob w).toFrobCode.P = F.wordProj w from rfl, hP] at h
  exact h

/-- The cable passes the slotwise product, on the points. -/
theorem cable_passMul (w : List σ) (y' : Y) (v x : F.word w) (y : Y) (y'' : F.word w) :
    ∑ t, W.cable w (y', v) (t, y) * F.wordM w t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, W.cable w (y₁, s) (y'', y) * W.cable w (y', t) (x, y₁) * F.wordM w v (t, s) := by
  have h := MatrixPassNatural.submatrix_source (W.cable_natural (mat_isDiagram (F.wordMul w)))
    (wordAppend (fun t => (F.code t).H) w w).symm
  rw [← W.successive_cable] at h
  exact passNatural_successive_apply h y' v x y y''

/-- The full right action of a column through the cable is the opened right action of its left multiplication. -/
theorem cableAct_eq_openedRight (w : List σ) (hP : F.wordProj w = 1) (u : Matrix (F.word w) Unit ℂ) :
    (W.cable w)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM w) (fun q => u q ())) * W.cable w =
      openedRight (F.wordM w) (mat (F.wordUnit w)) (W.cable w) (frobeniusLeftAction (F.wordM w) u) := by
  unfold openedRight
  rw [leftAction_unit (F.wordM_laws w hP)]
  rfl

variable {F W}

/-- Central vectors of the word algebra are closed under addition. -/
theorem wordCentral_add {w : List σ} {V : Matrix (F.word w × Y) Q ℂ} {u u' : Matrix (F.word w) Unit ℂ}
    (h : F.WordCentral W w V u) (h' : F.WordCentral W w V u') : F.WordCentral W w V (u + u') := by
  unfold WordCentral at *
  have e1 : frobeniusLeftAction (F.wordM w) (u + u') = frobeniusLeftAction (F.wordM w) u +
      frobeniusLeftAction (F.wordM w) u' := leftAction_add u u'
  have e2 : rightMulM (F.wordM w) (fun q => (u + u') q ()) =
      rightMulM (F.wordM w) (fun q => u q ()) + rightMulM (F.wordM w) (fun q => u' q ()) := by
    ext i j
    simp [rightMulM, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [e1, e2, Matrix.add_kronecker, Matrix.add_mul, h, h', Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul]

/-- Central vectors of the word algebra are closed under scalar multiplication. -/
theorem wordCentral_smul {w : List σ} {V : Matrix (F.word w × Y) Q ℂ} {u : Matrix (F.word w) Unit ℂ} (c : ℂ)
    (h : F.WordCentral W w V u) : F.WordCentral W w V (c • u) := by
  unfold WordCentral at *
  have e1 : frobeniusLeftAction (F.wordM w) (c • u) = c • frobeniusLeftAction (F.wordM w) u := leftAction_smul c u
  have e2 : rightMulM (F.wordM w) (fun q => (c • u) q ()) = c • rightMulM (F.wordM w) (fun q => u q ()) := by
    ext i j
    simp [rightMulM, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
  rw [e1, e2, Matrix.smul_kronecker, Matrix.smul_mul, h, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul]

/-- Central vectors of the word algebra are closed under finite sums. -/
theorem wordCentral_sum {w : List σ} {V : Matrix (F.word w × Y) Q ℂ} {κ : Type} (s : Finset κ)
    (u : κ → Matrix (F.word w) Unit ℂ) (h : ∀ i ∈ s, F.WordCentral W w V (u i)) :
    F.WordCentral W w V (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := wordCentral_smul (F := F) (W := W) (V := V) (u := 0) 0 (by
      unfold WordCentral
      have e2 : rightMulM (F.wordM w) (fun q => (0 : Matrix (F.word w) Unit ℂ) q ()) = 0 := by
        ext i j
        simp [rightMulM]
      rw [leftAction_zero, e2, Matrix.zero_kronecker, Matrix.kronecker_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul])
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact wordCentral_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The columns at which a vector is central are closed under the slotwise product.** -/
theorem wordCentral_mul {w : List σ} (hP : F.wordProj w = 1) {V : Matrix (F.word w × Y) Q ℂ}
    {u u' : Matrix (F.word w) Unit ℂ} (h : F.WordCentral W w V u) (h' : F.WordCentral W w V u') :
    F.WordCentral W w V (frobeniusLeftAction (F.wordM w) u * u') := by
  have laws := F.wordM_laws w hP
  have cu := W.cable_unitary w
  have hS : frobeniusLeftAction (F.wordM w) u ∈ regularAlg (F.wordM w) laws :=
    frobeniusLeftAction_intertwines _ _ laws.assoc
  have hL := leftLin_openedRight laws cu.1 cu.2 (fun y' v x y'' y => cable_passMul F W w y' v x y y'')
    (frobeniusLeftAction (F.wordM w) u')
  unfold WordCentral at *
  rw [cableAct_eq_openedRight F W w hP] at h h' ⊢
  rw [leftAction_leftAction laws, openedRight_mul laws cu.2 hS, mul_kron_one, Matrix.mul_assoc, h',
    ← Matrix.mul_assoc, ← hL u, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

variable (F) in
/-- **The identity of a word of codes on their whole spaces is the identity matrix.** -/
theorem wordProj_eq_one (hP : ∀ s, (F.code s).P = 1) : ∀ w : List σ, F.wordProj w = 1
  | [] => rfl
  | s :: w => by
    show wordKron (F.projGen s) (F.wordProj w) = 1
    rw [wordProj_eq_one hP w, projGen, hP s, Matrix.submatrix_one_equiv]
    exact wordKron_one_one

/-! ### Appended words -/

/-- The column of an appended word with given columns on its two parts. -/
def appCol (b a : List σ) (n : Matrix (F.word b) Unit ℂ) (x : Matrix (F.word a) Unit ℂ) :
    Matrix (F.word (b ++ a)) Unit ℂ :=
  Matrix.of fun p _ => n (wordAppend _ b a p).1 () * x (wordAppend _ b a p).2 ()

variable (F) in
/-- **The column of both parts is the product of the column of the first part beside the unit of the second and the
unit of the first beside the column of the second**, for codes on their whole spaces. -/
theorem appCol_eq_mul (b a : List σ) (hP : F.wordProj (b ++ a) = 1) (n : Matrix (F.word b) Unit ℂ)
    (x : Matrix (F.word a) Unit ℂ) :
    appCol b a n x = frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a n (mat (F.wordUnit a))) *
      appCol b a (mat (F.wordUnit b)) x := by
  rw [FrameChain.leftAction_mul]
  ext i u
  cases u
  have h := F.wordMul_append_unitVecs b a (fun p => n p ()) (fun p => x p ()) i
  rw [hP, Matrix.one_mulVec] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [columnTensor_apply, appCol, Matrix.of_apply, wordPairMul, Matrix.submatrix_apply, id]
  rw [h]

variable (F W) in
/-- **A vector is central at every column of an appended word as soon as it is central at the columns of the first
part beside the unit of the second and at the unit of the first part beside the columns of the second**, for codes on
their whole spaces. -/
theorem wordCentral_of_parts (b a : List σ) (hP : F.wordProj (b ++ a) = 1)
    (V : Matrix (F.word (b ++ a) × Y) Q ℂ)
    (hN : ∀ n, F.WordCentral W (b ++ a) V (appCol b a n (mat (F.wordUnit a))))
    (hO : ∀ x, F.WordCentral W (b ++ a) V (appCol b a (mat (F.wordUnit b)) x))
    (u : Matrix (F.word (b ++ a)) Unit ℂ) : F.WordCentral W (b ++ a) V u := by
  have hu : u = ∑ q : F.word b × F.word a, u ((wordAppend _ b a).symm q) () •
      appCol b a (Matrix.single q.1 () 1) (Matrix.single q.2 () 1) := by
    ext p v
    cases v
    rw [Matrix.sum_apply, Finset.sum_eq_single (wordAppend _ b a p)]
    · simp [appCol, Matrix.single_apply]
    · intro q _ hq
      simp only [Matrix.smul_apply, appCol, Matrix.of_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h1 : q.1 = (wordAppend _ b a p).1
      · by_cases h2 : q.2 = (wordAppend _ b a p).2
        · exact absurd (Prod.ext h1 h2) hq
        · simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hu]
  refine wordCentral_sum _ _ fun q _ => wordCentral_smul _ ?_
  rw [appCol_eq_mul F b a hP]
  exact wordCentral_mul hP (hN _) (hO _)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
