module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewAction
public import SymPlGH.Evaluation.Odd.Codes.FrobPairPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# A copy form is natural for the regular frame once its word vector is central (Section 14)

Theorem 13.16 and Lemma 13.19 (the regular frame on the slotwise product of the frame word, the right action of the
regular frame on an opening through a passage), Section 15 and Lemma 15.17 (the copy
`(γ_i ⊗ 1)(m^* η)` of the centre).

A *copy form* is a sum `Σ_j a_j realize(f_j) (R_{g_j} ⊗ 1)` over a one-point source, with `g_j` the element of the
new places at a column `n_j` of the new word (`copyForm`; `copyFormPair` for the sums over pairs). Both sides of its
naturality for an element of the regular frame are left-linear, so they agree as soon as they agree at the unit.

* `openedRight_onePoint`: the opened right action through the literal exchange of a one-point carrier is the right
  multiplication;
* `ι_permMat_placeMatN`: the compressed column `n ⊗ ι` of the appended word is the element of the new places after the
  chain;
* `eq_regElt_permMat`, `regElt_permMat_mul`, `openedRight_regElt_permMat`: every element of the regular frame is the
  element of a column `u` of the appended word; after the compression `ιᴴ Π` of the appended word its left
  multiplication is the left multiplication by `u`, and its opened right action through the passage of a carrier is the
  full right action of `u` through the cable of the carrier over the appended word;
* `copyForm_unit_word`: the value of a copy form at the unit is the compression of its word vector
  `Σ_j a_j (n_j ⊗ ι) f_j(u ⊗ 1)` (`copyWordVec`);
* `copyForm_natural`, `copyFormPair_natural`: **a copy form is natural for the whole regular frame as soon as its word
  vector is central**: the left multiplication by every column of the appended word agrees on it with the full right
  action of the column through the cable of the target carrier.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y] [DecidableEq Y] [Unique Y]

/-- **The opened right action through the literal exchange of a one-point carrier** is the right multiplication. -/
theorem openedRight_onePoint (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (T : Matrix X X ℂ) :
    openedRight m η (Matrix.of fun (p : Y × X) (q : X × Y) => if p.2 = q.1 then (1 : ℂ) else 0) T =
      frobRight m (T * η) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨a, y⟩ ⟨c, y'⟩
  have hy : y' = y := Subsingleton.elim _ _
  subst hy
  simp only [openedRight, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.of_apply,
    kroneckerMap_apply, Matrix.one_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, Fintype.sum_unique]

/-- **A right multiplication beside the identity of a one-point type commutes with the left multiplications.** -/
theorem leftLin_frobRight_one {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (b : Matrix X Unit ℂ) :
    LeftLin m (frobRight m b ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have e : (1 : Matrix Y Y ℂ) = Matrix.single default default (1 : ℂ) := by
    ext y y'
    simp [Matrix.single_apply, Matrix.one_apply, Subsingleton.elim y default, Subsingleton.elim y' default]
  rw [e]
  exact leftLin_frobRight_kron laws b default default

omit [Unique Y] in
/-- An element of the regular algebra is the left multiplication by its value at the unit. -/
theorem coe_eq_leftAction {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (t : regularAlg m laws) : (t : Matrix X X ℂ) = frobeniusLeftAction m ((t : Matrix X X ℂ) * η) :=
  IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) t.2

omit [Unique Y] in
/-- Two matrices agreeing on every column are equal. -/
theorem ext_of_mul_col {X' : Type} {A B : Matrix X' X ℂ} (h : ∀ v : Matrix X Unit ℂ, A * v = B * v) : A = B := by
  ext i j
  have := congrFun (congrFun (h (Matrix.of fun i' _ => if i' = j then 1 else 0)) i) ()
  simpa [Matrix.mul_apply] using this

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

namespace FrameChain

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) {b : List (σ ⊕ τ)} {π : Fin C.frameWord.length ≃ Fin (b ++ oldWord τ O.sort).length}
  {hπ : ∀ i, (b ++ oldWord τ O.sort).get (π i) = C.frameWord.get i} {k' : ℕ} (R'' : C.FrameResolution k')

/-! ### The appended word beside the tuples -/

/-- **The tuples of the opening beside a column of the new word**: the matrix sending a tuple coordinate `ξ` to the
column `n` of `b` beside the decompressed tuple `ι ξ`. -/
def placeMatN (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) :
    Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) (Fin O.k) ℂ :=
  Matrix.of fun p ξ => n (wordAppend _ b (oldWord τ O.sort) p).1 () *
    O.res.ι (tupWord F G M O.sort (wordAppend _ b (oldWord τ O.sort) p).2) ξ

/-- The placed matrix applied to a column is the product column. -/
theorem placeMatN_mul (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (x : Matrix (Fin O.k) Unit ℂ) :
    placeMatN F G M O n * x =
      prodCol F G M O b n ((O.res.ι * x).submatrix (tupWord F G M O.sort) id) := by
  ext p u
  cases u
  simp only [placeMatN, prodCol, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

include hπ in
/-- **The compressed column of `b` beside the regular tuples is the element of the new places after the chain.** -/
theorem ι_permMat_placeMatN (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) (hb : 0 < Fintype.card {u // Regular C.X b u})
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) :
    R''.ιᴴ * permMat F G M C O b π hπ * placeMatN F G M O n =
      (newElt F G M C O b π hπ R'' n : Matrix (Fin k') (Fin k') ℂ) * chainK F G M C O b π hπ R'' := by
  refine ext_of_mul_col fun x => ?_
  set a := (O.res.ι * x).submatrix (tupWord F G M O.sort) id
  have h1 := congrArg (fun t : regularAlg (C.compMul R''.ι) R''.frobenius =>
    (t : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι)
    (regElt_prodCol F G M C O (π := π) (hπ := hπ) R'' hd hb n a)
  have hl : (R''.regElt (permMat F G M C O b π hπ * prodCol F G M O b n a) :
      Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι =
      R''.ιᴴ * (permMat F G M C O b π hπ * prodCol F G M O b n a) := leftAction_unit R''.frobenius _
  have hs : (oldElt F G M O a : Matrix (Fin O.k) (Fin O.k) ℂ) * O.res.unitCol = x := by
    show frobeniusLeftAction _ _ * O.res.unitCol = _
    rw [leftAction_unit O.res.specialDaggerFrobenius]
    have ha : a.submatrix (tupWord F G M O.sort).symm id = O.res.ι * x := by
      ext i u
      simp [a]
    rw [ha, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]
  have hr : (((newElt F G M C O b π hπ R'' n *
      (frameChain F G M C O b π hπ hd R'' hb).oldImage (oldElt F G M O a) :
        regularAlg (C.compMul R''.ι) R''.frobenius) : Matrix (Fin k') (Fin k') ℂ)) * C.compUnit R''.ι =
      (newElt F G M C O b π hπ R'' n : Matrix (Fin k') (Fin k') ℂ) * chainK F G M C O b π hπ R'' * x := by
    rw [Subalgebra.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    refine congrArg (_ * ·) ?_
    show frobeniusLeftAction (C.compMul R''.ι) (chainK F G M C O b π hπ R'' *
      ((oldElt F G M O a : Matrix (Fin O.k) (Fin O.k) ℂ) * O.res.unitCol)) * C.compUnit R''.ι = _
    rw [leftAction_unit R''.frobenius, hs]
  rw [Matrix.mul_assoc _ (placeMatN F G M O n), placeMatN_mul, Matrix.mul_assoc, ← hl]
  exact h1.trans hr

/-! ### The regular frame on the appended word -/

/-- **Every element of the regular frame is the element of a column of the appended word.** -/
theorem eq_regElt_permMat (t : regularAlg (C.compMul R''.ι) R''.frobenius) :
    t = R''.regElt (permMat F G M C O b π hπ * ((permMat F G M C O b π hπ)ᴴ *
      (R''.ι * ((t : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι)))) := by
  rw [← Matrix.mul_assoc (permMat F G M C O b π hπ)ᴴ, ← Matrix.mul_assoc (permMat F G M C O b π hπ),
    permMat_adj_mul_ι]
  exact R''.regElt_compress t

/-- **The left multiplication by the element of a column of the appended word**, after the compression of the
appended word, is the compression after the left multiplication of the appended word. -/
theorem regElt_permMat_mul (u : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) Unit ℂ) :
    (R''.regElt (permMat F G M C O b π hπ * u) : Matrix (Fin k') (Fin k') ℂ) *
        (R''.ιᴴ * permMat F G M C O b π hπ) =
      R''.ιᴴ * permMat F G M C O b π hπ *
        frobeniusLeftAction (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort)))) u := by
  refine ext_of_mul_col fun y => ?_
  have hu : ∀ w : Matrix C.frameCode.H Unit ℂ,
      (R''.regElt w : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι = R''.ιᴴ * w :=
    fun w => leftAction_unit R''.frobenius _
  have h1 := congrArg (fun t : regularAlg (C.compMul R''.ι) R''.frobenius =>
    (t : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι)
    (R''.regElt_mul (permMat F G M C O b π hπ * u) (permMat F G M C O b π hπ * y))
  rw [hu, Subalgebra.coe_mul, Matrix.mul_assoc, hu, fullMul_permMat] at h1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h1, Matrix.mul_assoc, Matrix.mul_assoc, FrameChain.leftAction_mul]

include hπ in
/-- **The opened right action of the element of a column of the appended word, after the compression of the
appended word**, is the compression after the full right action of the column through the cable of the carrier over
the appended word. -/
theorem openedRight_regElt_permMat {Z : Type} [Fintype Z] [DecidableEq Z] (W : (F.toFrob.sum G M).Carrier Z)
    (u : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) Unit ℂ) :
    openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass W)
        (R''.regElt (permMat F G M C O b π hπ * u) : Matrix (Fin k') (Fin k') ℂ) *
        ((R''.ιᴴ * permMat F G M C O b π hπ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((R''.ιᴴ * permMat F G M C O b π hπ) ⊗ₖ (1 : Matrix Z Z ℂ)) * ((W.cable (b ++ oldWord τ O.sort))ᴴ *
        ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort))))
          (fun q => u q ())) * W.cable (b ++ oldWord τ O.sort)) := by
  have hTη : (R''.regElt (permMat F G M C O b π hπ * u) : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι =
      R''.ιᴴ * (permMat F G M C O b π hπ * u) := leftAction_unit R''.frobenius _
  have hv : (R''.ι *ᵥ fun i => ((R''.regElt (permMat F G M C O b π hπ * u) : Matrix (Fin k') (Fin k') ℂ) *
      C.compUnit R''.ι) i ()) = C.frameCode.P *ᵥ fun i => (permMat F G M C O b π hπ * u) i () := by
    rw [hTη, ← R''.range, ← Matrix.mulVec_mulVec]
    congr 1
  have hR := rightMulM_central C.fullMul C.frameCode.P C.fullMul_mul_one_kronecker_P
    (fun i => (permMat F G M C O b π hπ * u) i ())
  have hC := rightMulM_commute C.fullMul C.frameCode.P C.fullMul_mul_P_kronecker_one
    (fun i => (permMat F G M C O b π hπ * u) i ())
  have hreg : (C.framePass W)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ C.frameCode.P) =
      (C.frameCode.P ⊗ₖ (1 : Matrix Z Z ℂ)) * (C.framePass W)ᴴ := by
    have e := congrArg conjTranspose (R''.framePass_range W)
    rw [R''.range] at e
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, C.frameCode.adj] at e
    exact e.symm
  have hreg' : C.framePass W * (C.frameCode.P ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ C.frameCode.P) * C.framePass W := by
    have e := R''.framePass_range W
    rw [R''.range] at e
    exact e
  have hz : (fun i => (permMat F G M C O b π hπ * u) i ()) =
      permMat F G M C O b π hπ *ᵥ fun q => u q () := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hB : (C.framePass W)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM C.fullMul (permMat F G M C O b π hπ *ᵥ
      fun q => u q ())) * C.framePass W * (permMat F G M C O b π hπ ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (permMat F G M C O b π hπ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((W.cable (b ++ oldWord τ O.sort))ᴴ *
        ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort))))
          (fun q => u q ())) * W.cable (b ++ oldWord τ O.sort)) :=
    cable_rightMulM_permDiag (F := F.toFrob.sum G M) C.frameWord (b ++ oldWord τ O.sort) π hπ W (fun q => u q ())
  have e1 : (R''.ι ⊗ₖ (1 : Matrix Z Z ℂ)) * ((R''.ιᴴ * permMat F G M C O b π hπ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (C.frameCode.P ⊗ₖ (1 : Matrix Z Z ℂ)) * (permMat F G M C O b π hπ ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [← mul_kron_one, ← mul_kron_one, ← Matrix.mul_assoc, R''.range]
  have e2 : ∀ {A : Type} (X : Matrix (C.frameCode.H × Z) A ℂ), C.framePass W * ((C.frameCode.P ⊗ₖ
      (1 : Matrix Z Z ℂ)) * X) = ((1 : Matrix Z Z ℂ) ⊗ₖ C.frameCode.P) * (C.framePass W * X) := by
    intro A X
    rw [← Matrix.mul_assoc, hreg', Matrix.mul_assoc]
  have e3 : ∀ {A : Type} (X : Matrix (Z × C.frameCode.H) A ℂ),
      ((1 : Matrix Z Z ℂ) ⊗ₖ (C.frameCode.P * rightMulM C.fullMul (fun i => (permMat F G M C O b π hπ * u) i ()))) *
        (((1 : Matrix Z Z ℂ) ⊗ₖ C.frameCode.P) * X) = ((1 : Matrix Z Z ℂ) ⊗ₖ C.frameCode.P) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM C.fullMul (fun i => (permMat F G M C O b π hπ * u) i ())) * X) := by
    intro A X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc, ← hC, ← Matrix.mul_assoc, C.frameCode.idem]
  have e4 : ∀ {A : Type} (X : Matrix (Z × C.frameCode.H) A ℂ), (C.framePass W)ᴴ *
      (((1 : Matrix Z Z ℂ) ⊗ₖ C.frameCode.P) * X) = (C.frameCode.P ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((C.framePass W)ᴴ * X) := by
    intro A X
    rw [← Matrix.mul_assoc, hreg, Matrix.mul_assoc]
  have e5 : ∀ {A : Type} (X : Matrix (C.frameCode.H × Z) A ℂ), (R''.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
      ((C.frameCode.P ⊗ₖ (1 : Matrix Z Z ℂ)) * X) = (R''.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * X := by
    intro A X
    rw [← Matrix.mul_assoc, ← mul_kron_one, R''.conjTranspose_ι_mul_P]
  rw [FrobCodeFamily.Coords.FrameResolution.openedRight_carrierPass, hv, hR]
  simp only [Matrix.mul_assoc]
  rw [e1, e2, e3, e4, e5, mul_kron_one, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [hz]
  simp only [Matrix.mul_assoc] at hB
  exact hB

/-! ### Copy forms -/

section CopyForm

variable (π hπ)

variable {Y Z J : Type} [Fintype Y] [DecidableEq Y] [Unique Y] [Fintype Z] [DecidableEq Z] [Fintype J]
  (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) (hb : 0 < Fintype.card {u // Regular C.X b u})
  (a : J → ℂ) (n : J → Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (f : J → Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ)

/-- **A copy form** over a one-point source: `Σ_j a_j realize(f_j) (R_{g_j} ⊗ 1)`, with `g_j` the element of the new
places at the column `n_j`. -/
def copyForm : Matrix (Fin k' × Z) (Fin k' × Y) ℂ :=
  ∑ j, a j • ((frameChain F G M C O b π hπ hd R'' hb).realizeMat (f j) *
    (frobRight (C.compMul R''.ι) ((newElt F G M C O b π hπ R'' (n j) : Matrix (Fin k') (Fin k') ℂ) *
      C.compUnit R''.ι) ⊗ₖ (1 : Matrix Y Y ℂ)))

/-- A copy form commutes with the left multiplications. -/
theorem leftLin_copyForm : LeftLin (C.compMul R''.ι) (copyForm F G M C O π hπ R'' hd hb a n f) :=
  leftLin_sum _ _ fun j _ => by
    intro x
    rw [Matrix.smul_mul, Matrix.mul_smul,
      leftLin_mul (leftLin_frobRight_one R''.frobenius _) ((frameChain F G M C O b π hπ hd R'' hb).leftLin_realizeMat
        (f j)) x]

/-- **The value of a copy form at the unit**: `Σ_j a_j (g_j K ⊗ 1) f_j(u ⊗ 1)`. -/
theorem copyForm_unit (hf : ∀ j, LeftLin (F.compMulOf O.sort O.res.ι) (f j)) :
    copyForm F G M C O π hπ R'' hd hb a n f * (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ j, a j • ((((newElt F G M C O b π hπ R'' (n j) : Matrix (Fin k') (Fin k') ℂ) *
        chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Z Z ℂ)) * (f j * (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ)))) := by
  unfold copyForm
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul]
  congr 1
  set Ch := frameChain F G M C O b π hπ hd R'' hb
  set A := (newElt F G M C O b π hπ R'' (n j) : Matrix (Fin k') (Fin k') ℂ)
  have hA : A = frobeniusLeftAction (C.compMul R''.ι) (A * C.compUnit R''.ι) :=
    coe_eq_leftAction R''.frobenius (newElt F G M C O b π hπ R'' (n j))
  have hR : frobRight (C.compMul R''.ι) (A * C.compUnit R''.ι) * C.compUnit R''.ι = A * C.compUnit R''.ι := by
    rw [frobRight_mul_eq, show frobeniusLeftAction (C.compMul R''.ι) (C.compUnit R''.ι) = 1 from
      R''.frobenius.leftUnit, Matrix.one_mul]
  have hu : C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ) = (Ch.K ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Ch.unit]
  calc Ch.realizeMat (f j) * (frobRight (C.compMul R''.ι) (A * C.compUnit R''.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))
      = Ch.realizeMat (f j) * (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hR,
          Matrix.one_mul]
    _ = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * Ch.realizeMat (f j) * (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        conv_lhs => rw [hA]
        conv_rhs => rw [hA]
        rw [Ch.leftLin_realizeMat (f j)]
    _ = _ := by
        rw [hu, Matrix.mul_assoc, ← Matrix.mul_assoc (Ch.realizeMat (f j)), Ch.realizeMat_wire (hf j)]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rfl


/-- **The word vector of a copy form**: `Σ_j a_j (n_j ⊗ ι) f_j(u ⊗ 1)` on the appended word beside the carrier. -/
def copyWordVec : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort) × Z) (Unit × Y) ℂ :=
  ∑ j, a j • ((placeMatN F G M O (n j) ⊗ₖ (1 : Matrix Z Z ℂ)) * (f j * (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ))))

/-- **The value of a copy form at the unit is the compression of its word vector.** -/
theorem copyForm_unit_word (hf : ∀ j, LeftLin (F.compMulOf O.sort O.res.ι) (f j)) :
    copyForm F G M C O π hπ R'' hd hb a n f * (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((R''.ιᴴ * permMat F G M C O b π hπ) ⊗ₖ (1 : Matrix Z Z ℂ)) * copyWordVec F G M O a n f := by
  rw [copyForm_unit F G M C O π hπ R'' hd hb a n f hf, copyWordVec, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc ((R''.ιᴴ * permMat F G M C O b π hπ) ⊗ₖ (1 : Matrix Z Z ℂ))
    (placeMatN F G M O (n j) ⊗ₖ (1 : Matrix Z Z ℂ)), ← mul_kron_one,
    ι_permMat_placeMatN F G M C O (π := π) (hπ := hπ) R'' hd hb]

/-- **A copy form is natural for the whole regular frame** (Section 15 and Lemma 15.17) as soon as its word vector is
central for the appended word: the left multiplication by every column of the appended word agrees on it with the
full right action of the column through the cable of the target carrier over the appended word. -/
theorem copyForm_natural (hf : ∀ j, LeftLin (F.compMulOf O.sort O.res.ι) (f j)) (WZ : (F.toFrob.sum G M).Carrier Z)
    (hcent : ∀ u : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) Unit ℂ,
      (frobeniusLeftAction (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort)))) u ⊗ₖ
          (1 : Matrix Z Z ℂ)) * copyWordVec F G M O a n f =
        (WZ.cable (b ++ oldWord τ O.sort))ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ
          rightMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort)))) (fun q => u q ())) *
            WZ.cable (b ++ oldWord τ O.sort) * copyWordVec F G M O a n f)
    (t : regularAlg (C.compMul R''.ι) R''.frobenius) :
    copyForm F G M C O π hπ R'' hd hb a n f * openedRight (C.compMul R''.ι) (C.compUnit R''.ι)
        (Matrix.of fun (p : Y × Fin k') (q : Fin k' × Y) => if p.2 = q.1 then (1 : ℂ) else 0)
        (t : Matrix (Fin k') (Fin k') ℂ) =
      openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass WZ) (t : Matrix (Fin k') (Fin k') ℂ) *
        copyForm F G M C O π hπ R'' hd hb a n f := by
  obtain ⟨u, rfl⟩ : ∃ u, t = R''.regElt (permMat F G M C O b π hπ * u) :=
    ⟨_, eq_regElt_permMat F G M C O (π := π) (hπ := hπ) R'' t⟩
  set T := (R''.regElt (permMat F G M C O b π hπ * u) : Matrix (Fin k') (Fin k') ℂ) with hTdef
  set Q := copyForm F G M C O π hπ R'' hd hb a n f
  have cZu := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R'' WZ
  have passZ := fun y' v x y'' y => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R'' WZ y' v x y y''
  have hT : T = frobeniusLeftAction (C.compMul R''.ι) (T * C.compUnit R''.ι) :=
    coe_eq_leftAction R''.frobenius (R''.regElt (permMat F G M C O b π hπ * u))
  have hQ := leftLin_copyForm F G M C O π hπ R'' hd hb a n f
  have hOR := leftLin_openedRight R''.frobenius cZu.1 cZu.2 passZ T
  rw [openedRight_onePoint]
  refine sub_eq_zero.mp (eq_zero_of_leftLin_wire R''.frobenius (C.compUnit R''.ι) (η := (1 : Matrix Unit Unit ℂ))
    (Matrix.mul_one _) (leftLin_sub (leftLin_mul (leftLin_frobRight_one R''.frobenius _) hQ)
      (leftLin_mul hQ hOR)) ?_)
  have h1 : (frobRight (C.compMul R''.ι) (T * C.compUnit R''.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (T ⊗ₖ (1 : Matrix Y Y ℂ)) * (C.compUnit R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frobRight_mul_eq,
      show frobeniusLeftAction (C.compMul R''.ι) (C.compUnit R''.ι) = 1 from R''.frobenius.leftUnit, Matrix.one_mul]
  have hW := copyForm_unit_word F G M C O π hπ R'' hd hb a n f hf
  have hL := regElt_permMat_mul F G M C O (π := π) (hπ := hπ) R'' u
  rw [← hTdef] at hL
  have hO := openedRight_regElt_permMat F G M C O (π := π) (hπ := hπ) R'' WZ u
  rw [← hTdef] at hO
  rw [Matrix.sub_mul, Matrix.mul_assoc Q, h1, ← Matrix.mul_assoc Q]
  conv_lhs => rw [hT]
  rw [hQ, ← hT, Matrix.mul_assoc _ Q, hW, Matrix.mul_assoc _ Q, hW, ← Matrix.mul_assoc,
    ← mul_kron_one, hL, mul_kron_one, Matrix.mul_assoc, hcent u, ← Matrix.mul_assoc
      (openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass WZ) T), hO]
  simp only [Matrix.mul_assoc, sub_self]

/-! ### Copy forms indexed by pairs -/

variable {H : Type} [Fintype H] (c : ℂ) (v : H → H → ℂ) (g : H → Matrix (Fin k') Unit ℂ)
  (fp : H → Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ)

/-- **A copy form indexed by pairs**: `c Σ_h Σ_h' v(h,h') realize(f_{h'}) (R_{g_h} ⊗ 1)`. -/
def copyFormPair : Matrix (Fin k' × Z) (Fin k' × Y) ℂ :=
  c • ∑ h, ∑ h', v h h' • ((frameChain F G M C O b π hπ hd R'' hb).realizeMat (fp h') *
    (frobRight (C.compMul R''.ι) (g h) ⊗ₖ (1 : Matrix Y Y ℂ)))

/-- A copy form indexed by pairs, with `g_h` the element of the new places at the column `n_h`, is a copy form. -/
theorem copyFormPair_eq (nh : H → Matrix ((F.toFrob.sum G M).word b) Unit ℂ)
    (hg : ∀ h, g h = (newElt F G M C O b π hπ R'' (nh h) : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι) :
    copyFormPair F G M C O π hπ R'' hd hb c v g fp =
      copyForm F G M C O π hπ R'' hd hb (fun p : H × H => c * v p.1 p.2) (fun p => nh p.1) (fun p => fp p.2) := by
  rw [copyFormPair, copyForm, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [smul_smul, hg h]

/-- **A copy form indexed by pairs is natural for the whole regular frame as soon as its word vector is central**,
for a source passage equal to the literal exchange of the one-point source. -/
theorem copyFormPair_natural (hf : ∀ h, LeftLin (F.compMulOf O.sort O.res.ι) (fp h))
    (nh : H → Matrix ((F.toFrob.sum G M).word b) Unit ℂ)
    (hg : ∀ h, g h = (newElt F G M C O b π hπ R'' (nh h) : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι)
    (WZ : (F.toFrob.sum G M).Carrier Z) {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ}
    (hcY : cY = Matrix.of fun (p : Y × Fin k') (q : Fin k' × Y) => if p.2 = q.1 then (1 : ℂ) else 0)
    (hcent : ∀ u : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) Unit ℂ,
      (frobeniusLeftAction (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort)))) u ⊗ₖ
          (1 : Matrix Z Z ℂ)) *
          copyWordVec F G M O (fun p : H × H => c * v p.1 p.2) (fun p => nh p.1) (fun p => fp p.2) =
        (WZ.cable (b ++ oldWord τ O.sort))ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ
          rightMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort)))) (fun q => u q ())) *
            WZ.cable (b ++ oldWord τ O.sort) *
              copyWordVec F G M O (fun p : H × H => c * v p.1 p.2) (fun p => nh p.1) (fun p => fp p.2))
    (t : regularAlg (C.compMul R''.ι) R''.frobenius) :
    copyFormPair F G M C O π hπ R'' hd hb c v g fp * openedRight (C.compMul R''.ι) (C.compUnit R''.ι) cY
        (t : Matrix (Fin k') (Fin k') ℂ) =
      openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass WZ) (t : Matrix (Fin k') (Fin k') ℂ) *
        copyFormPair F G M C O π hπ R'' hd hb c v g fp := by
  rw [hcY, copyFormPair_eq F G M C O π hπ R'' hd hb c v g fp nh hg]
  exact copyForm_natural F G M C O π hπ R'' hd hb (fun p : H × H => c * v p.1 p.2) (fun p => nh p.1)
    (fun p => fp p.2) (fun p => hf p.2) WZ hcent t

end CopyForm

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
