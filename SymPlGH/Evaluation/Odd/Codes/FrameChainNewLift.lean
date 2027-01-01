module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewAction

/-!
# The action of the new places through the lift of a map to the word of the new places and the old word

Theorem 13.16, Lemma 13.19 and Section 15.

A map `f` of the old openings lifts to the word of the new places followed by the old word as the identity of the new
places beside the decompressed map on the old word (`liftNew`). The regular unit of the new places before the
decompressed tuples carries `f` to its lift (`headLift_mul`), and the compressions to the tuples beside a column of the
new places carry the lift back to `f` (`placeLift_mul`). So `f` commutes with the actions of the new places on the old
openings (`newPlaceAct`) as soon as its lift commutes with the full right actions of the new places through the cables
over the appended word, on the range of the regular unit of the new places (`comm_newPlaceAct_of_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

namespace FrameChain

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  (b : List (σ ⊕ τ))

/-- The decompressed tuples of the opening on the coordinates of the old word. -/
def tupIota : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort)) (Fin O.k) ℂ :=
  O.res.ι.submatrix (tupWord F G M O.sort) id

/-- The tuple inclusion is an isometry. -/
theorem tupIota_iso : (tupIota F G M O)ᴴ * tupIota F G M O = 1 := by
  rw [tupIota, conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (tupWord F G M O.sort) _]
  simpa using O.res.iso

/-- The coordinates of the appended word beside a carrier, split into the new places and the old word. -/
def placeSplitEquiv (W : Type) :
    (F.toFrob.sum G M).word (b ++ oldWord τ O.sort) × W ≃
      (F.toFrob.sum G M).word b × ((F.toFrob.sum G M).word (oldWord τ O.sort) × W) :=
  ((wordAppend _ b (oldWord τ O.sort)).prodCongr (Equiv.refl W)).trans (Equiv.prodAssoc _ _ W)

/-- **The lift of a map of the old openings** to the word of the new places followed by the old word: the identity of
the new places beside the decompressed map. -/
def liftNew {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort) × Z) ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort) × Y)
      ℂ :=
  ((1 : Matrix ((F.toFrob.sum G M).word b) ((F.toFrob.sum G M).word b) ℂ) ⊗ₖ
    ((tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * f * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)))).submatrix
    (placeSplitEquiv F G M O b Z) (placeSplitEquiv F G M O b Y)

/-- A column of the new places beside the decompressed tuples, beside a carrier. -/
theorem kron_col_tupIota {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix ((F.toFrob.sum G M).word b) Unit ℂ)
    (A : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) (Fin O.k) ℂ)
    (hA : ∀ p ξ, A p ξ = c (wordAppend _ b (oldWord τ O.sort) p).1 () *
      tupIota F G M O (wordAppend _ b (oldWord τ O.sort) p).2 ξ) :
    A ⊗ₖ (1 : Matrix Y Y ℂ) = (c ⊗ₖ (tupIota F G M O ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (placeSplitEquiv F G M O b Y)
      (Equiv.punitProd (Fin O.k × Y)).symm := by
  ext ⟨p, y⟩ ⟨ξ, y'⟩
  simp [placeSplitEquiv, Matrix.kroneckerMap_apply, hA, mul_assoc]

omit [DecidableEq τ] in
/-- A map beside the identity of the one-point set. -/
theorem one_unit_kronecker {A B : Type} (f : Matrix A B ℂ) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ f).submatrix (Equiv.punitProd A).symm (Equiv.punitProd B).symm = f := by
  ext a c
  simp [Matrix.kroneckerMap_apply]

/-- The regular unit of the new places. -/
abbrev regUnitCol : Matrix ((F.toFrob.sum G M).word b) Unit ℂ :=
  mat ((F.toFrob.sum G M).wordUnit b ≫ (F.toFrob.sum G M).injProj b)

/-- The regular unit of the new places before the decompressed tuples. -/
theorem headPartMat_mul_ι (p : (F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) (ξ : Fin O.k) :
    (headPartMat F G M O b * O.res.ι) p ξ = regUnitCol F G M b (wordAppend _ b (oldWord τ O.sort) p).1 () *
      tupIota F G M O (wordAppend _ b (oldWord τ O.sort) p).2 ξ := by
  set a : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort)) Unit ℂ := Matrix.of fun j _ => tupIota F G M O j ξ
  have e := congrFun (congrFun (mat_headPart_mul F G M O b a) p) ()
  rw [wordProj_oldWord, Matrix.one_mul] at e
  have e2 : (headPartMat F G M O b * O.res.ι) p ξ = (mat (headPart F G M O b) * a) p () := by
    simp only [headPartMat, Matrix.mul_apply, Matrix.submatrix_apply, id, a, Matrix.of_apply, tupIota]
    rw [sum_tup F G M O.sort]
    simp
  rw [e2, e]
  rfl

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The regular unit of the new places before the decompressed tuples carries a map of the old openings to its
lift.** -/
theorem headLift_mul (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Z Z ℂ)) * f =
      liftNew F G M O b f * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hT : ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (tupIota F G M O ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, tupIota_iso, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [kron_col_tupIota F G M O b (regUnitCol F G M b) _ (headPartMat_mul_ι F G M O b),
    kron_col_tupIota F G M O b (regUnitCol F G M b) _ (headPartMat_mul_ι F G M O b), liftNew]
  conv_lhs => rw [← one_unit_kronecker f]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc _ _ (tupIota F G M O ⊗ₖ _),
    hT, Matrix.mul_one]

/-- **The compression to the tuples beside a column of the new places carries the lift back to the map.** -/
theorem placeLift_mul (β : (F.toFrob.sum G M).word b) (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    ((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * liftNew F G M O b f =
      f * ((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hT : ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, tupIota_iso, Matrix.one_mul, Matrix.one_kronecker_one]
  have hP : ∀ (W : Type) [Fintype W] [DecidableEq W], (placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix W W ℂ) =
      ((placeColumn F G M b β)ᴴ ⊗ₖ ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix W W ℂ))).submatrix
        (Equiv.punitProd (Fin O.k × W)).symm (placeSplitEquiv F G M O b W) := by
    intro W _ _
    rw [← Matrix.conjTranspose_one, ← Matrix.conjTranspose_kronecker,
      kron_col_tupIota F G M O b (placeColumn F G M b β) (placeMat F G M O b β) (fun p ξ => rfl),
      Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hP Z, hP Y, liftNew]
  conv_rhs => rw [← one_unit_kronecker f]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT,
    Matrix.one_mul]

/-- **A map of the old openings commutes with the actions of the new places as soon as its lift commutes with the
full right action of the new places through the cables over the appended word**, on the range of the regular unit of
the new places before the decompressed tuples. -/
theorem comm_newPlaceAct_of_lift (WY : (F.toFrob.sum G M).Carrier Y) (WZ : (F.toFrob.sum G M).Carrier Z)
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ)
    (h : newCable F G M O WZ n * liftNew F G M O b f * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      liftNew F G M O b f * newCable F G M O WY n * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (β : (F.toFrob.sum G M).word b) :
    f * newPlaceAct F G M O WY n β = newPlaceAct F G M O WZ n β * f := by
  unfold newPlaceAct
  calc f * (((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * newCable F G M O WY n *
        ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (f * ((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) * (newCable F G M O WY n *
          ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ))) := by simp only [Matrix.mul_assoc]
    _ = ((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (liftNew F G M O b f * newCable F G M O WY n *
          ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← placeLift_mul]
        simp only [Matrix.mul_assoc]
    _ = ((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * newCable F G M O WZ n *
          (liftNew F G M O b f * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← h]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← headLift_mul]
        simp only [Matrix.mul_assoc]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
