module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainCopyNat
public import SymPlGH.Evaluation.Odd.Codes.FrameChainPins

/-!
# The image of a point of a new code is an element of the new places (Lemmas 13.19 and 15.17)

Lemma 13.19 (the slot embedding `γ_x`), Lemma 15.17.

* `entry_wordAppend_fst_castAdd`, `entry_headSplit_fst`: the entries of the first part of a point of an appended word,
  and of the new part of a point of the frame word read back along the places;
* `insertAt_newPart_injProj`: **the slot embedding of a code into a place of the new word beside the unit of the old
  word, followed by the permutation diagram and the regular projection, is the slot embedding into the regular frame at
  the place the permutation carries it to**;
* `copyImage_newPlace`: the image of a point of a new code at its slot is the element of the new places at the column
  of the slot embedding into the new word (`newSlotCol`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

section Words

variable {σ : Type} (X : σ → Type)

/-- **The entries of the first part of a point of an appended word.** -/
theorem entry_wordAppend_fst_castAdd : ∀ (b a : List σ) (z : wordOf X (b ++ a)) (j : Fin b.length),
    entry X b (wordAppend X b a z).1 j =
      entry X (b ++ a) z (Fin.cast List.length_append.symm (Fin.castAdd a.length j))
  | [], _, _, j => j.elim0
  | c :: b, a, z, j => by
      refine Fin.cases ?_ (fun j' => ?_) j
      · rfl
      · have e : (Fin.cast List.length_append.symm (Fin.castAdd a.length (Fin.succ j')) :
            Fin ((c :: b) ++ a).length) = Fin.succ (Fin.cast List.length_append.symm (Fin.castAdd a.length j')) := by
          ext
          simp
        rw [e]
        exact entry_wordAppend_fst_castAdd b a z.2 j'

end Words

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- The slot embedding depends on the place only. -/
theorem slotEmb_congr (F' : FrobCodeFamily σ) (w : List σ) {p p' : Fin w.length} (hp : p = p') (s : σ)
    (h : w.get p = s) (h' : w.get p' = s) : F'.slotEmb w p s h = F'.slotEmb w p' s h' := by
  subst hp
  rfl

namespace Coords

variable {a b w : List σ} {π : Fin w.length ≃ Fin (b ++ a).length} {hπ : ∀ i, (b ++ a).get (π i) = w.get i}

/-- **The entries of the new part of a point of the long word**, read back along the places. -/
theorem entry_headSplit_fst (y : wordOf C.X w) (j : Fin b.length) :
    entry C.X b (C.headSplit a b w π hπ y).1 j =
      entry C.X w y (π.symm (Fin.cast List.length_append.symm (Fin.castAdd a.length j))) := by
  rw [headSplit, entry_wordAppend_fst_castAdd]
  show entry C.X (b ++ a) (pointOf C.X (b ++ a) (fun k => entry C.X w y (π.symm k)) _) _ = _
  rw [entry_pointOf]

/-- The place of the long word carrying the place `j` of the new word. -/
abbrev newPlace (π : Fin w.length ≃ Fin (b ++ a).length) (j : Fin b.length) : Fin w.length :=
  π.symm (Fin.cast List.length_append.symm (Fin.castAdd a.length j))

/-- The new place of a slot of `b` carries its sort. -/
theorem newPlace_get (hπ : ∀ i, (b ++ a).get (π i) = w.get i) (j : Fin b.length) :
    w.get (newPlace π j) = b.get j := by
  rw [← hπ, Equiv.apply_symm_apply]
  simp [List.getElem_append_left]

include C in
/-- **The slot embedding into the new word beside the unit of the old word, then the permutation diagram and the
regular projection, is the slot embedding into the regular frame at the place the permutation carries it to.** -/
theorem insertAt_newPart_injProj (j : Fin b.length) (s : σ) (h : b.get j = s) :
    (F.insertAt b j s h ⊗ₘ F.wordUnit a) ≫ F.permDiag w (b ++ a) π hπ ≫ F.injProj w =
      F.slotEmb w (newPlace π j) s ((newPlace_get hπ j).trans h) := by
  apply C.read_injective
  rw [C.read_comp, C.read_comp, read_injProj]
  show dInd (Regular C.X w) * C.read (b ++ a) w (F.permDiag w (b ++ a) π hπ) *
      C.read ([s] ++ []) (b ++ a) (F.insertAt b j s h ⊗ₘ F.wordUnit a) =
    C.read [s] w (F.slotEmb w (newPlace π j) s ((newPlace_get hπ j).trans h))
  rw [read_permDiag, C.read_kron, read_insertAt, read_wordUnit, Matrix.mul_assoc,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, read_slotEmb]
  have hs : ∀ y, C.slotVal j h (C.headSplit a b w π hπ y).1 =
      C.slotVal (newPlace π j) ((newPlace_get hπ j).trans h) y := by
    intro y
    have e1 := C.entry_eq_slotVal j h (C.headSplit a b w π hπ y).1
    have e2 := C.entry_eq_slotVal (newPlace π j) ((newPlace_get hπ j).trans h) y
    rw [entry_headSplit_fst] at e1
    rw [e1] at e2
    exact eq_of_heq (Sigma.mk.inj e2).2
  ext y x
  simp only [dInd, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.kroneckerMap_apply, id, graphMat,
    Matrix.of_apply]
  rw [show (wordAppend C.X b a ((permEquiv C.X (b ++ a) w π hπ).symm y)) = C.headSplit a b w π hπ y from rfl]
  erw [Matrix.kroneckerMap_apply]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id]
  rw [hs y]
  simp only [unitColumn]
  show _ * ((if _ then (1 : ℂ) else 0) * 1) = _
  rw [mul_one]
  rfl

end Coords

end FrobCodeFamily


namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame SymPlGH.Evaluation.Odd.Fine

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The column of the slot embedding of a point of a new code into the new word**: the coordinate `h` of the code at
the place of the point, the units of the other codes. -/
def newSlotCol (t : τ) (x : C.X (Sum.inr t)) (h : ((F.toFrob.sum G M).code (Sum.inr t)).H) :
    Matrix ((F.toFrob.sum G M).word (newWord F G M C)) Unit ℂ :=
  Matrix.of fun q _ => mat ((F.toFrob.sum G M).insertAt (newWord F G M C) (newPos F G M C ⟨t, x⟩) (Sum.inr t)
    (newWord_get F G M C ⟨t, x⟩)) q ((wordOne (fun s => ((F.toFrob.sum G M).code s).H) (Sum.inr t)).symm h)

/-- The place of the frame word carrying the place of a point of a new code in the new word is its place in the
frame word. -/
theorem newPlace_places (t : τ) (x : C.X (Sum.inr t)) :
    Coords.newPlace (a := oldWord τ O.sort) (places F G M C O) (newPos F G M C ⟨t, x⟩) = C.framePos ⟨Sum.inr t, x⟩ := by
  apply (places F G M C O).injective
  rw [Equiv.apply_symm_apply]
  simp only [places, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply, Equiv.sumComm_apply,
    Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply]

/-- **The image of a point of a new code at its slot is the element of the new places at the column of its slot
embedding into the new word** (Lemma 13.19). -/
theorem copyImage_newPlace (t : τ) (i : Fin (Fintype.card (C.X (Sum.inr t))))
    (h : ((F.toFrob.sum G M).code (Sum.inr t)).H) :
    (Matrix.of fun t' (_ : Unit) => R''.copyImage (Sum.inr t) i h t') =
      (newElt F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) R''
        (newSlotCol F G M C t ((Fintype.equivFin (C.X (Sum.inr t))).symm i) h) : Matrix (Fin k') (Fin k') ℂ) *
          C.compUnit R''.ι := by
  set x := (Fintype.equivFin (C.X (Sum.inr t))).symm i
  obtain ⟨C₀⟩ := (F.toFrob.sum G M).nonempty_coords
  have hD := congrArg mat (C₀.insertAt_newPart_injProj (a := oldWord τ O.sort) (π := places F G M C O)
    (hπ := places_get F G M C O) (newPos F G M C ⟨t, x⟩) (Sum.inr t) (newWord_get F G M C ⟨t, x⟩))
  have hD2 : mat (C.frameEmb (Sum.inr t) x) = mat (((F.toFrob.sum G M).insertAt (newWord F G M C)
      (newPos F G M C ⟨t, x⟩) (Sum.inr t) (newWord_get F G M C ⟨t, x⟩) ⊗ₘ
        (F.toFrob.sum G M).wordUnit (oldWord τ O.sort)) ≫
      (F.toFrob.sum G M).permDiag C.frameWord _ (places F G M C O) (places_get F G M C O) ≫
        (F.toFrob.sum G M).injProj C.frameWord) := by
    rw [hD]
    exact congrArg mat (FrobCodeFamily.slotEmb_congr _ _ (newPlace_places F G M C O t x).symm _ _ _)
  have hU : (R''.regElt (permMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) *
      prodCol F G M O (newWord F G M C) (newSlotCol F G M C t x h)
        (mat ((F.toFrob.sum G M).wordUnit (oldWord τ O.sort)))) : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι =
      R''.ιᴴ * (permMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) *
        prodCol F G M O (newWord F G M C) (newSlotCol F G M C t x h)
          (mat ((F.toFrob.sum G M).wordUnit (oldWord τ O.sort)))) := leftAction_unit R''.frobenius _
  rw [newElt, hU, ← R''.conjTranspose_ι_mul_P, Matrix.mul_assoc]
  ext t' u
  cases u
  simp only [Matrix.of_apply, FrobCodeFamily.Coords.FrameResolution.copyImage,
    FrobCodeFamily.Coords.FrameResolution.image_mk, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
  show mat (C.frameEmb (Sum.inr t) x) r ((wordOne (fun s => ((F.toFrob.sum G M).code s).H) (Sum.inr t)).symm h) = _
  rw [hD2, mat_comp, mat_comp, Matrix.mul_assoc]
  rfl

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
