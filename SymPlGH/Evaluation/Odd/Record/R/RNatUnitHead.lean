module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# The head diagram with the unit of the new codes in place of their regular unit

Lemma 13.19 (the regular frame: its regular part `K = OA` consists of the bijective lists; the unit of the
codes and the regular unit), Lemma 15.17 (the old reference inside the extended one).

The head diagram of the chain of the old reference carries the regular unit of the new word `b` beside the old word
(`FrobCodeFamily.headDiag`). Its unit form `FrobCodeFamily.unitHeadDiag` carries the unit of `b` instead: it is drawn
from units and permutation diagrams alone, and it reads as the indicator of the points whose old part is the given
point (`Coords.read_unitHeadDiag`). When `b` shares no letter with the old word, the two agree after the regular
projection of the long word (`Coords.unitHeadDiag_injProj`): a regular point of the long word has a regular `b` part.
So at a resolution of the regular frame the chain of the old reference reads through the unit head diagram
(`FrameChain.Jw_unitHeadMat`). The compressed unit of the regular frame is that of the full frame
(`Coords.compUnit_eq_fullUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames CopyFrame
  FrobCodeFamily
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The unit head diagram**: the unit of a word `b` before the identity of a word `a`, carried to a word `w` by a
bijection of the places keeping the letters. -/
def unitHeadDiag (a b w : List σ) (π : Fin w.length ≃ Fin (b ++ a).length)
    (hπ : ∀ i, (b ++ a).get (π i) = w.get i) : (⟨a⟩ : F.Diag) ⟶ ⟨w⟩ :=
  (F.wordUnit b ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) ≫ F.permDiag w (b ++ a) π hπ

variable {F} (C : F.Coords)

namespace Coords

/-- **The unit head diagram reads as the indicator** of the points whose `a` part is the given point. -/
theorem read_unitHeadDiag (a b w : List σ) (π : Fin w.length ≃ Fin (b ++ a).length)
    (hπ : ∀ i, (b ++ a).get (π i) = w.get i) :
    C.read a w (F.unitHeadDiag a b w π hπ) = Matrix.of fun y x =>
      if (C.headSplit a b w π hπ y).2 = x then 1 else 0 := by
  unfold unitHeadDiag
  rw [C.read_comp]
  show C.read (b ++ a) w (F.permDiag w (b ++ a) π hπ) *
    C.read ([] ++ a) (b ++ a) (F.wordUnit b ⊗ₘ 𝟙 (⟨a⟩ : F.Diag)) = _
  rw [read_permDiag, C.read_kron, C.read_id, SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul]
  ext y x
  have hx : (wordAppend C.X [] a x).2 = x := rfl
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, of_apply,
    read_wordUnit]
  change unitColumn (wordOf C.X b) (C.headSplit a b w π hπ y).1 (wordAppend C.X [] a x).1 *
      (if (C.headSplit a b w π hπ y).2 = (wordAppend C.X [] a x).2 then 1 else 0) = _
  rw [hx]
  simp only [unitColumn]
  split_ifs
  · rw [mul_one]
    rfl
  · rw [mul_zero]

variable {a b w : List σ} {π : Fin w.length ≃ Fin (b ++ a).length} {hπ : ∀ i, (b ++ a).get (π i) = w.get i}

include C in
/-- **After the regular projection of the long word the unit head diagram is the head diagram**, when the two words
share no letter. -/
theorem unitHeadDiag_injProj (hd : ∀ s ∈ b, s ∉ a) :
    F.unitHeadDiag a b w π hπ ≫ F.injProj w = F.headDiag a b w π hπ ≫ F.injProj w := by
  apply C.read_injective
  rw [C.read_comp, C.read_comp, read_injProj, read_unitHeadDiag, read_headDiag C]
  ext y x
  rw [dInd, Matrix.diagonal_mul, Matrix.diagonal_mul, of_apply, of_apply]
  by_cases hw : Regular C.X w y
  · have hb := ((regular_headSplit C hd (π := π) (hπ := hπ) y).mp hw).1
    simp [hw, hb]
  · simp [hw]

/-- **The compressed unit of the regular frame is the compressed unit of the full frame**: the regular projection of
the frame word is absorbed by the resolution. -/
theorem compUnit_eq_fullUnit {k : ℕ} (R : C.FrameResolution k) : C.compUnit R.ι = R.ιᴴ * C.fullUnit := by
  have hP : R.ιᴴ * C.frameCode.P = R.ιᴴ := by
    rw [← R.range, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  unfold compUnit
  rw [show C.frameCode.η = C.frameCode.P * C.fullUnit from mat_comp _ _, ← Matrix.mul_assoc, hP]

end Coords

end FrobCodeFamily

namespace FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) (b : List (σ ⊕ τ)) (π : Fin C.frameWord.length ≃ Fin (b ++ oldWord τ O.sort).length)
  (hπ : ∀ i, (b ++ oldWord τ O.sort).get (π i) = C.frameWord.get i)

/-- **The unit head diagram on the tuples of the opening.** -/
def unitHeadMat : Matrix ((F.toFrob.sum G M).word C.frameWord) (F.Tup O.sort) ℂ :=
  (mat ((F.toFrob.sum G M).unitHeadDiag (oldWord τ O.sort) b C.frameWord π hπ)).submatrix id
    (tupWord F G M O.sort).symm

variable (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort)

include hd in
/-- After the regular projection of the frame word the unit head diagram is the head diagram. -/
theorem frameP_unitHeadMat :
    frameP F G M C * unitHeadMat F G M C O b π hπ = frameP F G M C * headMat F G M C O b π hπ := by
  have e := congrArg mat (C.unitHeadDiag_injProj (a := oldWord τ O.sort) (b := b)
    (w := C.frameWord) (π := π) (hπ := hπ) hd)
  simp only [mat_comp] at e
  exact congrArg (fun T => T.submatrix id (tupWord F G M O.sort).symm) e

include hd in
/-- **At a resolution of the regular frame the head diagram reads through the unit head diagram.** -/
theorem Jw_unitHeadMat {k' : ℕ} (R'' : C.FrameResolution k') :
    (Jw F G M C R'')ᴴ * unitHeadMat F G M C O b π hπ = (Jw F G M C R'')ᴴ * headMat F G M C O b π hπ := by
  have hJ : (Jw F G M C R'')ᴴ * frameP F G M C = (Jw F G M C R'')ᴴ := by
    rw [← Jw_range, ← Matrix.mul_assoc, Jw_iso, Matrix.one_mul]
  rw [← hJ, Matrix.mul_assoc, Matrix.mul_assoc, frameP_unitHeadMat F G M C O b π hπ hd]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
