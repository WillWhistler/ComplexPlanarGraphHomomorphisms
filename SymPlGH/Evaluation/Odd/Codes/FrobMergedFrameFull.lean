module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrame

/-!
# The merged frame with its slot images in the full frame

Lemma 13.19 (the slot embeddings `γ_j`: the code at a place, the units at the other places), Section 13 (work
on the full frame powers, and restrict to the regular part only at the end).

The image of a line coordinate at a place may be read in the full frame before the regular projection: the slot
embedding of the code at the place of a point with the units at the other places (`Coords.gmatFull`,
`Coords.slotStateFull`). The slot embedding of the regular frame is the regular projection after it
(`Coords.gmat_eq_P_mul_gmatFull`), so both have the same compression to the regular part
(`FrameResolution.conjTranspose_ι_mul_gmat`), and the merged frame of a resolution with these images is a merged frame
(`FrameResolution.toMergedFrameFull`): it agrees with `FrameResolution.toMergedFrame` in every field but the slot
images of the full frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Frames (MergedFrame frameStateCol)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

namespace Coords

variable (C : F.Coords)

/-- **The slot embedding of a point in the full frame** (Lemma 13.19, `γ_x` before the regular projection): the code of
its sort at its place in the frame word, the units at the other places. -/
def gmatFull (s : σ) (x : C.X s) : Matrix C.frameCode.H (F.code s).H ℂ :=
  (mat (F.insertAt C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩))).submatrix id
    (wordOne (fun t => (F.code t).H) s).symm

/-- **The slot embedding of a point is the regular projection after its slot embedding in the full frame.** -/
theorem gmat_eq_P_mul_gmatFull (s : σ) (x : C.X s) : C.gmat s x = C.frameCode.P * C.gmatFull s x :=
  rfl

/-- **The image of a line coordinate at a place in the full frame** (Lemma 13.19, `γ_j(e_c)` before the regular
projection): the slot embedding of the coordinate at the place, zero at a place of another sort. -/
def slotStateFull (c : F.LineP) (j : C.PlaceQ) : C.frameCode.H → ℂ :=
  fun t => if h : c.1 = j.1 then C.gmatFull j.1 j.2 t (h ▸ c.2) else 0

/-- The full slot state of a line at a place of a different sort is zero. -/
theorem slotStateFull_eq_zero (c : F.LineP) (j : C.PlaceQ) (h : c.1 ≠ j.1) : C.slotStateFull c j = 0 := by
  funext t
  simp only [slotStateFull, h, ↓reduceDIte, Pi.zero_apply]

/-- The full slot state of a line of sort `s` at the point `x` is a column of the full slot
    embedding matrix. -/
theorem slotStateFull_mk (s : σ) (h : (F.code s).H) (x : C.X s) :
    frameStateCol (C.slotStateFull ⟨s, h⟩ ⟨s, x⟩) = colAt (C.gmatFull s x) h := by
  ext t ⟨⟩
  simp [frameStateCol, slotStateFull, colAt]

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- **The slot embeddings of a point before and after the regular projection have the same compression.** -/
theorem conjTranspose_ι_mul_gmat (s : σ) (x : C.X s) : R.ιᴴ * C.gmat s x = R.ιᴴ * C.gmatFull s x := by
  rw [C.gmat_eq_P_mul_gmatFull, ← R.range, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

/-- The image of a line coordinate at a place is the compression of its image in the full frame. -/
theorem image_eq_full (c : F.LineP) (j : C.PlaceQ) : R.image c j = R.ιᴴ * frameStateCol (C.slotStateFull c j) := by
  obtain ⟨s, h⟩ := c
  obtain ⟨s', x⟩ := j
  by_cases hs : s = s'
  · subst hs
    rw [R.image_mk, C.slotStateFull_mk, mul_colAt, mul_colAt, R.conjTranspose_ι_mul_gmat]
  · rw [R.image_ne ⟨s, h⟩ ⟨s', x⟩ hs, C.slotStateFull_eq_zero ⟨s, h⟩ ⟨s', x⟩ hs]
    ext i ⟨⟩
    simp [frameStateCol, Matrix.mul_apply]

/-- **The merged frame of a resolution with its slot images in the full frame** (Section 13): the merged frame
of the resolution (`toMergedFrame`) with the image of a line coordinate at a place read before the regular
projection. -/
def toMergedFrameFull : MergedFrame σ (fun s => Fintype.card (C.X s)) k :=
  { R.toMergedFrame with
    slotState := C.slotStateFull
    image_eq := R.image_eq_full
    zero := fun c j h => C.slotStateFull_eq_zero c j h }

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
