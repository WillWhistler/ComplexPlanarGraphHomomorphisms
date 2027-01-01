module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Codes.FrobSlotFrame
public import SymPlGH.Evaluation.Frames.MergedFrame

/-!
# The code lines of the regular frame of a Frobenius code family

Section 13 (the places of the frame: one slot of each sort for each point of its code), Lemma 13.19
(opened points: the coordinates of the code lines merged into the slots, the crossings of the code lines).

The data of a merged frame (`Frames.MergedFrame`) on the code lines of a Frobenius code family:

* `FrobCodeFamily.LineP`: the line coordinates, a sort with a coordinate of its code (the physical index set of the
  code, on which the code is supported by its projection); `lineMul`, `lineUnit`, `lineAdj`, `lineCross`: the products,
  units, stars and crossings of the codes, zero between sorts; `lineCross_sort`: the crossing keeps the sort of each
  line.
* `Coords.PlaceQ`, `Coords.placeEquiv`: the places, a sort with a point of its code, numbered by the sorts.
* `Coords.slotState`: the slot embedding of a line coordinate at a place, zero at a place of another sort;
  `FrameResolution.image`: the same in the coordinates of a resolution, `FrameResolution.image_mk` at a place of its
  sort.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The coordinates of the code lines** (Lemma 13.19): a sort with a coordinate of its code. -/
abbrev LineP : Type := Σ s : σ, (F.code s).H

/-- **The products of the codes on the lines**: the product of the code of the common sort, zero between sorts. -/
def lineMul : Matrix F.LineP (F.LineP × F.LineP) ℂ :=
  Matrix.of fun c ab =>
    if h : ab.1.1 = c.1 ∧ ab.2.1 = c.1 then (F.code c.1).m c.2 (h.1 ▸ ab.1.2, h.2 ▸ ab.2.2) else 0

/-- **The units of the codes on the lines.** -/
def lineUnit (c : F.LineP) : ℂ := (F.code c.1).η c.2 ()

/-- **The stars of the codes on the lines** (Section 13): `κ c c' = cup(c', c)`, zero between sorts. -/
def lineAdj : Matrix F.LineP F.LineP ℂ :=
  Matrix.of fun c c' => if h : c'.1 = c.1 then (F.code c.1).cup (h ▸ c'.2) c.2 else 0

/-- **The crossing of two code lines** (Lemma 13.19): the crossing of the codes of their sorts, the first line of the
output carrying the second line of the input. -/
def lineCross : Matrix (F.LineP × F.LineP) (F.LineP × F.LineP) ℂ :=
  Matrix.of fun ba ab =>
    if h : ba.1.1 = ab.2.1 ∧ ba.2.1 = ab.1.1 then
      F.T ab.1.1 ab.2.1 (h.1 ▸ ba.1.2, h.2 ▸ ba.2.2) (ab.1.2, ab.2.2)
    else 0

/-- **The crossing keeps the sort of each line.** -/
theorem lineCross_sort (a b a' b' : F.LineP) (h : F.lineCross (b', a') (a, b) ≠ 0) :
    b'.1 = b.1 ∧ a'.1 = a.1 := by
  by_contra hc
  exact h (by simp only [lineCross, of_apply, hc, ↓reduceDIte])

namespace Coords

variable {F} (C : F.Coords)

/-- **The places of the frame** (for Lemma 15.23): a sort with a point of its code. -/
abbrev PlaceQ : Type := Σ s : σ, C.X s

/-- **The numbering of the places by the sorts.** -/
def placeEquiv : C.PlaceQ ≃ Σ s, Fin (Fintype.card (C.X s)) :=
  Equiv.sigmaCongrRight fun s => Fintype.equivFin (C.X s)

/-- **The image of a line coordinate at a place in the full frame** (Lemma 13.19, `γ_j(e_c)`): the slot embedding of
the coordinate at the place, zero at a place of another sort. -/
def slotState (c : F.LineP) (j : C.PlaceQ) : C.frameCode.H → ℂ :=
  fun t => if h : c.1 = j.1 then C.gmat j.1 j.2 t (h ▸ c.2) else 0

/-- The slot state of a line at a place of a different sort is zero. -/
theorem slotState_eq_zero (c : F.LineP) (j : C.PlaceQ) (h : c.1 ≠ j.1) : C.slotState c j = 0 := by
  funext t
  simp only [slotState, h, ↓reduceDIte, Pi.zero_apply]

/-- The slot state of a line of sort `s` at `x` is a column of the slot embedding. -/
theorem slotState_mk (s : σ) (h : (F.code s).H) (x : C.X s) :
    frameStateCol (C.slotState ⟨s, h⟩ ⟨s, x⟩) = colAt (C.gmat s x) h := by
  ext t ⟨⟩
  simp [frameStateCol, slotState, colAt]

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- **The image of a line coordinate at a place** (Lemma 13.19, `γ_j(e_c)`), in the coordinates of the resolution. -/
def image (c : F.LineP) (j : C.PlaceQ) : Matrix (Fin k) Unit ℂ := R.ιᴴ * frameStateCol (C.slotState c j)

/-- The image of a line of sort `s` at the point `x` is the compressed column of the slot
    embedding. -/
theorem image_mk (s : σ) (h : (F.code s).H) (x : C.X s) :
    R.image ⟨s, h⟩ ⟨s, x⟩ = R.ιᴴ * colAt (C.gmat s x) h := by
  rw [image, C.slotState_mk]

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
