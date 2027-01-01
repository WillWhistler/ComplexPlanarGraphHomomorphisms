module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameAlgebraic
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrame

/-!
# The points of a COPY code in the resolved frame of a resolution of the regular frame

Lemma 13.19 (opened points: a reader which is a natural dagger action of a code splits a strand into
orthogonal projections summing to identity; the merges `β_i = m(I ⊗ γ_i)` identify the opened code unitarily with
copies of the frame), Lemma 13.27 (the slot action: `α_g γ_i = γ_(g i)`), Lemma 13.19.

For a code of the family that is a COPY code (`FrobCode.IsCopy`), the slot readers of a resolution of the regular frame
at the points of the code are, at each place, orthogonal self-adjoint idempotents summing to the identity, orthogonal
for one point at two places and summing to the identity over the places of the sort:

* `FrameResolution.z_mul_z_copy`, `sum_z_copy`: COPY idempotence and the unit law at one place, from the product and
  unit laws of the slot readers (`sum_mul_smul_z`, `sum_unit_smul_z`);
* `FrameResolution.z_conjTranspose_copy`: self-adjointness, from `∑_h z_h z_hᴴ = 1` (`sum_z_mul_conjTranspose`):
  `z_h = z_h ∑_(h') z_(h') z_(h')ᴴ = z_h z_hᴴ`;
* `FrameResolution.z_mul_z_places_copy`: one point at two places, `z_d(x) z_d(x') = z_d(x) ∑_h z_h(x) z_h(x') = 0`;
* `FrameResolution.sum_z_places_copy`: the completeness over the places (`sum_conjTranspose_z_mul`).

The images of the points at the slots are then the points of the code in the resolved frame
(`FrameResolution.copyPoints : SortPoints R.toSlotFrame s`), joined to the merges of the merged frame
(`FrameResolution.copyPointsReadAt`), with algebraic entries in algebraic coordinates
(`FrameResolution.copyPoints_algebraic`). `ResolvedFrame.α_mul_rightMulM`: an automorphism of the frame algebra
carries right multiplications to right multiplications.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Frames (ResolvedFrame SortPoints ResolvedReader MergedFrame placeMove typedSlotPerm
  typedSlotPerm_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-- **An automorphism of the frame algebra carries right multiplications to right multiplications** (Lemma 13.27): for
the slot action of a resolved frame, `α_g R(w) = R(α_g w) α_g`. -/
theorem _root_.SymPlGH.Evaluation.Frames.ResolvedFrame.α_mul_rightMulM {Γ : Type} [Group Γ] [Fintype Γ]
    [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k) (g : Γ) (w : Fin k → ℂ) :
    Fr.α g * rightMulM Fr.mul w = rightMulM Fr.mul (Fr.α g *ᵥ w) * Fr.α g := by
  ext i b
  simp only [Matrix.mul_apply, rightMulM, of_apply, mulVec, dotProduct, Finset.mul_sum]
  calc ∑ t, ∑ u, Fr.α g i t * (Fr.mul t (b, u) * w u)
      = ∑ u, (∑ t, Fr.α g i t * Fr.mul t (b, u)) * w u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ u, (∑ s, ∑ s', Fr.mul i (s, s') * Fr.α g s b * Fr.α g s' u) * w u := by simp only [Fr.α_mul_hom]
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun u _ => by ring

/-- **A COPY code** (for Lemma 15.17): the projection is the identity, the product and the unit are COPY on the code
space. -/
def FrobCode.IsCopy (K : FrobCode) : Prop := K.P = 1 ∧ K.m = copyProduct K.H ∧ K.η = unitColumn K.H

/-- The COPY code of a finite set is a COPY code. -/
theorem FrobCode.copy_isCopy (X : Type) [Fintype X] [DecidableEq X] : (FrobCode.copy X).IsCopy :=
  ⟨rfl, rfl, rfl⟩

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

namespace Coords

namespace FrameResolution

variable {C : F.Coords} {k : ℕ} (R : C.FrameResolution k) {s : σ} (hs : (F.code s).IsCopy)
include hs

/-- **COPY idempotence of the slot readers at a place.** -/
theorem z_mul_z_copy (h h' : (F.code s).H) (x : C.X s) :
    R.z s h' x * R.z s h x = if h = h' then R.z s h x else 0 := by
  rw [← R.sum_mul_smul_z s h h' x, hs.2.1]
  by_cases hh : h = h'
  · subst hh
    rw [ite_eq_left rfl, Finset.sum_eq_single h]
    · simp [copyProduct]
    · intro b _ hb
      simp [copyProduct, Ne.symm hb]
    · simp
  · rw [ite_eq_right hh]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬((h, h').1 = b ∧ (h, h').2 = b) := fun e => hh (e.1.trans e.2.symm)
    simp [copyProduct, this]

/-- **The slot readers at the points of a COPY code are self-adjoint.** -/
theorem z_conjTranspose_copy (h : (F.code s).H) (x : C.X s) : (R.z s h x)ᴴ = R.z s h x := by
  have hsum := R.sum_z_mul_conjTranspose s x x
  rw [ite_eq_left rfl] at hsum
  have key : R.z s h x = R.z s h x * (R.z s h x)ᴴ := by
    calc R.z s h x = R.z s h x * ∑ h', R.z s h' x * (R.z s h' x)ᴴ := by rw [hsum, Matrix.mul_one]
      _ = ∑ h', R.z s h x * R.z s h' x * (R.z s h' x)ᴴ := by
          rw [Matrix.mul_sum]
          simp only [Matrix.mul_assoc]
      _ = R.z s h x * (R.z s h x)ᴴ := by
          rw [Finset.sum_eq_single h]
          · rw [R.z_mul_z_copy hs h h x, ite_eq_left rfl]
          · intro h' _ hh'
            rw [R.z_mul_z_copy hs h' h x, ite_eq_right hh', Matrix.zero_mul]
          · simp
  calc (R.z s h x)ᴴ = (R.z s h x * (R.z s h x)ᴴ)ᴴ := by rw [← key]
    _ = R.z s h x * (R.z s h x)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = R.z s h x := key.symm

/-- **One point at two places**: the slot readers of a point at two distinct places multiply to zero. -/
theorem z_mul_z_places_copy (h : (F.code s).H) {x x' : C.X s} (hx : x ≠ x') : R.z s h x * R.z s h x' = 0 := by
  have hsum := R.sum_z_mul_conjTranspose s x x'
  rw [ite_eq_right hx] at hsum
  simp only [R.z_conjTranspose_copy hs] at hsum
  calc R.z s h x * R.z s h x' = ∑ h', R.z s h x * R.z s h' x * R.z s h' x' := by
        rw [Finset.sum_eq_single h]
        · rw [R.z_mul_z_copy hs h h x, ite_eq_left rfl]
        · intro h' _ hh'
          rw [R.z_mul_z_copy hs h' h x, ite_eq_right hh', Matrix.zero_mul]
        · simp
    _ = R.z s h x * ∑ h', R.z s h' x * R.z s h' x' := by
        rw [Matrix.mul_sum]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsum, Matrix.mul_zero]

/-- **The completeness over the places**: the slot readers of a point at the places of its sort sum to the
identity. -/
theorem sum_z_places_copy (h : (F.code s).H) : ∑ x, R.z s h x = 1 := by
  have e := R.sum_conjTranspose_z_mul s h h
  rw [hs.1] at e
  simp only [R.z_conjTranspose_copy hs, R.z_mul_z_copy hs h h, Matrix.one_apply_eq, one_smul] at e
  exact e

omit hs

/-- **The image of a point of a code at a slot of its sort** (Lemma 13.19, `h_(i,x) = γ_i(e_x)`), as a vector of the
regular frame. -/
def copyImage (s : σ) (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) : Fin k → ℂ :=
  fun t => R.image ⟨s, h⟩ ⟨s, (Fintype.equivFin (C.X s)).symm i⟩ t ()

/-- **The right multiplication by the image of a point is its merge.** -/
theorem rightMulM_copyImage_eq_mergeRight (s : σ) (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) :
    rightMulM R.toSlotFrame.mul (R.copyImage s i h) =
      SymPlGH.Evaluation.Frames.mergeRight (C.compMul R.ι) R.image ⟨s, h⟩ ⟨s, (Fintype.equivFin (C.X s)).symm i⟩ := by
  ext a b
  rw [SymPlGH.Evaluation.Frames.mergeRight, MergedFrame.mul_insertRight_apply]
  rfl

/-- **The right multiplication by the image of a point is its slot reader.** -/
theorem rightMulM_copyImage (s : σ) (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) :
    rightMulM R.toSlotFrame.mul (R.copyImage s i h) = R.z s h ((Fintype.equivFin (C.X s)).symm i) := by
  rw [R.rightMulM_copyImage_eq_mergeRight, R.mergeRight_image_mk]

/-- **The slot action moves the images of the points** (Lemma 13.27, rule 2). -/
theorem α_mulVec_copyImage (g : SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (C.X s)) (s : σ)
    (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) :
    R.toSlotFrame.α g *ᵥ R.copyImage s i h = R.copyImage s (g s i) h := by
  funext t
  have e := congrFun (congrFun (R.toSlotFrame_α_mul_image g ⟨s, h⟩ ⟨s, (Fintype.equivFin (C.X s)).symm i⟩) t) ()
  have hmove : placeMove C.placeEquiv g ⟨s, (Fintype.equivFin (C.X s)).symm i⟩ =
      ⟨s, (Fintype.equivFin (C.X s)).symm (g s i)⟩ := by
    show (⟨s, typedSlotPerm C.X (fun s => Fintype.equivFin (C.X s)) g s ((Fintype.equivFin (C.X s)).symm i)⟩ :
      C.PlaceQ) = _
    rw [typedSlotPerm_apply, Equiv.apply_symm_apply]
  rw [hmove, Matrix.mul_apply] at e
  simp only [mulVec, dotProduct, copyImage]
  exact e

/-- **The points of a COPY code in the resolved frame** (Lemma 13.19, opened points): the images of the
points of the code at the slots of its sort, read through the numbering of the places. -/
def copyPoints (s : σ) (hs : (F.code s).IsCopy) : SortPoints R.toSlotFrame s where
  X := (F.code s).H
  h := R.copyImage s
  herm i x := by
    rw [R.rightMulM_copyImage]
    exact R.z_conjTranspose_copy hs x _
  mul i j x := by
    simp only [R.rightMulM_copyImage]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, R.z_mul_z_copy hs x x, ite_eq_left rfl]
    · rw [ite_eq_right hij, R.z_mul_z_places_copy hs x ((Fintype.equivFin (C.X s)).symm.injective.ne hij)]
  sum x := by
    simp only [R.rightMulM_copyImage]
    rw [← R.sum_z_places_copy hs x]
    exact Fintype.sum_equiv (Fintype.equivFin (C.X s)).symm _ _ fun _ => rfl
  moves g i x := by
    rw [ResolvedFrame.α_mul_rightMulM, R.α_mulVec_copyImage]

/-- **The merges at a COPY sort are the points** (`MergedFrame.ReadAt`): the merge of the line of a point into a place
of its sort is the right multiplication by the image of the point. -/
def copyPointsReadAt (s : σ) (hs : (F.code s).IsCopy) : R.toMergedFrame.ReadAt s (R.copyPoints s hs) where
  line x := ⟨s, x⟩
  line_sort _ := rfl
  join i x := (R.rightMulM_copyImage_eq_mergeRight s i x).symm

/-- The images of the points of a code have algebraic entries, in algebraic coordinates. -/
theorem copyImage_algebraic (hF : F.Algebraic) (hι : ∀ a i, IsAlgebraic ℚ (R.ι a i)) (s : σ)
    (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) (t : Fin k) : IsAlgebraic ℚ (R.copyImage s i h t) := by
  show IsAlgebraic ℚ (R.image ⟨s, h⟩ ⟨s, (Fintype.equivFin (C.X s)).symm i⟩ t ())
  rw [R.image_mk]
  exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose hι)
    (SymPlGH.AlgEntries.submatrix (C.gmat_algebraic hF s _) _ _) t ()

/-- **The images of the points have algebraic entries** (Section 15), in algebraic coordinates. -/
theorem copyPoints_algebraic (hF : F.Algebraic) (hι : ∀ a i, IsAlgebraic ℚ (R.ι a i)) (s : σ)
    (hs : (F.code s).IsCopy) : (R.copyPoints s hs).Algebraic := fun i x t =>
  R.copyImage_algebraic hF hι s i x t

/-- **A reader by the points of a COPY code** (Lemma 13.19): orthogonal self-adjoint projections summing to the
identity, indexed by the points of the code. -/
def copyReader (s : σ) (hs : (F.code s).IsCopy) {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : (F.code s).H → Matrix Y Y ℂ) (herm : ∀ x, (ρ x).IsHermitian)
    (orth : ∀ x x', ρ x * ρ x' = if x = x' then ρ x else 0) (sum : ∑ x, ρ x = 1) :
    ResolvedReader (R.copyPoints s hs) Y where
  proj := ρ
  herm := herm
  orth := orth
  sum := sum

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
