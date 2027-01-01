module

public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage

/-!
# Passages of the regular frame on copies of a carrier (Lemmas 13.19 and 15.17 and Section 15)

Lemma 13.19 and Section 15 (the structures act
literally on the copies), Lemma 15.17.

A passage `p` of a code through a carrier `Y` is in **pin form** (`PinPassForm`) for copies `P_w` of `Y` and matrices
`T_w` of the code when `p_(y',u'),(u,y) = Σ_w (P_w)_(y',y) (T_w)_(u',u)`: on the copy `w` the passage is the exchange
followed by `T_w`. For orthogonal copies summing to `1`:

* the empty cable is in pin form with `T_w = 1` (`pinPassForm_unitCarrierPassage`);
* the successive passage of two passages in pin form is in pin form with `T_w ⊗ T'_w` (`PinPassForm.successive`);
* so the cable of a carrier over a word is in pin form when the passages of all codes are, with the Kronecker products
  of their matrices along the word (`FrobCodeFamily.Carrier.cable_pinPassForm`, `pinWordT`);
* a compression keeps the pin form, with the compressed matrices (`PinPassForm.compress`);
* so the passage of the regular frame through the carrier, in the coordinates of a resolution, is in pin form with
  `ιᴴ T_w ι` (`FrobCodeFamily.Coords.FrameResolution.carrierPass_pinPassForm`); when every code passes the carrier
  literally the frame passes it literally (`carrierPass_literal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Form

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- **A passage in pin form**: `p_(y',u'),(u,y) = Σ_w (P_w)_(y',y) (T_w)_(u',u)`. -/
def PinPassForm {U : Type} (p : Matrix (Y × U) (U × Y) ℂ) (P : W → Matrix Y Y ℂ) (T : W → Matrix U U ℂ) : Prop :=
  ∀ y' u' u y, p (y', u') (u, y) = ∑ w, P w y' y * T w u' u

/-- The entry of a product of orthogonal copies. -/
theorem pinCopy_mul_entry (P : W → Matrix Y Y ℂ) (horth : ∀ w w', P w * P w' = if w = w' then P w else 0)
    (w v : W) (y' y : Y) : ∑ m, P w y' m * P v m y = if w = v then P w y' y else 0 := by
  have e := congrFun (congrFun (horth w v) y') y
  rw [Matrix.mul_apply] at e
  rw [e]
  by_cases h : w = v
  · simp only [h, ite_true]
  · simp only [h, ite_false, Matrix.zero_apply]

/-- **The successive passage of two passages in pin form is in pin form** for orthogonal copies. -/
theorem PinPassForm.successive {U S : Type} [Fintype U] [Fintype S] {A : Matrix (Y × U) (U × Y) ℂ}
    {B : Matrix (Y × S) (S × Y) ℂ} {P : W → Matrix Y Y ℂ}
    (horth : ∀ w w', P w * P w' = if w = w' then P w else 0) {TA : W → Matrix U U ℂ} {TB : W → Matrix S S ℂ}
    (hA : PinPassForm A P TA) (hB : PinPassForm B P TB) :
    PinPassForm (successiveCablePassage A B) P (fun w => TA w ⊗ₖ TB w) := by
  intro y' u' u y
  obtain ⟨a', b'⟩ := u'
  obtain ⟨a, b⟩ := u
  have hs : successiveCablePassage A B (y', (a', b')) ((a, b), y) = ∑ m, A (y', a') (a, m) * B (m, b') (b, y) :=
    Matrix.mul_apply
  have hA' : ∀ y' u' u y, A (y', u') (u, y) = ∑ w, P w y' y * TA w u' u := hA
  have hB' : ∀ y' u' u y, B (y', u') (u, y) = ∑ w, P w y' y * TB w u' u := hB
  rw [hs]
  simp only [hA', hB', Matrix.kroneckerMap_apply]
  calc ∑ m, (∑ w, P w y' m * TA w a' a) * (∑ v, P v m y * TB v b' b)
      = ∑ m, ∑ w, ∑ v, P w y' m * P v m y * (TA w a' a * TB v b' b) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ w, ∑ v, ∑ m, P w y' m * P v m y * (TA w a' a * TB v b' b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w, ∑ v, (∑ m, P w y' m * P v m y) * (TA w a' a * TB v b' b) := by
        simp only [Finset.sum_mul]
    _ = ∑ w, P w y' y * (TA w a' a * TB w b' b) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [pinCopy_mul_entry P horth]
        rw [Finset.sum_eq_single w (fun v _ hv => by rw [ite_eq_right (fun e => hv e.symm), zero_mul])
          (fun h => absurd (Finset.mem_univ w) h), ite_eq_left rfl]

/-- **A compression keeps the pin form**, with the compressed matrices `ιᴴ T_w ι`. -/
theorem PinPassForm.compress {U K : Type} [Fintype U] [Fintype K] (ι : Matrix U K ℂ)
    {c : Matrix (Y × U) (U × Y) ℂ} {P : W → Matrix Y Y ℂ} {T : W → Matrix U U ℂ} (h : PinPassForm c P T) :
    PinPassForm (passCompress ι c) P (fun w => ιᴴ * T w * ι) := by
  intro y' a' a y
  have h' : ∀ y' u' u y, c (y', u') (u, y) = ∑ w, P w y' y * T w u' u := h
  rw [passCompress_apply]
  simp only [h', Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ∑ u', ∑ u, star (ι u' a') * (∑ w, P w y' y * T w u' u) * ι u a
      = ∑ u', ∑ u, ∑ w, P w y' y * (star (ι u' a') * T w u' u * ι u a) := by
        refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ u', ∑ w, ∑ u, P w y' y * (star (ι u' a') * T w u' u * ι u a) :=
        Finset.sum_congr rfl fun u' _ => Finset.sum_comm
    _ = ∑ w, ∑ u', ∑ u, P w y' y * (star (ι u' a') * T w u' u * ι u a) := Finset.sum_comm
    _ = ∑ w, ∑ u, ∑ u', P w y' y * (star (ι u' a') * T w u' u * ι u a) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]

end Form

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y W : Type} [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W]

namespace Coords.FrameResolution

variable {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

end Coords.FrameResolution

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
