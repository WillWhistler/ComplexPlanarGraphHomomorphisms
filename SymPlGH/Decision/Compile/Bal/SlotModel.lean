module

public import SymPlGH.Decision.Compile.Bal.RefOfSlots

/-!
# The model of a shape read from passing action slots

See Section 43. The flat actions of the basis of the reference on the reference and on the
letters of `Shape.slotData` are the listed action slots (`Shape.slotData_fL`, `Shape.slotData_fR`), so
the balanced word category on these letters is a model of the shape (`Shape.slotModel`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MulOpposite SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile
open scoped Matrix

namespace Shape

variable {s : Shape} {A : ℕ → FM} (h : s.ActionChecks A)

/-- The size of a single code in the slot model is its code dimension. -/
theorem szL_slot (c : ℕ) : szL (s.slotData h).dimU [c] = s.cdim c := by
  cases c with
  | zero => simp [szL, cdim_zero]
  | succ g => simp [szL, cdim_succ]

/-- The size of the canonical word of a single code in the slot model is its code dimension. -/
theorem szL_slot' (c : ℕ) : szL (s.slotData h).dimU (wflatU (canonW [c])) = s.cdim c := by
  rw [show canonW [c] = leafW c from rfl, wflatU_leafW, szL_slot]

/-- An entry of a flat matrix inside the box is the entry of its square matrix. -/
theorem fmat_mat_eq {n : ℕ} {F : FM} {i j : ℕ} (hi : i < n) (hj : j < n) :
    F i j = fmat n F ⟨i, hi⟩ ⟨j, hj⟩ := rfl

/-- The trace of a product of three basis elements of the reference is the structure constant. -/
alias refTau_b := SymPlGH.Decision.Compile.Bal.Shape.tau_bbb

/-- **The flat left actions of the read letters are the slots.** -/
theorem slotData_fL (c : ℕ) {i : ℕ} (hi : i < s.kdim) :
    (s.slotData h).fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i)) := by
  unfold BalData.fL BalData.flatL
  rw [dite_of (show i < (s.slotData h).F.k from hi)]
  refine Boxed.ext ((boxed_matE _ _ _).mono (szL_slot' h c) (szL_slot' h c)) (boxed_fbox _ _ _)
    fun m hm n hn => ?_
  have hm' : m < szL (s.slotData h).dimU (wflatU (canonW [c])) := by
    rw [show canonW [c] = leafW c from rfl, wflatU_leafW, szL_slot]; exact hm
  have hn' : n < szL (s.slotData h).dimU (wflatU (canonW [c])) := by
    rw [show canonW [c] = leafW c from rfl, wflatU_leafW, szL_slot]; exact hn
  rw [matE_apply _ _ _ _ _ hm' hn']
  simp only [fbox, hm, hn, and_self, ite_true]
  cases c with
  | zero =>
    have hm0 : m < s.kdim := by rw [cdim_zero] at hm; exact hm
    have hn0 : n < s.kdim := by rw [cdim_zero] at hn; exact hn
    rw [fmat_mat_eq (F := s.mat A (s.actLIdx 0 i)) hm0 hn0]
    show s.refTau h (s.refB h ⟨m, hm0⟩ * (s.refB h ⟨i, hi⟩ * s.refB h ⟨n, hn0⟩)) = s.regL A ⟨i, hi⟩ ⟨m, hm0⟩ ⟨n, hn0⟩
    rw [refTau_b, h.regLeft]
  | succ g =>
    have hm0 : m < s.dim g := by rw [cdim_succ] at hm; exact hm
    have hn0 : n < s.dim g := by rw [cdim_succ] at hn; exact hn
    rw [fmat_mat_eq (F := s.mat A (s.actLIdx (g + 1) i)) hm0 hn0]
    show s.leftLin h g (s.refB h ⟨i, hi⟩) ⟨m, hm0⟩ ⟨n, hn0⟩ = s.letL A g ⟨i, hi⟩ ⟨m, hm0⟩ ⟨n, hn0⟩
    rw [leftLin_b]

/-- **The flat right actions of the read letters are the slots.** -/
theorem slotData_fR (c : ℕ) {i : ℕ} (hi : i < s.kdim) :
    (s.slotData h).fR [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i)) := by
  unfold BalData.fR BalData.flatR
  rw [dite_of (show i < (s.slotData h).F.k from hi)]
  refine Boxed.ext ((boxed_matE _ _ _).mono (szL_slot' h c) (szL_slot' h c)) (boxed_fbox _ _ _)
    fun m hm n hn => ?_
  have hm' : m < szL (s.slotData h).dimU (wflatU (canonW [c])) := by
    rw [show canonW [c] = leafW c from rfl, wflatU_leafW, szL_slot]; exact hm
  have hn' : n < szL (s.slotData h).dimU (wflatU (canonW [c])) := by
    rw [show canonW [c] = leafW c from rfl, wflatU_leafW, szL_slot]; exact hn
  rw [matE_apply _ _ _ _ _ hm' hn']
  simp only [fbox, hm, hn, and_self, ite_true]
  cases c with
  | zero =>
    have hm0 : m < s.kdim := by rw [cdim_zero] at hm; exact hm
    have hn0 : n < s.kdim := by rw [cdim_zero] at hn; exact hn
    rw [fmat_mat_eq (F := s.mat A (s.actRIdx 0 i)) hm0 hn0]
    show s.refTau h (s.refB h ⟨m, hm0⟩ * (s.refB h ⟨n, hn0⟩ * s.refB h ⟨i, hi⟩)) = s.regR A ⟨i, hi⟩ ⟨m, hm0⟩ ⟨n, hn0⟩
    rw [refTau_b, h.regRight]
  | succ g =>
    have hm0 : m < s.dim g := by rw [cdim_succ] at hm; exact hm
    have hn0 : n < s.dim g := by rw [cdim_succ] at hn; exact hn
    rw [fmat_mat_eq (F := s.mat A (s.actRIdx (g + 1) i)) hm0 hn0]
    show s.rightLin h g (s.refB h ⟨i, hi⟩) ⟨m, hm0⟩ ⟨n, hn0⟩ = s.letR A g ⟨i, hi⟩ ⟨m, hm0⟩ ⟨n, hn0⟩
    rw [rightLin_b]

/-- **The model of a shape read from passing action slots.** -/
def slotModel : Model s A :=
  (s.slotData h).model rfl (fun _ => rfl) (fun c _ hi => slotData_fL h c hi) (fun c _ hi => slotData_fR h c hi)

/-- **The model read from the action slots is full.** -/
theorem slotModel_full : (s.slotModel h).Full :=
  (s.slotData h).model_full rfl (fun _ => rfl) (fun c _ hi => slotData_fL h c hi) (fun c _ hi => slotData_fR h c hi)

end Shape

end SymPlGH.Decision.Compile.Bal
