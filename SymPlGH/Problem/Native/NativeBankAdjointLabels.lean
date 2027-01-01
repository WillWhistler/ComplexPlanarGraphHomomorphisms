module

public import SymPlGH.Problem.Native.NativeReversedSignedCurrentBank
public import SymPlGH.Problem.Native.NativeBasedCurrentInverse

/-!
# Adjoints of the original two-rail current labels

Reflection retains the two host rails and interchanges their
indices. The selected bank label is the support of the
reflected current, with the fixed atom charts on both sides.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)

local notation "J[" a "]" => C.carriedAtomProbeChart
  (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected a)) D.root

theorem exists_adjointPlacement (a : D.Label) :
    ∃ M : NativeBasedCurrentPlacement C D.root D.classes, M.representative = a.selected.representativeᴴ := by
  have line : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨perm,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root line a.selected
  exact C.exists_nativeBasedCurrentInverse D.control D.finiteHost a.selected perm atoms

/-- The original bank label of the reflected saturated current. -/
def adjointLabel (a : D.Label) : D.Label := ActualCurrentBank.label (D.exists_adjointPlacement a).choose

/-- The occupied matrix support of the inverse is the original
transpose on the two swapped rail coordinates. -/
theorem adjointLabel_projection (a : D.Label) :
    J[D.adjointLabel a] * J[D.adjointLabel a]ᴴ = ((J[a]*J[a]ᴴ)ᵀ).submatrix Prod.swap Prod.swap := by
  let reverse := (D.exists_adjointPlacement a).choose
  let V := a.selected.representative
  let J := J[a]
  let K := C.carriedAtomProbeChart reverse.representative D.root
  have reflected : reverse.representative = Vᴴ := (D.exists_adjointPlacement a).choose_spec
  have same : reverse.occupiedRange = (D.adjointLabel a).selected.occupiedRange :=
    (ActualCurrentBank.selected_range (D.adjointLabel a)).symm
  have line : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨_,_,_,projection,_,_,_⟩ := reverse.chartChange_sameRange (D.adjointLabel a).selected line same
  rw [← projection]
  obtain ⟨perm,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root line a.selected
  have col (x : I × I) (i : Fin C.split.blockCount) :
      K x i = star (J x.swap (perm.symm i)) := by
    change C.carriedAtomProbeChart reverse.representative D.root x i = _
    rw [reflected, ← perm.apply_symm_apply i]
    rw [C.carriedAtomProbeChart_inverseEntry D.root V a.selected.iso perm atoms x.1 x.2 (perm.symm i),
      perm.symm_apply_apply]
    rfl
  ext x y
  change (K*Kᴴ) x y = (J*Jᴴ) y.swap x.swap
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,col,star_star]
  apply Fintype.sum_equiv perm.symm
  intro i
  exact mul_comm _ _

/-- The fixed reflected-label lookup is an involution. -/
theorem adjointLabel_involutive : Function.Involutive D.adjointLabel := by
  intro a
  apply D.label_eq_of_chartGram
  rw [D.adjointLabel_projection,D.adjointLabel_projection]
  ext x y
  rfl

/-- Taking the adjoint label twice returns the original label. -/
@[simp] theorem adjointLabel_adjointLabel (a : D.Label) : D.adjointLabel (D.adjointLabel a) = a :=
  D.adjointLabel_involutive a

end SymPlGH.TwoSorted.NativeBankShoreData
