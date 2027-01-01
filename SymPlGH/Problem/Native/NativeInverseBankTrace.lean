module

public import SymPlGH.Problem.Native.NativeInverseBankVacuum

/-!
# The trace pairing of a current and its inverse

The original matrix product and ordinary trace give the
bilinear evaluation in the two selected charts. In these
coordinates it is a conjugated unitary change of basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition OrderedCoordinateMatrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

/-- The matrix of the bilinear evaluation, with the inverse
index first and the original index second. -/
def inverseTracePairing (x inverse : D.Label) : Matrix Atom Atom ℂ :=
  (C.carriedAtomProbeChart inverse.selected.representative D.root).transpose *
    (C.carriedAtomProbeChart x.selected.representative D.root).submatrix Prod.swap id

/-- Each entry of the pairing is the ordinary trace of the
literal matrices at the corresponding two atom columns. -/
theorem inverseTracePairing_entry (x inverse : D.Label) (g h : Atom) :
    D.inverseTracePairing x inverse g h =
      ((Matrix.of fun i j => C.carriedAtomProbeChart inverse.selected.representative D.root (i,j) g) *
        (Matrix.of fun i j => C.carriedAtomProbeChart x.selected.representative D.root (i,j) h) :
          Matrix I I ℂ).trace := by
  simp only [inverseTracePairing, Matrix.mul_apply, Matrix.trace, Matrix.diag,
    Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rfl

variable [Nonempty I]

/-- The two selected bank charts retain a nondegenerate
genuine trace pairing, even when the inverse chart was
chosen independently of the original representative. -/
theorem inverseTracePairing_unitary
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {x : D.Label} {source : Source} (T : D.InverseBankVacuum probe x source) :
    let S := D.inverseTracePairing x T.inverse
    Sᴴ * S = 1 ∧ S * Sᴴ = 1 := by
  intro S
  let M := x.selected
  let V := T.realized
  let N := T.inverse.selected
  let J := C.carriedAtomProbeChart M.representative D.root
  let K := C.carriedAtomProbeChart V.representative D.root
  let L := C.carriedAtomProbeChart N.representative D.root
  let U := Lᴴ * K
  have line : A D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root line M
  have same : V.occupiedRange = N.occupiedRange := by
    change T.realized.occupiedRange = T.inverse.selected.occupiedRange
    rw [T.label]
    exact (ActualCurrentBank.selected_range (ActualCurrentBank.label V)).symm
  obtain ⟨_,uIso,uCoiso,_,_,_,_⟩ := V.chartChange_sameRange N line same
  change Uᴴ * U = 1 at uIso
  change U * Uᴴ = 1 at uCoiso
  let Pm := ofEquiv p
  let W := U * Pm
  have pIso : Pmᴴ * Pm = 1 := by
    change (ofEquiv p)ᴴ * ofEquiv p = 1
    rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  have wIso : Wᴴ * W = 1 := by
    change (U * Pm)ᴴ * (U * Pm) = 1
    rw [Matrix.conjTranspose_mul U, Matrix.mul_assoc Pmᴴ, ← Matrix.mul_assoc Uᴴ, uIso,
      Matrix.one_mul, pIso]
  let starMap := starRingEnd ℂ
  let Jdual := (J.map starMap).submatrix Prod.swap id
  have matchAtom : K * Pm = Jdual := by
    change K * ofEquiv p = Jdual
    rw [mul_ofEquiv]
    ext ⟨i,j⟩ a
    change C.carriedAtomProbeChart T.realized.representative D.root (i,j) (p a) =
      star (C.carriedAtomProbeChart M.representative D.root (j,i) a)
    rw [T.representative]
    exact C.carriedAtomProbeChart_inverseEntry D.root M.representative M.iso p atoms i j a
  have rotate : W = Lᴴ * Jdual := by
    change (Lᴴ * K) * Pm = _
    rw [Matrix.mul_assoc, matchAtom]
  have pair : S = W.map starMap := by
    rw [rotate]
    ext g h
    change (L.transpose * J.submatrix Prod.swap id) g h = star ((Lᴴ * Jdual) g h)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Jdual, Matrix.map_apply, starMap, starRingEnd_apply, id, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have iso : Sᴴ * S = 1 := by
    rw [pair, ← Matrix.conjTranspose_map starMap (fun _ => rfl), ← Matrix.map_mul, wIso]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Atom)).mp iso⟩

omit [Nonempty I] in
/-- Feeding the inverse vacuum into the trace gives the
adjoint costate at the original marked atom. -/
theorem inverseTracePairing_vacuum
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {x : D.Label} {source : Source} (T : D.InverseBankVacuum probe x source) (a : Atom) :
    D.inverseTracePairing x T.inverse D.root a = if a = D.root then 1 else 0 := by
  let J := C.carriedAtomProbeChart x.selected.representative D.root
  let X : Matrix I I ℂ := Matrix.of fun i j => J (i,j) a
  have read := T.traceRead X
  rw [D.inverseTracePairing_entry]
  change (D.vacuumMatrix T.inverse * X).trace = _
  rw [read]
  have iso : Jᴴ * J = 1 :=
    C.carriedAtomProbeChart_isometry x.selected.representative x.selected.iso x.selected.coiso D.root
  change (Jᴴ * J) D.root a = _
  rw [iso, Matrix.one_apply]
  by_cases same : D.root = a
  · simp [same]
  · simp [same, Ne.symm same]

end SymPlGH.TwoSorted.NativeBankShoreData
