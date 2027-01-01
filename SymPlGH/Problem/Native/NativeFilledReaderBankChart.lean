module

public import SymPlGH.Problem.Native.NativeFilledReaderOwnPassage
public import SymPlGH.Problem.Native.NativeBankTraceMates

/-!
# The inverse completion in its selected physical bank chart
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X]
  {side oppositeSide : Bool} {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} (F : D.FilledReaderCurrent pass ψ)

local notation "Atom" => Fin C.split.blockCount
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

omit [Nonempty I] in
private theorem conjugate_isometry (Q : Matrix Atom Atom ℂ) (iso : Qᴴ * Q = 1) :
    (Q.map (starRingEnd ℂ))ᴴ * Q.map (starRingEnd ℂ) = 1 := by
  rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),← Matrix.map_mul,iso]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The selected genuine inverse of the actual occupied bank
entry uses the same chart, with an exact unitary comparison
fixing its original vacuum coordinate. -/
theorem exists_completionBankChart
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {source : Source} (T : D.InverseBankVacuum probe (ActualCurrentBank.label F.placed) source) :
    ∃ U : Matrix Atom Atom ℂ,
      let K := C.carriedAtomProbeChart T.inverse.selected.representative D.root
      K * U = F.completionInverseChart ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        Uᴴ.col D.root = Pi.single D.root 1 := by
  let f := starRingEnd ℂ
  let x := ActualCurrentBank.label F.placed
  let J := C.carriedAtomProbeChart x.selected.representative D.root
  let K := C.carriedAtomProbeChart T.inverse.selected.representative D.root
  let L := C.carriedAtomProbeChart F.placed.representative D.root
  let Q := Jᴴ * L
  let S := D.inverseTracePairing x T.inverse
  let U := S.map f * Q.map f
  have same : F.placed.occupiedRange = x.selected.occupiedRange :=
    (ActualCurrentBank.selected_range x).symm
  have line : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 :=
    (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨chart,qIso,_,_,diagonal,qRoot,_⟩ := F.placed.chartChange_sameRange x.selected line same
  change J * Q = L at chart
  change Qᴴ * Q = 1 at qIso
  change ∀ a b : Atom, a ≠ b → Q a b = 0 at diagonal
  change Q D.root D.root = 1 at qRoot
  have sIso : Sᴴ * S = 1 := (D.inverseTracePairing_unitary T).1
  have iso : Uᴴ * U = 1 := by
    change (S.map f * Q.map f)ᴴ * (S.map f * Q.map f) = _
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc (Q.map f)ᴴ,
      ← Matrix.mul_assoc (S.map f)ᴴ,conjugate_isometry S sIso,Matrix.one_mul,conjugate_isometry Q qIso]
  have double (M : Matrix (I × I) Atom ℂ) : (M.map f).map f = M := by
    ext p g
    exact star_star _
  have turn : K * S.map f = (J.map f).submatrix Prod.swap id := by
    have read := congrArg (fun M : Matrix (I × I) Atom ℂ => M.map f) (D.inverse_bank_trace_chart_span T).1
    change (K.map f * S).map f = (J.submatrix Prod.swap id).map f at read
    rwa [Matrix.map_mul,double,← Matrix.submatrix_map] at read
  have rotates : K * U = F.completionInverseChart := by
    change K * (S.map f * Q.map f) = (L.map f).submatrix Prod.swap id
    rw [← Matrix.mul_assoc,turn,← Matrix.submatrix_id_id (Q.map f),
      ← Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id,← Matrix.map_mul,chart]
  refine ⟨U,rotates,iso,mul_eq_one_comm.mp iso,?_⟩
  have sRow (g : Atom) : (S.map f) D.root g = if g = D.root then 1 else 0 := by
    change star (D.inverseTracePairing x T.inverse D.root g) = _
    rw [D.inverseTracePairing_vacuum T g]
    split <;> simp
  have qRow (g : Atom) : (Q.map f) D.root g = if g = D.root then 1 else 0 := by
    change star (Q D.root g) = _
    by_cases same : g = D.root
    · subst g
      rw [qRoot,star_one,ite_eq_left rfl]
    · rw [diagonal D.root g (Ne.symm same),star_zero,ite_eq_right same]
  funext g
  change star ((S.map f * Q.map f) D.root g) = (Pi.single D.root 1 : Atom → ℂ) g
  rw [Matrix.mul_apply,Finset.sum_eq_single D.root]
  · rw [sRow D.root, ite_eq_left rfl,one_mul,qRow g,Pi.single_apply]
    by_cases same : g = D.root <;> simp [same]
  · intro a _ off
    rw [sRow a,ite_eq_right off,zero_mul]
  · simp

end SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent
