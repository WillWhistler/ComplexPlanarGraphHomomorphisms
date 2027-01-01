module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.Code.CodeProjectionReaderVacuum
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Literature.CodeDiagramWordCopyAlgebra

/-!
# Vacuum transparency for the cabled code exchange

A point that passes the original carrier also passes its two-site
word. Compressing the word to the projection-code range retains the
point, with no change of scale. The original code exchange uses these
compressed two-site coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The same ordered point passes two consecutive carriers. -/
theorem MatrixPassNatural.successive_carrier_point
    {L : Matrix (X × A) (A × X) ℂ} {R : Matrix (Y × A) (A × Y) ℂ}
    {p : Matrix A Unit ℂ}
    (left : MatrixPassNatural unitCarrierPassage L p)
    (right : MatrixPassNatural unitCarrierPassage R p) :
    MatrixPassNatural unitCarrierPassage (successiveCarrierPassage L R) p := by
  rw [matrixPassNatural_iff_block] at left right ⊢
  have first (a : A) (x y : X) : (∑ b : A, p b () * L (x, a) (b, y)) =
      p a () * (1 : Matrix X X ℂ) x y := by
    have read := congrArg (fun M : Matrix X X ℂ => M x y) (left a ())
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_unique,
      passageBlock, unitCarrierPassage, Matrix.submatrix_apply] using read
  have second (a : A) (x y : Y) : (∑ b : A, p b () * R (x, a) (b, y)) =
      p a () * (1 : Matrix Y Y ℂ) x y := by
    have read := congrArg (fun M : Matrix Y Y ℂ => M x y) (right a ())
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_unique,
      passageBlock, unitCarrierPassage, Matrix.submatrix_apply] using read
  intro a u
  cases u
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_unique,
    passageBlock, successiveCarrierPassage_apply, unitCarrierPassage, Matrix.submatrix_apply]
  calc
    _ = ∑ t : A, (∑ b : A, p b () * L (x₁, t) (b, x₂)) * R (y₁, a) (t, y₂) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = (1 : Matrix X X ℂ) x₁ x₂ * (∑ t : A, p t () * R (y₁, a) (t, y₂)) := by
      simp only [first, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ac_rfl
    _ = _ := by
      rw [second, ← Matrix.one_kronecker_one (α := ℂ) (m := X) (n := Y), Matrix.kronecker_apply]
      ac_rfl

omit [Fintype Y] [DecidableEq Y] in
/-- The host restriction of a transparent point uses the empty
flip on the smaller host. -/
theorem MatrixPassNatural.restrict_point
    {B : Type*} [Fintype B] [DecidableEq B] {P : Matrix (X × A) (A × X) ℂ}
    {p : Matrix A Unit ℂ} (transparent : MatrixPassNatural unitCarrierPassage P p)
    (J : Matrix X B ℂ) (iso : Jᴴ * J = 1) :
    MatrixPassNatural unitCarrierPassage (restrictProbePassage J P) p := by
  have empty : restrictProbePassage J (unitCarrierPassage (H := X)) = unitCarrierPassage (H := B) := by
    ext ⟨b, u⟩ ⟨v, a⟩
    cases u
    cases v
    change (Jᴴ * (1 : Matrix X X ℂ) * J) b a = (1 : Matrix B B ℂ) b a
    rw [Matrix.mul_one, iso]
  have read := transparent.restrictProbe J
  rwa [empty] at read

end SymPlGH.CopyPartition

namespace SymPlGH.CodeDiagramSeed

open CopyPartition Matrix
open scoped Classical

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The normalized projection reader supplies the vacuum law for the
literal seed exchange cut on the two-site carrier. -/
theorem vacuum_natural_of_projectionReader
    (J : Matrix (V × V) I ℂ) (iso : Jᴴ * J = 1)
    (P : CodeWordIndex I 1 → Matrix V V ℂ) (scale : ℂ) (scaleLive : scale ≠ 0)
    (atomRead : ∀ x y a, J (x, y) a = scale⁻¹ * P ((Equiv.funUnique (Fin 1) I).symm a) x y)
    (a0 : CodeWordIndex I 1) (vacuumRead : CodeDiagramWord.VacuumRead S a0)
    (orthogonal : ∀ a b, P a * P b = if a = b then P a else 0)
    (eta : Matrix V Unit ℂ) (etaLive : eta ≠ 0)
    (anchor : P a0 *ᵥ (fun x => eta x ()) = fun x => eta x ())
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × I) (I × V) ℂ)
    (unitNatural : MatrixPassNatural unitCarrierPassage R eta)
    (Cunitary : C * Cᴴ = 1)
    (readerSlide : MatrixPassNatural (successiveCablePassage C R) R (projectionCodeReader J))
    (exchangeRead : S.exchangePassage = restrictProbePassage J (successiveCarrierPassage C C)) :
    MatrixPassNatural (orderedCablePassage S.exchangePassage 0) (orderedCablePassage S.exchangePassage 1)
      S.vacuum := by
  let e := Equiv.funUnique (Fin 1) I
  let u := Equiv.ofUnique (CodeWordIndex I 0) Unit
  let p : Matrix I Unit ℂ := S.vacuum.submatrix e.symm u.symm
  have vacuum (a : I) : p a () = if a = e a0 then 1 else 0 := by
    change S.vacuum (e.symm a) (u.symm ()) = _
    rw [vacuumRead]
    simp only [Equiv.symm_apply_eq]
  have compactOrthogonal (a b : I) : P (e.symm a) * P (e.symm b) =
      if a = b then P (e.symm a) else 0 := by
    rw [orthogonal]
    simp only [e.symm.injective.eq_iff]
  have compactAnchor : P (e.symm (e a0)) *ᵥ (fun x => eta x ()) = fun x => eta x () := by
    rw [Equiv.symm_apply_apply]
    exact anchor
  have anchoredRead := projectionCodeReader_anchor J (fun a => P (e.symm a)) scale scaleLive atomRead
    eta p (e a0) vacuum compactOrthogonal compactAnchor
  have transparent := readerVacuum_passage R C (scale • projectionCodeReader J) eta p etaLive
    unitNatural (readerSlide.smul scale) anchoredRead Cunitary
  have compressed := (transparent.successive_carrier_point transparent).restrict_point J iso
  rw [← exchangeRead] at compressed
  have read := compressed.reindex u e
  have vacuumMatrix : p.submatrix e u = S.vacuum := by
    ext a t
    change S.vacuum (e.symm (e a)) (u.symm (u t)) = S.vacuum a t
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have zero : orderedCablePassage S.exchangePassage 0 =
      reindexMatrixPassage u unitCarrierPassage := orderedCablePassage_zero_eq _
  have one : orderedCablePassage S.exchangePassage 1 =
      reindexMatrixPassage e S.exchangePassage := orderedCablePassage_one_reindex _
  rw [zero, one, ← vacuumMatrix]
  exact read

end SymPlGH.CodeDiagramSeed
