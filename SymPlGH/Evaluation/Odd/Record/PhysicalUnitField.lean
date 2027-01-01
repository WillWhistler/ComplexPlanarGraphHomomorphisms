module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameTensor
public import SymPlGH.Evaluation.Odd.Record.NodeFactor

/-!
# The unit insertion from the unit vector

Lemma 13.28 (the frame unit `η`), Lemma 15.19.

In every physical frame the unit insertion `R → R ⊗ R` (the field `unit` of `PhysicalClosure`) is the
unit vector of the reference tensored with the identity of the reference, after the inverse left
unitor `R → 𝟙 ⊗ R`. The inverse unitor is a structural diagram (`physHolds_unitorInv`), so the field
`unit` follows from the field `unitVec` (`physHolds_unit_of_unitVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (PF : PhysicalFrame R q)

/-- The inverse left unitor of the reference, `R → 𝟙 ⊗ R`, on the record coordinates. -/
def refUnitorInv : Matrix (Unit × R.Reg) R.Reg L.K :=
  Matrix.of fun p b => if p.2 = b then 1 else 0

/-- **The inverse left unitor of the reference is realized** by the structural diagram, every block
staying with its reference. -/
theorem physHolds_unitorInv :
    PhysHolds PF (m := 0) (s := .ref) (t := .prod (.word []) .ref) fun _ => refUnitorInv (R := R) := by
  refine physHolds_const PF fun a => ⟨((), a), Nat.zero_add _, .adjoint (.unitL _), 1, one_ne_zero,
    fun i => ?_, ?_⟩
  · change Fin.append Fin.elim0 (PF.blockSort a.2) i = PF.blockSort a.2 (Fin.cast _ i)
    rw [Fin.elim0_append]
    rfl
  rw [one_smul]
  refine Matrix.ext fun ⟨⟨u, r⟩, w⟩ (y : Index PF.B.dim (PF.blockWord a.2)) => ?_
  change ∑ z : Unit × Index PF.B.dim (PF.blockWord a.2),
      (PF.lettersChart [] u () * PF.blockOpen a.2 (r, TypedLegs.right w) z.2) *
      star (if y = z.2 then (1 : ℂ) else 0) =
    ∑ x : R.Reg × PF.Typed (PF.blockSort a.2), PF.withSpectators (s := .ref) (t := .prod (.word []) .ref)
      (σ := Attach.sorts PF (s := .ref) a) (σ' := Attach.sorts PF (s := .prod (.word []) .ref) ((), a))
      (finCongr ((Nat.zero_add _).trans (Nat.zero_add _).symm))
      (fun _ => (refUnitorInv (R := R)).map L.complexEmbedding) ((u, r), w) x * PF.blockOpen a.2 x y
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_eq_single y (fun y' _ hy' => by
      simp [Ne.symm hy']) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun r' _ hr' => Finset.sum_eq_zero fun x _ => by
      simp [withSpectators, refUnitorInv, Ne.symm hr']) (by simp)]
  rw [Finset.sum_eq_single (TypedLegs.right w) (fun x _ hx => by
      have : ¬ (fun i => w.1 ((finCongr ((Nat.zero_add _).trans (Nat.zero_add _).symm)).symm
          (Fin.natAdd 0 i))) = x.1 := fun h => hx (Subtype.ext (by rw [← h]; rfl))
      simp only [withSpectators, Matrix.of_apply]
      split_ifs with h
      · exact absurd h this
      · exact zero_mul _) (by simp)]
  have h1 : (fun i => w.1 ((finCongr ((Nat.zero_add _).trans (Nat.zero_add _).symm)).symm
      (Fin.natAdd 0 i))) = (TypedLegs.right w).1 := rfl
  simp only [withSpectators, Matrix.of_apply, h1, ite_true, refUnitorInv, Matrix.map_apply, map_one,
    one_mul, PhysicalFrame.lettersChart, star_one, mul_one]
  exact one_mul _

/-- **The unit insertion from the unit vector** (the field `unit` of `PhysicalClosure` from the field
`unitVec`): `η ⊗ I = (η ⊗ I) ∘ λ⁻¹`, the unit vector tensored with the identity of the reference after
the inverse left unitor. -/
theorem physHolds_unit_of_unitVec (laws : R.Laws)
    (h : PhysHolds PF (m := 0) (s := .word []) (t := .ref) fun _ => Matrix.of fun i (_ : Unit) => R.unit i) :
    PhysHolds PF (m := 0) (s := .ref) (t := .prod .ref .ref) fun _ => insertUnitLeft (R.regAlgebra laws) := by
  have h2 := physHolds_const_kron (s' := .ref) (t' := .ref) _
    (fun _ : Fin 0 → Fin q => (1 : Matrix R.Reg R.Reg L.K)) h (physHolds_one (PF := PF) .ref)
  refine physHolds_congr (physHolds_mul _ _ h2 (physHolds_unitorInv PF)) (funext fun _ => ?_)
  ext ⟨i, j⟩ b
  simp only [insertUnitLeft, refUnitorInv, RecordDatum.regAlgebra, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.Evaluation.Odd.Record
