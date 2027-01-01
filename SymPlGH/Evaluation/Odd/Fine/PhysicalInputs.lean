module

public import SymPlGH.Evaluation.Odd.Fine.Atoms
public import SymPlGH.Evaluation.Structural.Fusion
public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The physical inputs of the fusion on the fine strands (Lemma 15.16)

Lemma 15.16 (the exposed identities, the cup table, the change of the
exterior face) and Lemma 17.15, at the maximal code of a fine strand of a
`FineCodeData`.

With `Δ = copyMatrix` the coordinate COPY of the strand and `μ = Δᴴ` its product, the product of a
tensor is the Schur product, `μ (A ⊗ B) μᴴ = A ⊙ B` (`Structural.copy_kron_copy`). The atoms `P_a` of
the maximal code are flat (`FineCodeData.flatAtoms`), so:

* the exposed rows `μ (P_a ⊗ 1) μᴴ = μ (1 ⊗ P_a) μᴴ = I / s` (diagonal `1/s`);
* the vacuum rows `μ (P_a ⊗ P_0) μᴴ = μ (P_0 ⊗ P_a) μᴴ = P_a / s`;
* the bent row `μ (1 ⊗ P_bᵀ) μᴴ = I / s`, `P_bᵀ` the mate of `P_b` under the coordinate cup;
* the vacuum atom is symmetric, `P_0ᵀ = P_0` (it is the real class average), so it is its own mate;
* the closure `Tr P_a = size` is the same for every atom.

`FineCodeData.PhysicalFusionInputs` collects these identities with the projection laws of the
atoms; `FineCodeData.physicalFusionInputs` proves them on both strands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

/-- The coordinate COPY of `CopyExchangeProjection` is the COPY matrix of the frames. -/
theorem coordinateCopy_eq_copyMatrix (Y : Type) [Fintype Y] [DecidableEq Y] :
    (coordinateCopy (C := Y)) = copyMatrix Y := by
  ext ⟨k, l⟩ i
  simp only [coordinateCopy, copyMatrix, Prod.mk.injEq]

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The physical inputs of the fusion of a fine strand** (Lemmas 15.16 and 17.15): the atoms
`P a` of the maximal code are self-adjoint orthogonal projections resolving the strand, of one
trace `size`; with `Δ` the coordinate COPY, the exposed rows, the vacuum rows and the bent row are
`I / s` and `P a / s`, and the vacuum atom is its own mate under the coordinate cup. -/
structure PhysicalFusionInputs {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}
    (P : Fin n → Matrix Y Y ℂ) (vac : Fin n) (size : ℕ) : Prop where
  herm : ∀ a, (P a)ᴴ = P a
  mul : ∀ a b, P a * P b = if a = b then P a else 0
  sum : ∑ a, P a = 1
  trace : ∀ a, (P a).trace = size
  exposedL : ∀ a, (copyMatrix Y)ᴴ * (P a ⊗ₖ (1 : Matrix Y Y ℂ)) * copyMatrix Y = (n : ℂ)⁻¹ • 1
  exposedR : ∀ a, (copyMatrix Y)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ P a) * copyMatrix Y = (n : ℂ)⁻¹ • 1
  vacuumR : ∀ a, (copyMatrix Y)ᴴ * (P a ⊗ₖ P vac) * copyMatrix Y = (n : ℂ)⁻¹ • P a
  vacuumL : ∀ a, (copyMatrix Y)ᴴ * (P vac ⊗ₖ P a) * copyMatrix Y = (n : ℂ)⁻¹ • P a
  bent : ∀ b, (copyMatrix Y)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (P b)ᵀ) * copyMatrix Y = (n : ℂ)⁻¹ • 1
  cupVacuum : (P vac)ᵀ = P vac

/-- The Schur product with the identity of a matrix of constant diagonal. -/
theorem hadamard_one_of_diag {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (c : ℂ)
    (h : ∀ j, A j j = c) : A ⊙ (1 : Matrix Y Y ℂ) = c • 1 := by
  rw [hadamard_one]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

/-- **The physical inputs hold on both fine strands** (Lemma 15.16). -/
theorem physicalFusionInputs (i : Bool) :
    PhysicalFusionInputs (Y := FineProbeLabel S T i) (fun a => (d.D i).codeAtom a) (d.root i)
      ((d.D i).size (d.root i)) := by
  obtain ⟨classes, _, _, average, diagonal, _, _, _, vacR, _⟩ := d.flatAtoms i
  have schur (A B : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) :
      (copyMatrix (FineProbeLabel S T i))ᴴ * (A ⊗ₖ B) * copyMatrix (FineProbeLabel S T i) = A ⊙ B :=
          Structural.copy_kron_copy A B
  have μeq : (coordinateCopy (C := FineProbeLabel S T i))ᴴᴴ = copyMatrix (FineProbeLabel S T i) := by
    rw [conjTranspose_conjTranspose, coordinateCopy_eq_copyMatrix]
  have vac (a : Fin (d.D i).blockCount) :
      (copyMatrix (FineProbeLabel S T i))ᴴ * ((d.D i).codeAtom (d.root i) ⊗ₖ (d.D i).codeAtom a) *
          copyMatrix (FineProbeLabel S T i) =
        ((d.D i).blockCount : ℂ)⁻¹ • (d.D i).codeAtom a := by
    have h := vacR a
    rw [μeq, coordinateCopy_eq_copyMatrix] at h
    exact h
  refine ⟨fun a => (d.D i).codeAtom_hermitian a, fun a b => (d.D i).codeAtom_mul a b,
    (d.D i).codeAtom_sum, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_,
    fun b => ?_, ?_⟩
  · rw [(d.D i).codeAtom_trace, d.one i a, Nat.mul_one, d.sizes i a (d.root i)]
  · rw [schur]
    exact hadamard_one_of_diag _ _ (diagonal a)
  · rw [schur, hadamard_comm]
    exact hadamard_one_of_diag _ _ (diagonal a)
  · rw [schur, hadamard_comm, ← schur]
    exact vac a
  · exact vac a
  · rw [schur, hadamard_comm]
    exact hadamard_one_of_diag _ _ (fun j => by rw [transpose_apply, diagonal b])
  · rw [average]
    ext j k
    simp only [transpose_apply, map_apply, Core.matrixClassAverage]
    by_cases h : classes.r j k
    · have h' : classes.r k j := classes.symm h
      have hc : Core.matrixAverageClass classes k = Core.matrixAverageClass classes j := by
        ext l
        rw [Core.mem_matrixAverageClass, Core.mem_matrixAverageClass]
        exact ⟨fun hl => classes.trans h hl, fun hl => classes.trans h' hl⟩
      rw [ite_eq_left h', ite_eq_left h, hc]
    · have h' : ¬ classes.r k j := fun hk => h (classes.symm hk)
      rw [ite_eq_right h', ite_eq_right h]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
