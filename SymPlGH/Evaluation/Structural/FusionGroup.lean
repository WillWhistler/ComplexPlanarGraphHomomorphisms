module

public import SymPlGH.Evaluation.Structural.Fusion

/-!
# The abelian group law of the atoms

See Lemma 17.15.

From strong fusion `s P_a ∘ P_b = P_f(a,b)`: the vacuum is the identity, the Schur product is
associative and commutative, and `∑_b P_f(a,b) = s (P_a ∘ 1) = 1` forces every row of `f` to
reach the vacuum. `fusionGroup` is the resulting abelian group on the atom labels, and
`coisometry_atoms` is the coisometry `√s μ_ab` onto `V_(a+b)` in the form of the interface.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace CodeAtoms

variable (C : CodeAtoms ι) (h : C.FusionInput)

/-- The fusion law `f(a, b)` of the atoms. -/
def fuse (a b : C.A) : C.A := Classical.choose (C.exists_fusion h a b)

/-- The Schur product of two atoms, scaled by `s`, is their fused atom. -/
theorem fuse_spec (a b : C.A) : (C.s : ℂ) • (C.P a ⊙ C.P b) = C.P (C.fuse h a b) :=
  C.schur_eq_atom h (Classical.choose_spec (C.exists_fusion h a b))

/-- Fusion of atoms is commutative. -/
theorem fuse_comm (a b : C.A) : C.fuse h a b = C.fuse h b a :=
  C.atom_injective (by rw [← fuse_spec, ← fuse_spec, hadamard_comm])

/-- The vacuum is a unit for fusion. -/
theorem vac_fuse (b : C.A) : C.fuse h C.vac b = b := by
  apply C.atom_injective
  rw [← fuse_spec, h.vacuum, smul_smul, mul_one_div_cancel (C.s_ne_zero h), one_smul]

/-- Fusion of atoms is associative. -/
theorem fuse_assoc (a b c : C.A) :
    C.fuse h (C.fuse h a b) c = C.fuse h a (C.fuse h b c) := by
  apply C.atom_injective
  rw [← fuse_spec, ← fuse_spec, ← fuse_spec, ← fuse_spec, smul_hadamard, hadamard_smul,
    hadamard_assoc]

/-- The atoms obtained by fusing a fixed atom with every atom sum to the identity. -/
theorem sum_fuse (a : C.A) : ∑ b, C.P (C.fuse h a b) = 1 := by
  simp_rw [← fuse_spec]
  rw [← Finset.smul_sum, sum_schur C h, smul_smul, mul_one_div_cancel (C.s_ne_zero h), one_smul]

/-- Every atom has a fusion inverse. -/
theorem exists_fuse_vac (a : C.A) : ∃ b, C.fuse h b a = C.vac := by
  by_contra hne
  push Not at hne
  have zero : C.P C.vac = 0 := by
    calc C.P C.vac = C.P C.vac * ∑ b, C.P (C.fuse h a b) := by rw [sum_fuse, Matrix.mul_one]
      _ = 0 := by
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun b _ => C.orth ?_
        rw [fuse_comm]; exact (hne b).symm
  have := C.rank C.vac
  rw [zero, trace_zero] at this
  exact C.d_ne_zero this.symm

/-- **The abelian law of the labels** (Lemma 17.15). -/
@[instance_reducible]
def fusionGroup : AddCommGroup C.A :=
  letI : Add C.A := ⟨C.fuse h⟩
  letI : Zero C.A := ⟨C.vac⟩
  letI : Neg C.A := ⟨fun a => Classical.choose (C.exists_fuse_vac h a)⟩
  { AddGroup.ofLeftAxioms (fun a b c => C.fuse_assoc h a b c) (fun a => C.vac_fuse h a)
      (fun a => Classical.choose_spec (C.exists_fuse_vac h a)) with
    add_comm := fun a b => C.fuse_comm h a b }

end CodeAtoms

end SymPlGH.Evaluation.Structural
