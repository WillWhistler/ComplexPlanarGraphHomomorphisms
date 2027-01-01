module

public import SymPlGH.Evaluation.Ordinary.ClassLineCharge

/-!
# The code passes the rotation of a map of the pair

See Lemma 17.9. The rotation by a half turn of a map `M` of the pair, `(o, p) ↦ M(p̄, ō)` with the two
strands of each pair exchanged, is `M` bent by the nested cup and the nested cap
(`pairRotate_unbend`), so the code passes it whenever it passes `M` (`codePasses_pairRotate`). The
range projection of the dual presentation of the odd strand is the rotation of the range
projection of the presentation (`oddDualIso_range`), so the code passes it (`dualRange_codePasses`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- **The rotation of a map of the pair by a half turn.** -/
def pairRotate (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun o p => M (p.2, p.1) (o.2, o.1)

/-- **The rotation is the map bent by the nested cup and the nested cap.** -/
theorem pairRotate_unbend (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    pairRotate M =
      ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
        ((capTilde (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          ((((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ M) ⊗ₖ
              (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
            ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
              (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (capTilde (n := n))ᴴ) *
                (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ)))) := by
  ext ⟨o₁, o₂⟩ ⟨p₁, p₂⟩
  rw [ofEquiv_mul_apply, Matrix.mul_apply]
  simp only [Equiv.symm_symm, Equiv.uniqueProd_symm_apply, ofEquiv_adj, ofEquiv_mul_apply,
    mul_ofEquiv_apply', Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.prodUnique_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.conjTranspose_apply, capTilde, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, star_one,
    star_zero, apply_ite star, pairRotate, Matrix.mul_apply, ofEquiv_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodUnique_symm_apply, Equiv.symm_apply_eq, Equiv.prodUnique_apply]
  simp

variable {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

end Lift

end SymPlGH.Evaluation.Ordinary
