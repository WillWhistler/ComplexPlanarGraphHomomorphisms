module

public import SymPlGH.Evaluation.Ordinary.Record.RolesForms
public import SymPlGH.Evaluation.Ordinary.CodeChargeExchange
public import SymPlGH.Evaluation.Ordinary.CodeRotate
public import SymPlGH.Evaluation.Ordinary.ProbeCodeCharge
public import SymPlGH.Evaluation.Ordinary.CodeAdjoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd, line and exchange roles are passed by the code

Lemmas 17.8 and 17.9 (the palette `P_+`), Section 17. In
physical coordinates (`physCoordsP`) the coupon of every role of correct parity other than the
root, the copy, the counit and the blocks is passed by the code:

* the exchange of a line past an odd strand (`projPasses_exch`) is the exchange of the field state
  of the line past the pair, restricted to the range of the presentation of the strand; it is
  passed when the transport of the line commutes on the code with the passage of the code pair over
  a strand (`LineStrandNatural`, Lemma 17.8 for the charge of the line).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Kronecker

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The class vector `e_C`, `j e_C` or `jᵛ e_C` of a sort letter in physical coordinates. -/
abbrev sortVec (a : CompiledLetter N) (C : Fin Lf.order) :
    cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a))) → ℂ :=
  physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)) C

/-- The physical coordinates of a sort letter at a class. -/
theorem physCoordsP_sort (a : CompiledLetter N) (C : Fin Lf.order)
    (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)))) :
    (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field).sort a C
        ((wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
          (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (compiledLetterIdx N a)).symm z) =
      sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ a C z :=
  congrArg _ (Equiv.apply_symm_apply _ _)

/-- The physical coordinates of a line letter. -/
theorem physCoordsP_line (ℓ : LineLetter N)
    (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)) :
    (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field).line ℓ
        ((wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
          (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (compiledLetterIdx N (CompiledLetter.ofLine ℓ))).symm z) =
      physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ z :=
  congrArg _ (Equiv.apply_symm_apply _ _)

/-! ## The exchange of a line past an odd strand -/

/-- **The physical coupon of the exchange of a line past an odd strand.** -/
theorem physRole_exch (ℓ : LineLetter N) (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.exch ℓ o) =
      Matrix.of fun z x => ∑ C, sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C z.1 *
        (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ z.2.1 * 1) *
        star (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ x.1 *
          (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C x.2.1 * 1)) := by
  ext ⟨z₁, z₂, u⟩ ⟨x₁, x₂, v⟩
  refine (presentedRole_exch_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
    (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1)
    (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) ℓ o _ _ _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [physCoordsP_sort P, physCoordsP_sort P, physCoordsP_line P, physCoordsP_line P]

/-! ## The split of an odd strand -/

section Generic

variable {n : ℕ}

/-- The entries of `(A ⊗ 1) COPY Bᴴ`. -/
theorem kron_copy_adj_apply (A B : Matrix (Fin n × Fin n) (Fin n) ℂ) (p p' : Fin n × Fin n) (c : Fin n) :
    ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Bᴴ) (p, c) p' =
      ∑ C, A p C * ((1 : Matrix (Fin n) (Fin n) ℂ) c C * 1) * star (B p' C * 1) := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, classCopy, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_one, mul_ite, mul_zero, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_mul, zero_mul]

/-- **COPY on the class strand of the dual pair after the range projection** is the split on `Xᵛ`. -/
theorem splitDual_range (D : TriangleData n) (φ : Fin n → ℂ) :
    (oddDualIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * (oddDualIso D φ)ᴴ =
      splitDualTilde (n := n) * (oddDualIso D φ * (oddDualIso D φ)ᴴ) := by
  ext ⟨⟨b, a⟩, c⟩ ⟨b', a'⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, classCopy, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.one_apply, splitDualTilde, oddDualIso, mul_one, mul_ite, mul_zero,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_mul, zero_mul, one_mul, star_ite_odd, star_zero]
  split_ifs <;> simp_all

end Generic

/-- The presentation `j` (or `jᵛ`) of an odd letter as a matrix. -/
def oddMat (o : Bool) : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order) ℂ :=
  Matrix.of fun p C => physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.odd o) C p

/-- The odd matrix of orientation `true` is the odd embedding. -/
theorem oddMat_true : oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) true =
    oddIso (triangleDataOfLift Lf hdiag) (refPhi Lf (r₀ := r₀)) := by
  ext p C; rfl

/-- The odd matrix of orientation `false` is the dual odd embedding. -/
theorem oddMat_false : oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) false =
    oddDualIso (triangleDataOfLift Lf hdiag) (refPhi Lf (r₀ := r₀)) := by
  ext p C; rfl

/-! ## The edge, the cup and the cap of an odd strand -/

section Generic

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- The cup of the dual pair `A → Xᵛ X` is the left action on `Xᵛ` applied to the nested cup. -/
theorem cupDualPlane_unbend (φ : Fin n → ℂ) :
    cupDualPlane D φ = (leftActDualTilde D φ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) *
          (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ)) := by
  ext ⟨q₁, a, b⟩ C
  rw [cupDualPlane_generated]
  simp only [Matrix.mul_apply, ofEquiv_adj, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ofEquiv_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodUnique_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodUnique_symm_apply,
    Prod.mk.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_unique]

/-- The entries of the edge role are those of `J * U * Jᴴ`. -/
theorem edgeRole_entry {α : Type} (J : Matrix α (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ) (z x : α) :
    ∑ C, (∑ D, U D C * (J z D * 1)) * star (J x C * 1) = (J * U * Jᴴ) z x := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ => ?_
  ring

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord
