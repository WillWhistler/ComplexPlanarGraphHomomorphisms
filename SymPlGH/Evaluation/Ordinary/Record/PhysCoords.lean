module

public import SymPlGH.Evaluation.Ordinary.Record.LineTables
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeCommute
public import SymPlGH.Evaluation.Ordinary.Record.ClassRoleLaws
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueLift
public import SymPlGH.Evaluation.Ordinary.OddStrand

/-!
# Physical coordinates of the compiled letters

See Section 17. The compiled
letters are read on words of the code alphabet of an ordinary sheet in normal form
(`physWordOf`): the even sort on the strand, with the class points `e_C`; the odd sort on the pair,
through the presentation `j` of the reference odd field (`oddIso`, the oriented dual by
`oddDualIso`); a line on the word of its field state (`lineLetterPass`). The class vectors
(`physVec`) are orthonormal, and every line vector is the unit field state.

On the tables of single lines (`lineTables`) these are class coordinates (`physCoordsP`,
`physCoordsP_orthonormal`); the coupon of a role is its presented matrix (`physMat`), so the role
laws hold (`phys_role_laws`) with the edge matrix and the weights of the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open PlanarCounting.Statement
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The presenting vector of the reference odd field, a unit vector. -/
abbrev refPhi : Fin Lf.order → ℂ := liftPhi Lf r₀ ((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ)

/-- **The word of a compiled letter**: the strand, the pair, or the word of the field state. -/
def physWordOf : CompiledLetter N → Word Unit
  | .even => .letter ()
  | .odd _ => pair
  | .line r o => (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, o)).word

/-- **The class vectors of a compiled letter**: `e_C` on the strand, `j e_C` (down) and `jᵛ e_C`
(up) on the pair, the field state of a line. -/
def physVec : (a : CompiledLetter N) → Fin Lf.order →
    cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a) → ℂ
  | .even, C => fun i => (1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) (show Fin Lf.order from i) C
  | .odd o, C => fun p => if o then oddIso (triangleDataOfLift Lf hdiag) (refPhi Lf (r₀ := r₀)) p C
      else oddDualIso (triangleDataOfLift Lf hdiag) (refPhi Lf (r₀ := r₀)) p C
  | .line r o, _ => (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, o)).state

/-- The physical vectors of the strand letter are orthonormal. -/
theorem physVec_even_orth (C D : Fin Lf.order) :
    ∑ i, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even C i) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even D i = if C = D then 1 else 0 := by
  show ∑ i : Fin Lf.order, star ((1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) i C) *
    (1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) i D = _
  simp only [Matrix.one_apply]
  rw [Finset.sum_eq_single C]
  · by_cases h : C = D <;> simp [h]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ C) h

/-- The physical vectors of an odd letter are orthonormal. -/
theorem physVec_odd_orth (o : Bool) (C D : Fin Lf.order) :
    ∑ i, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.odd o) C i) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.odd o) D i = if C = D then 1 else 0 := by
  have hφ := liftPhi_unit Lf hW₀
  cases o
  · have h := congrFun (congrFun (oddDualIso_isometry (triangleDataOfLift Lf hdiag) hφ) C) D
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    exact h
  · have h := congrFun (congrFun (oddIso_isometry (triangleDataOfLift Lf hdiag) hφ) C) D
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    exact h

/-- The physical vectors of a line letter are unit vectors. -/
theorem physVec_line_norm (r : Fin N) (o : Bool) (C : Fin Lf.order) :
    ∑ i, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (.line r o) C i) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (.line r o) C i = 1 :=
  (lineLetterPass_spec Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, o)).2

variable (P : ExactFieldPresentation)

/-- The words of the letters of the tables of single lines. -/
abbrev physTau (b : Fin (lineTables P N).letters) : Word Unit :=
  physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm b)

/-- The dimensions of the letters of the tables of single lines. -/
abbrev physDimP : Fin (lineTables P N).letters → ℕ :=
  physDimW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
    (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P)

/-- **The physical class coordinates** of the tables of single lines. -/
def physCoordsP : ClassCoords (lineRoles P N) (𝕜 := ℂ) (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P)
    Lf.order where
  sort a C i := physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)) C
    (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P) (compiledLetterIdx N a) i)
  line ℓ i := physVec Lf hdiag scale frt hr₀ hrh₀ hW₀
    ((compiledLetterIdx N).symm (compiledLetterIdx N (CompiledLetter.ofLine ℓ))) ⟨0, Lf.order_pos⟩
    (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P) (compiledLetterIdx N (CompiledLetter.ofLine ℓ)) i)

/-- The reindexed inner products of the class vectors of a letter. -/
theorem physVec_sum_equiv (a : CompiledLetter N) (C D : Fin Lf.order) :
    ∑ i, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)) C
      (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P) (compiledLetterIdx N a) i)) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)) D
        (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P) (compiledLetterIdx N a) i) =
    ∑ z, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)) C z) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N a)) D z :=
  Fintype.sum_equiv (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P) (compiledLetterIdx N a))
    _ _ (fun _ => rfl)

/-- Orthonormality of the physical vectors transports along equal letters. -/
theorem physVec_orth_of_eq {a' a : CompiledLetter N} (h : a' = a)
    (ha : ∀ C D, ∑ z, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a C z) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a D z = if C = D then 1 else 0) (C D : Fin Lf.order) :
    ∑ z, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C z) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' D z = if C = D then 1 else 0 := by
  subst h; exact ha C D

/-- **The physical class coordinates are orthonormal.** -/
theorem physCoordsP_orthonormal :
    (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P (N := N)).Orthonormal where
  even C D := by
    refine (physVec_sum_equiv Lf hdiag scale frt hr₀ hrh₀ hW₀ P .even C D).trans ?_
    exact physVec_orth_of_eq Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm_apply_apply _)
      (physVec_even_orth Lf hdiag scale frt hr₀ hrh₀ hW₀) C D
  odd o C D := by
    refine (physVec_sum_equiv Lf hdiag scale frt hr₀ hrh₀ hW₀ P (.odd o) C D).trans ?_
    exact physVec_orth_of_eq Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm_apply_apply _)
      (physVec_odd_orth Lf hdiag scale frt hr₀ hrh₀ hW₀ o) C D
  line ℓ := by
    have e := physVec_sum_equiv Lf hdiag scale frt hr₀ hrh₀ hW₀ P (CompiledLetter.ofLine ℓ)
      ⟨0, Lf.order_pos⟩ ⟨0, Lf.order_pos⟩
    refine e.trans ?_
    have key : ∀ a', a' = CompiledLetter.ofLine ℓ →
        ∑ z, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' ⟨0, Lf.order_pos⟩ z) *
          physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' ⟨0, Lf.order_pos⟩ z = 1 := by
      rintro a' rfl
      exact physVec_line_norm Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ.1 ℓ.2 _
    exact key _ ((compiledLetterIdx N).symm_apply_apply _)

end SymPlGH.Evaluation.Ordinary.TypedRecord
