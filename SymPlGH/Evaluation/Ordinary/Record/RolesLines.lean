module

public import SymPlGH.Evaluation.Ordinary.Record.RolesEven
public import SymPlGH.Evaluation.Ordinary.CodeChargeCalc

@[expose] public section

attribute [local simp] Function.swap

/-!
# The exchange of two lines is passed by the code

See Lemmas 17.8 and 17.9. In physical
coordinates the coupon of the exchange of two lines `ℓ, ℓ'` is the rank-one map
`|t_ℓ' ⊗ t_ℓ⟩⟨t_ℓ ⊗ t_ℓ'|` between the products of their field states (`physRole_swap`). The two
products have the charges `σ_ℓ σ_ℓ'` and `σ_ℓ' σ_ℓ`, equal when the line charges commute, and a
rank-one map between unit states of equal charge is passed by the code (`codePasses_ketBra`); so
the code passes the exchange (`projPasses_swap`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The product state of two lines, the first letter first. -/
def twoLineState (ℓ ℓ' : LineLetter N) :
    cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (.tensor (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
        (.tensor (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ') .empty)) → ℂ :=
  fun p => physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ p.1 *
    (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' p.2.1 * 1)

section Generic

variable {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  {ρ : CompiledRoles T N W} {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim n)
  (U : Fin n → Fin n → ℂ) (wt : LineLetter N → Fin n → ℂ)

/-- The class product vector of two line letters. -/
theorem wv_two_lines_apply (ℓ ℓ' : LineLetter N) (i : Fin (dim (ρ.letter (CompiledLetter.ofLine ℓ))))
    (j : Fin (dim (ρ.letter (CompiledLetter.ofLine ℓ')))) :
    wv cc [CompiledLetter.ofLine ℓ, CompiledLetter.ofLine ℓ'] [] (i, (j, ())) =
      cc.line ℓ i * (cc.line ℓ' j * 1) := by
  show wordVec cc [CompiledLetter.ofLine ℓ, CompiledLetter.ofLine ℓ']
    [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter (CompiledLetter.ofLine ℓ')] [] (i, (j, ())) = _
  rw [wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented swap of two lines. -/
theorem presentedRole_swap_apply (ℓ ℓ' : LineLetter N)
    (o : WordIdx dim ((CompiledRole.output ρ.words (.swap ℓ ℓ')).map ρ.letter))
    (i : WordIdx dim ((CompiledRole.input (W := W) (.swap ℓ ℓ')).map ρ.letter)) :
    presentedRole cc U wt (.swap ℓ ℓ') o i =
      wv cc [CompiledLetter.ofLine ℓ', CompiledLetter.ofLine ℓ] [] o *
        star (wv cc [CompiledLetter.ofLine ℓ, CompiledLetter.ofLine ℓ'] [] i) := by
  simp only [presentedRole, ketBra, Finset.univ_unique, Finset.sum_singleton]

end Generic

/-- **The physical coupon of the exchange of two lines** is `|t_ℓ' ⊗ t_ℓ⟩⟨t_ℓ ⊗ t_ℓ'|`. -/
theorem physRole_swap (ℓ ℓ' : LineLetter N) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.swap ℓ ℓ') =
      Matrix.of fun z x => twoLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' ℓ z *
        star (twoLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ℓ' x) := by
  ext ⟨z₁, z₂, u⟩ ⟨x₁, x₂, v⟩
  refine (presentedRole_swap_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
    (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1)
    (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) ℓ ℓ' _ _).trans ?_
  refine congrArg₂ (fun a b => a * star b)
    ((wv_two_lines_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ℓ' ℓ _ _).trans ?_)
    ((wv_two_lines_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ℓ ℓ' _ _).trans ?_)
  · exact congrArg₂ (fun a b => a * (b * 1))
      (congrArg _ (Equiv.apply_symm_apply _ _)) (congrArg _ (Equiv.apply_symm_apply _ _))
  · exact congrArg₂ (fun a b => a * (b * 1))
      (congrArg _ (Equiv.apply_symm_apply _ _)) (congrArg _ (Equiv.apply_symm_apply _ _))

end SymPlGH.Evaluation.Ordinary.TypedRecord
