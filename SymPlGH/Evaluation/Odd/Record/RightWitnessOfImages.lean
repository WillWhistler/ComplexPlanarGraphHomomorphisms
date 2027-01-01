module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomImageSelection
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat

/-!
# A right witness from the images of the blocks at a member (Lemma 15.17)

See Lemma 15.17.

At an atom above a member, if every nonzero image of a block is a left multiplication by an element of the letter
algebra commuting with it, some block fixes the copy (`RecordDatum.LetterAlgebra.land_of_member_images`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)

/-- If the images of the members under the letter algebra act on `V` by left multiplications, some
block fixes `V`. -/
theorem LetterAlgebra.land_of_member_images {L : ExactFieldPresentation} {R : RecordDatum L}
    {laws : R.Laws} {ls : Set (Fin R.letters)} {P : R.LetterAlgebra laws ls}
    {ι Y Z : Type} [Fintype ι] [Fintype Y] [DecidableEq Y] [Fintype Z]
    (e : R.Reg → L.K) (hAt : ∃ c, P.IsAtom c ∧ R.prod c e = e)
    (U : Matrix Y Y ℂ) (Θ V : Matrix (R.Reg × Y) Z ℂ)
    (hV : V = ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * ((R.leftMulC e ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ))
    (hne : (R.leftMulC e ⊗ₖ U) * Θ ≠ 0)
    (T : ι → Matrix (R.Reg × Y) (R.Reg × Y) ℂ)
    (hid : ∀ k, T k * (T k * V) = T k * V)
    (hsum : ∑ k, T k * V = V)
    (hcomm : ∀ G ∈ R.refAlgebra laws, ∀ k, T k * (G ⊗ₖ 1) = (G ⊗ₖ 1) * T k)
    (himg : ∀ k, T k * V ≠ 0 → ∃ g, P.mem g ∧ T k * V = (R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * V) :
    ∃ k, T k * V = V := by
  obtain ⟨c,hc,hce⟩ := hAt
  have hv : V = (R.leftMulC e ⊗ₖ U) * Θ := by
    rw [hV, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hcV : (R.leftMulC c ⊗ₖ (1 : Matrix Y Y ℂ)) * V = V := by
    rw [hv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, leftMulC_mul laws, hce, Matrix.one_mul]
  refine LetterAlgebra.land_of_atom_images hc V T hcV (hv.symm ▸ hne) hsum hid ?_
  intro k hk
  obtain ⟨g,hg,he⟩ := himg k hk
  have hG : R.leftMulC g ∈ R.refAlgebra laws :=
    Submodule.subset_span (s := Set.range R.leftMulC) ⟨g,rfl⟩
  exact ⟨g,hg,he,by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm _ hG k]⟩

end SymPlGH.Evaluation.Odd.Record.RecordDatum
