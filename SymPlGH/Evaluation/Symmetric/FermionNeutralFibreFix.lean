module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor

/-!
# An endomorphism fixing the points of a neutral frame fixes the neutral fibre

Lemma 17.16 (morphisms
act on the regular fibre by postcomposition). On the fibre over the pairs, the fibre of an endomorphism `w` of the
read word acts on the component of an even or an odd point as the component of the point followed by `w`
(`liftPair_fibreMor_evenComp`, `liftPair_fibreMor_oddComp`). So when the components of points are a neutral frame and
`w` fixes the points, the fibre of `w` fixes every vector of the neutral fibre at every label
(`liftPair_fibreMor_fix_of_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel RegularFermionFibre RegularFibre)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L}

private theorem fibreMor_cv' {X Y : Word L} (w : R.w X ⟶ R.w Y) {a c : J₀ × Bool}
    (h : P.obj a ⟶ R.w X ⊗ P.obj c) : R.fibreMor P w a c *ᵥ R.cv h = R.cv (h ≫ (w ▷ P.obj c)) := by
  rw [fibreMor_mulVec, decode_cv]
  rfl

/-- **The fibre of an endomorphism on the component of an even point** is the component of the point followed by the
endomorphism. -/
theorem liftPair_fibreMor_evenComp (w : R.w N ⟶ R.w N) (g : 𝟙_ Q ⟶ R.w N) (b : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.evenComp Mv g b = R.evenComp Mv (g ≫ w) b := by
  funext ⟨s, i⟩
  erw [RegularFermionFibre.liftPair_apply_mulVec]
  cases s
  · change (R.fibreMor P w (b, false) (b, false) *ᵥ R.cv (LeftFermion.evenHom (P := P) g (b, false))) i =
      R.cv (LeftFermion.evenHom (P := P) (g ≫ w) (b, false)) i
    rw [fibreMor_cv', show LeftFermion.evenHom (P := P) g (b, false) ≫ (w ▷ P.obj (b, false)) =
      LeftFermion.evenHom (P := P) (g ≫ w) (b, false) by
        simp only [LeftFermion.evenHom, comp_whiskerRight, Category.assoc]]
  · change (R.fibreMor P w (b, false) (b, true) *ᵥ (0 : (R.fermionFibre Mv).Idx N (b, false) (b, true) → ℂ)) i = 0
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _

/-- **The fibre of an endomorphism on the component of an odd point** is the component of the point followed by the
endomorphism. -/
theorem liftPair_fibreMor_oddComp (w : R.w N ⟶ R.w N) (q : f ⟶ R.w N) (b : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.oddComp Mv Lf q b = R.oddComp Mv Lf (q ≫ w) b := by
  funext ⟨s, i⟩
  erw [RegularFermionFibre.liftPair_apply_mulVec]
  cases s
  · change (R.fibreMor P w (b, false) (b, false) *ᵥ (0 : (R.fermionFibre Mv).Idx N (b, false) (b, false) → ℂ)) i = 0
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  · change (R.fibreMor P w (b, false) (b, true) *ᵥ R.cv (Lf.oddHom q b)) i = R.cv (Lf.oddHom (q ≫ w) b) i
    rw [fibreMor_cv', show Lf.oddHom q b ≫ (w ▷ P.obj (b, true)) = Lf.oddHom (q ≫ w) b by
      simp only [LeftFermion.oddHom, comp_whiskerRight, Category.assoc]]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
