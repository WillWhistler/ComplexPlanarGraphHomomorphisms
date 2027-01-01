module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Algebra.SuperStar.BlockDimension
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The scales of the code of the centre at the cell lie in the field of the presentation (Lemma 15.17)

Lemma 15.17 (with the product multiplied by `d_B^(1/2)` and the unit divided by `d_B^(1/2)`, `Z`
is an actual even code; `d_B = dim B_i` counts vectors in the algebra), Theorem 15.22
(graded-simple algebras of matrix or queer type), Theorem 15.1 (the conjugation roots: `√n` for `n ≤ q`
is the value of an element of the field).

The scale of the product of the code of the centre at the cell is `a = √d_B √s_t √s_f` and that of its unit is
`b = a⁻¹` (`cellCentreA`, `cellCentreB`, `cellCentre_ab`):

* `LiftCentres.dB_sq_or_two_mul_sq`: on a component acting nonzero on the host, `d_B` is the dimension of a
  graded-simple block (`VacuumBlocksRead.r_pos`), so `d_B = s²` or `d_B = 2 k²` (`exists_sq_or_two_mul_sq`);
* `RNatCell.Centres.dB_sq_or_two_mul_sq`: the same for the components of the cell of a support pair, some component
  acting nonzero on the host (`RNatCell.Centres.exists_lact_ne_zero`);
* `RNatCell.cellCentreA_field`, `RNatCell.cellCentreB_field`: **`a` and `b` are the values of nonzero elements of the
  field of the presentation** (`RNatCell.cellCentreA_field_of_dB`, `RNatCell.cellCentreB_field_of_dB`);
* `RNatCell.liftCentreScaleA_field`, `RNatCell.liftCentreScaleB_field`: the same for the components of any natural
  projection of the host, on a component acting nonzero on the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The block dimension is a square or twice a square -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {side : Bool → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage} {V : ∀ x, LiftVacuum X x} {symm : LiftSymm real X}
  {e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}

/-- **The block dimension is a square or twice a square** (Lemma 15.17 and Theorem 15.22): on a component acting nonzero
on the host, `d_B` is the dimension of a block of its `VacuumBlocksRead`, a graded-simple algebra of matrix type
(`s²`) or of queer type (`2 k²`). -/
theorem LiftCentres.dB_sq_or_two_mul_sq (Cn : LiftCentres real ru X hru fix hut law V symm e) (i : Fin Cn.k)
    (hi : lact (Cn.o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0) :
    (∃ s : ℕ, 0 < s ∧ Cn.dB = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ Cn.dB = 2 * k ^ 2 := by
  have h := Cn.one i hi
  have hN := (Cn.W i).dim ⟨0, (Cn.W i).r_pos⟩
  rw [h] at hN
  rcases SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra.exists_sq_or_two_mul_sq
      ((Cn.W i).gradedSimple ⟨0, (Cn.W i).r_pos⟩) (by rw [hN]; exact Cn.dB_pos) with ⟨s, hs, hsN⟩ | ⟨k, hk, hkN⟩
  · exact Or.inl ⟨s, hs, hN.symm.trans hsN⟩
  · exact Or.inr ⟨k, hk, hN.symm.trans hkN⟩

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The scales of the code of the centre at the cell of a support pair -/

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (X : RNatCell S C finite)

open scoped Notation.ExtX Notation.LiftsX Notation.URealX Notation.FixX Notation.HutX Notation.VacX Notation.HostX
  Notation.LCX_2

/-- **The scale of the product of the code of the centre of components is the value of a nonzero element of the
field** (Lemma 15.17): on a component acting nonzero on the host, `d_B` is a square or twice a square
(`LiftCentres.dB_sq_or_two_mul_sq`), so `√d_B √s_t √s_f` is (`liftCentreScaleA_field_of_dB`). -/
theorem liftCentreScaleA_field {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t =
      ((Real.sqrt Cn.dB : ℝ) : ℂ) * (RangeClosure.k ((VacX) true).s * RangeClosure.k ((VacX) false).s) :=
  liftCentreScaleA_field_of_dB X Cn i hi (Detectors.Alpha.LiftCentres.dB_sq_or_two_mul_sq Cn i hi)

/-- **The scale of the unit of the code of the centre of components is the value of a nonzero element of the field**
(Lemma 15.17): on a component acting nonzero on the host (`liftCentreScaleB_field_of_dB`). -/
theorem liftCentreScaleB_field {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t =
      (((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((VacX) true).s * RangeClosure.k' ((VacX) false).s) :=
  liftCentreScaleB_field_of_dB X Cn i hi (Detectors.Alpha.LiftCentres.dB_sq_or_two_mul_sq Cn i hi)

/-- **The block dimension of the cell is a square or twice a square** (Lemma 15.17 and Theorem 15.22): some component
of the cell acts nonzero on the host (`Centres.exists_lact_ne_zero`), and `d_B` is the dimension of a graded-simple
block there. -/
theorem Centres.dB_sq_or_two_mul_sq (Cn : X.Centres) :
    (∃ s : ℕ, 0 < s ∧ Cn.dB = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ Cn.dB = 2 * k ^ 2 := by
  obtain ⟨i, hi⟩ := Centres.exists_lact_ne_zero X Cn
  exact Detectors.Alpha.LiftCentres.dB_sq_or_two_mul_sq Cn i hi

end SymPlGH.Evaluation.Odd.Record.RNatCell
