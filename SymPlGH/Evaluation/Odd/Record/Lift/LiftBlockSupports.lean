module

public import SymPlGH.Evaluation.Odd.Record.ChainBlockLift
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyTransport
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut

/-!
# The supports of the block lifts at the verification components (Section 15)

Lemma 15.17 (the available projections are central and closed under products, so two minimal ones are equal or
orthogonal; `h Y = Y k` at the minimal available projections).

A bimodule on which a central idempotent `s` acts by the identity on both sides is acted on equally on both sides by
every central `k` equal to `s` or orthogonal to it (`BimCat.unitCommutes_of_support`); more generally `k` on the
right and `k'` on the left agree when each is equal or orthogonal to the support of its side and the two alternatives
match (`BimCat.unitRight_eq_unitLeft_of_supports`).

At the block lifts of the pieces (`blockLift`, cut on the left by their supports, `unitLeft_blockLift`):

* a central element passing the record projection that a block lift realises acts on the block lift equally on both
  sides (`unitCommutes_blockLift_of_law`, from `transCut_of_reader`); at the corner of a piece, composed on the left
  with any bimodule map, this is the transport law of its reader (`unitCommutes_blockLift_of_cornerComp`, from
  `ocomp_pieceCorner_ocut_eq_rcut`);
* when the supports are verification components (`VerComponents`), two of them are equal or orthogonal in the
  reference (`refCentral_supp_eq_or_orth`, from `VerComponents.orth`), so every component acts equally on both sides
  of every block lift on which its own support does (`unitCommutes_blockLift_component`). With the transport law of
  the components through the readers (`ComponentMoves`) this holds at every block lift realising the corner of its
  piece (`unitCommutes_blockLift_of_moves`): the support hypothesis of the projection rule at the block lifts
  (`chainProjRuleAt_blockLift`, at the supports and at members that are components), and the supports at the two
  ends of an exchange past a block lift (`unitRight_eq_unitLeft_blockLift`) in the transported rule
  (`physRule_blockLift`).

An exchange `q : X ⊗ T → T' ⊗ X` carries the right action of `z` on `T` to the right action of `k` on `T'` when the
right action of `z` on `X` is its left action of `k` (`transNatural_unitRight`), as for the left actions
(`transNatural_unitLeft`); so when the positions act equally on both sides of `X` it carries the grade-diagonal
projection of `T` to that of `T'` (`BimCat.transNatural_gradeDiag`), and at the chain lifts of grade zero the range
projection of the lift of one piece to that of another (`transNatural_chainProj_gradeLift`, Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section Exchange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Carrying by an exchange is closed under finite sums. -/
theorem TransNatural.sum {X T T' : C} {q : X ⊗ T ⟶ T' ⊗ X} {ι : Type*} (s : Finset ι) (f : ι → (T ⟶ T))
    (f' : ι → (T' ⟶ T')) (h : ∀ i ∈ s, TransNatural q (f i) (f' i)) :
    TransNatural q (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  unfold TransNatural at *
  rw [whiskerLeft_sum, Preadditive.sum_comp, sum_whiskerRight, Preadditive.comp_sum]
  exact Finset.sum_congr rfl h

end Exchange

namespace BimCat

open MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The endomorphism of the unit of a central element depends only on the element. -/
theorem centralUnit_congr {z w : K} (hzw : z = w) (hz : ∀ a, z * a = a * z) (hw : ∀ a, w * a = a * w) :
    centralUnit (F := F) z hz = centralUnit w hw := by
  subst hzw
  rfl

section GradeDiag

variable {G : Type} [Fintype G] [DecidableEq G] {e : G → K} {hc : ∀ g a, e g * a = a * e g}

end GradeDiag

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {π : R.refAlgebra laws →⋆ₐ[ℂ] K'}

namespace OpeningWireFamily

variable {Fo : RefFrobenius K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hι₀ : ∀ a, ι₀ a ≫ BimCat.adj (ι₀ a) = 𝟙 (X₀ a))
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)

variable (S : R.VerComponents) (u : Fin p → S.ι) (hhu : ∀ a, h a = π (R.refCentral laws (S.supp (u a))))

section GradeLift

variable {G : Type} [Fintype G] [DecidableEq G] (e : G → K') (hc : ∀ g a, e g * a = a * e g)
  (horth : ∀ g h, e g * e h = if g = h then e g else 0) (hstar : ∀ g, Star.star (e g) = e g)

end GradeLift

end OpeningWireFamily

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
