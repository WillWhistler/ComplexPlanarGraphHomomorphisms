module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftWireRange
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeNatural
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realised projections at a common corner in grade-diagonal form, and the lifts on one block

Lemma 15.16 (the vacuum projection `Π_0 = Σ_g λ(z_g) ρ(z_g)` of the total-zero code),
Lemma 15.17 (the central support of a block), Lemma 15.17.

At a common corner, the chain projection of a piece `a` is cut by the image of a central element `k_a` of the datum
and is grade-diagonal: `Π_a = λ(π k_a) Σ_g λ(π χ_g) ρ(π χ_g)`. Reading through the wires carries the central actions of
the corner to the central actions of the reference, cut by the support of the compression (`realize_pieceCut`). So,
when the support `k` of the corner contains `k_a` (`k k_a = k_a`), a record projection read as the realised projection
of the piece is `P_a = k_a Σ_g χ_g (·) χ_g` (`projGradeDiag_of_realize`). A record map read as the reading of a chain
map is fixed by the left cut by the support of the compression (`ocut_fix_of_realize`).

When `k_a` is the central support of one block, the central supports of the blocks act on the lift of the piece as the
identity for that block and as zero for the others (`liftOneBlock_of_pieceCut`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory

variable {K K' : Type} [Ring K] [Algebra ℂ K] [StarRing K] [Ring K'] [Algebra ℂ K'] [StarRing K']
  {F : RefFrobenius K} {F' : RefFrobenius K'} {π : K →⋆ₐ[ℂ] K'}

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A finite sum of bimodule maps is a bimodule map. -/
theorem obimod_finset_sum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} (f : ι → R.OMap u v)
    (hf : ∀ i, R.OBimod laws (f i)) : R.OBimod laws (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact obimod_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact obimod_add (hf a) ih

/-- The reading of a sum of bimodule maps is the sum of the readings. -/
theorem openedHom_add_bimod {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (hfg : R.OBimod laws (f + g)) :
    R.openedHom laws (f + g) hfg = R.openedHom laws f hf + R.openedHom laws g hg := by
  apply mat_injective
  rw [mat_add, openedHom_mat, openedHom_mat, openedHom_mat]
  show (atUnit (R.regAlgebra laws) (f + g)).map L.complexEmbedding =
    (atUnit (R.regAlgebra laws) f).map L.complexEmbedding + (atUnit (R.regAlgebra laws) g).map L.complexEmbedding
  rw [atUnit_add, Matrix.map_add L.complexEmbedding (map_add L.complexEmbedding)]

/-- The reading of a finite sum of bimodule maps is the sum of the readings. -/
theorem openedHom_finset_sum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} (f : ι → R.OMap u v)
    (hf : ∀ i, R.OBimod laws (f i)) (hs : R.OBimod laws (∑ i ∈ s, f i)) :
    R.openedHom laws (∑ i ∈ s, f i) hs = ∑ i ∈ s, R.openedHom laws (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply mat_injective
    ext x y
    simp [openedHom_mat, unitValC, atUnit]
    exact map_zero L.complexEmbedding
  | insert a s ha ih =>
    have hs' := obimod_finset_sum s f hf
    rw [openedHom_congr' (Finset.sum_insert ha) hs (obimod_add (hf a) hs'), openedHom_add_bimod (hf a) hs',
      ih hs', Finset.sum_insert ha]

/-- The central elements of the datum multiply in the reference as in the datum. -/
theorem refCentral_mul (z w : R.Reg → L.K) :
    R.refCentral laws z * R.refCentral laws w = R.refCentral laws (R.prod z w) :=
  Subtype.ext (leftMulC_mul laws z w)

namespace OpeningWireFamily

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)

variable {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))

end OpeningWireFamily

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
