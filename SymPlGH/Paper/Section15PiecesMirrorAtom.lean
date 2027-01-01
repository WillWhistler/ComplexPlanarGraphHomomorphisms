module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# Scalarity of closed diagrams implies minimality of a nonzero cut

For a projection `f` of the cut algebra below `e`, left multiplication
by `f` is a closed diagram in the scalarity test. Evaluating at the unit
shows that `f` is a multiple of `e`. Multiplying by `f` again proves
that either the multiple is one or the projection vanishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix

private theorem mirror_idem_scalar {X : Type} [Fintype X] [DecidableEq X] {A : RegAlgebra X ℂ}
    {e f : X → ℂ} (hff : regAlgProd A f f = f) (hfe : regAlgProd A f e = f)
    {c : ℂ} (h : f = c • e) : f = 0 ∨ f = e := by
  rw [regAlgProd_eq_leftMulR] at hff hfe
  have hfix : (1 - c) • f = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    calc
      f = leftMulR A f *ᵥ f := hff.symm
      _ = leftMulR A f *ᵥ (c • e) := congrArg (fun x => leftMulR A f *ᵥ x) h
      _ = c • f := by rw [Matrix.mulVec_smul, hfe]
  obtain hc | hf := smul_eq_zero.mp hfix
  · exact Or.inr (by rw [h, ← sub_eq_zero.mp hc, one_smul])
  · exact Or.inl hf

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

/-- A nonzero central projection in the cut algebra on which the closed diagrams are scalar is an atom. -/
theorem mirror_atom (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hne : e ≠ 0) :
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O (frobRegAlg R).unit e := by
  refine ⟨hC, hc.2.2, hc.2.1, regAlgProd_unit_right (frobRegAlg_mul_unit R) e, hne, ?_⟩
  intro f hf _ hff hfe
  obtain ⟨hfc, hp⟩ := (inNumberedC_iff M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O f).mp hf
  have hl (a : Fin k → ℂ) : leftMulR (frobRegAlg R) f * leftMulR (frobRegAlg R) a =
      leftMulR (frobRegAlg R) a * leftMulR (frobRegAlg R) f := by
    rw [hfc, StepsBimoduleMaps.leftMulR_mul_rightMulR _ (frobRegAlg_assoc R)]
  obtain ⟨c, hs⟩ := hdiag (leftMulR (frobRegAlg R) f) hl
    (StepsBimoduleMaps.leftMulR_mul_rightMulR _ (frobRegAlg_assoc R) f) (fun B _ => hp B)
  rw [eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R), regAlgProd_comm_of_central hc.1, hfe] at hs
  exact mirror_idem_scalar hff hfe hs

end SymPlGH.Paper.Section15Steps

