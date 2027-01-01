module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyCup
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The centre copy weights contracted at a pin (Lemma 15.17)

See Lemma 15.17.

The weights of the copy of the centre contract the scaled columns to the cup of the centre code
(`RNatCell.centre_weight_at_pin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {q : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R₀ : SymPlGH.TwoSorted.ResiduePalette P}
  {D : SymPlGH.TwoSorted.FramedProductData P R₀} {period : ℕ} [NeZero period]
  {pair : OddSupportPair (SymPlGH.TwoSorted.FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : SymPlGH.TwoSorted.FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped SymPlGH.Evaluation.Odd.Record.Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))

/-- The centre copy weights contracted at a pin. -/
theorem centre_weight_at_pin (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    {W : Type} (ξ : ℂ) (Q M : K.codeR.H → Matrix W W ℂ)
    (hQ : ∀ b, (X.L.complexEmbedding root * ξ) • Q b = M b) :
    let d := Equiv.cast (centreH_eq Y N K zs hZ).symm
    ∀ h : (N.family.code (Sum.inr zs)).H,
      (∑ b : K.codeR.H, X.L.complexEmbedding (root * (hF.vec (d.symm h) b).choose) • (ξ • Q b)) =
        ∑ z, (N.family.code (Sum.inr zs)).cup h z • M (d.symm z) := by
  intro d h
  rw [← Equiv.sum_comp d (fun z => (N.family.code (Sum.inr zs)).cup h z • M (d.symm z))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hw : X.L.complexEmbedding (root * (hF.vec (d.symm h) b).choose) =
      X.L.complexEmbedding root * (N.family.code (Sum.inr zs)).cup (d (d.symm h)) (d b) :=
    emb_centreCopy_weight Y N R' K zs hZ X hF root _ b
  rw [hw, Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← hQ, smul_smul, smul_smul,
    mul_comm (X.L.complexEmbedding root) _, mul_assoc]
end SymPlGH.Evaluation.Odd.Record.RNatCell
