module

public import SymPlGH.Evaluation.Odd.Fine.ReaderCovariance
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Even.Record.ActionReaderPoint

/-!
# The opened readers of a fine strand are covariant under the opened exchanges (Section 15)

See Section 15.

The exchange of the strand `p'` past the strand `p` is natural for the reader of the code of `p`
(`strand_reader`), in blocks `exch_readerBlocks`. The slot images of the code of `p` pass the strand `p'`
by the code passage (`slotPointed_passes`), whose blocks form a magic array. So at the regular range
the opened reader of `p` at a slot is covariant under the exchange through the multiplication map
(`exch_jt_openedReader`), and it passes the multiplication map of the strand `p` on the first factor
(`jt_openedReader_first`). Compressed to the component and read through the tensor comparisons, the
opened reader is natural for the opened exchange (`proj_nat`). With the naturality of the product and
unit, the opened fine strand at a component is a strand component given the class of actual arrows
(`strandComponentOfFineActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Record.Direct
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- The flat matrix of an endomorphism of a letter is its bimodule matrix. -/
theorem bflat_letter_endo {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
    {A : L → BimCat F} {a : L} (f : letterObj A a ⟶ letterObj A a) :
    BalObj.bflat f = BimCat.mat f := by
  change (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) * BimCat.mat f * (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)ᴴ = _
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The exchange of two fine strands is natural for the reader of the code of the strand it
passes**, in blocks (Lemma 15.16). -/
theorem exch_readerBlocks (p' p : Bool) (a c : FineProbeLabel S T p') (x : Fin (d.s p)) :
    passageBlock (d.exch p' p) a c * (d.strandReader p).proj x =
      ∑ b, ∑ x', passageBlock (d.pass p p')ᴴ b c x' x •
        ((d.strandReader p).proj x' * passageBlock (d.exch p' p) a b) := by
  have h := d.strand_reader p' p
  rw [reader_eq] at h
  have e := reader_blocks (d.exch p' p) (d.strandPass p' p) (fun x => (d.D p).codeAtom x) _
    (inv_ne_zero ((d.D p).atomColumnLength_ne_zero (d.root p))) h a c x
  simp only [pass, conjTranspose_conjTranspose]
  exact e

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The opened strand `p` at the component, as an opened carrier. -/
abbrev strandData (p : Bool) : OpenedCarrierData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp :=
  carrierData R (d.strandCarrier p) hV hp (pass p)

/-- **The opened readers are natural for the opened exchanges** (Lemma 15.16: covariant at the same
position under `F(R)`): the hypothesis `proj_nat` of the strand component. -/
theorem proj_nat (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (p' : Bool) (a : Fin (d.codeFamily.slotCount sort p)) :
    ((d.codeExchange R hV hp pass).detector p').Natural (d.codeProj R hV hp pass p a) := by
  have hE := exch_jt_reader (refRegAlgebra R.specialDaggerFrobenius) (refRegAlgebra_assoc _)
    (d.strandData R hV hp pass p').recPass
    (inverse_productLaw _ _ _ (d.strandData R hV hp pass p').cu (d.strandData R hV hp pass p').cu'
      (d.strandData R hV hp pass p').passMul)
    ((d.codeFamily.slotPointed R full d.root p).γ a) ((d.strandCarrier p').unitary p).2
    (slotPointed_passes R full d.root (d.strandCarrier p') p a) ((d.strandCarrier p').magic p)
    (d.exch p' p) (d.strandReader p).proj (d.exch_readerBlocks p' p)
  have hπ := (bflat_letter_endo (d.codeProj R hV hp pass p a)).symm.trans
    (OpenedLetterData.bflat_compressEnd (Dl := d.codeLetters R hV hp pass) (a := .inl p)
      ⟨(d.openedReader_commutes R hV hp pass p a).left, (d.openedReader_commutes R hV hp pass p a).right⟩)
  refine OpenedCarrierData.tensorIso_exch_natural (d.strandData R hV hp pass p') (d.strandData R hV hp pass p)
    _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (d.pass_strands R hV hp pass p' p)
    _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (d.pass_strands R hV hp pass p p')
    (d.codeProj R hV hp pass p a)
    (carrierHom R hV hp (d.exch_hom p' p) (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p p'))
    (d.openedReader R p a) ((d.openedReader_commutes R hV hp pass p a).left _ hp) ?_ (d.exch p' p) hE hπ
    (mat_carrierHom R hV hp _ _ _)
  have hJ := jt_natural_left (Z := FineProbeLabel S T p') (d.strandData R hV hp pass p).recPass
    (d.openedReader R p a) (fun z => by
      have e : Record.passRightAct (refRegAlgebra R.specialDaggerFrobenius)
          (d.strandData R hV hp pass p).recPass z =
          rightActM (d.codeFamily.compMulOf sort R.ι) (d.strandData R hV hp pass p).cᴴ z :=
        (rightActM_eq_conj _ (d.strandData R hV hp pass p).c (d.strandData R hV hp pass p).cᴴ
          (d.strandData R hV hp pass p).cu (inverse_productLaw _ _ _ (d.strandData R hV hp pass p).cu
            (d.strandData R hV hp pass p).cu' (d.strandData R hV hp pass p).passMul) z).symm
      rw [e]
      exact actionReader_right_comm _ _ (d.openedReader_right R p a) z)
  exact hJ


/-- **The opened fine strand at a component is a strand component** (Lemma 15.16), given the class
of actual arrows of the opened code. -/
def strandComponentOfFineActual (hk : 0 < (cornerRefFrobenius hV).k) (p : Bool)
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (Act : CodeActual (d := d) (R := R) (hV := hV) (hp := hp) (pass := pass) p) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  d.strandComponentOfFine R hV hp pass hk p full vac hz hmin
    (fun p' a => d.proj_nat R hV hp pass full p p' a) Act

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
