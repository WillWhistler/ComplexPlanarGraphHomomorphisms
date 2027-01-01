module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreBridgeOpened

/-!
# Both passing squares of the forward comparison map from the push of the comparison code (Lemma 15.17)

See Lemma 15.17.

The scaled unadjointed push of the comparison code into the centre passes the carrier of the pair and the crossings
with every code (`forward_squares_of_push`): these are the two naturality squares `hf0`, `hf` of the forward map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Record
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- A comparison `M` natural for both carriers and the old mixings gives, after scaling its adjoint by `c`, a map
natural for the pair carrier and the passages of the new code family. -/
theorem forward_squares_of_push (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    {s t : RNatSort} (M : Matrix (Dt t).code.H (Dt s).code.H ℂ) (c : ℂ)
    (hV : ∀ m, MatrixPassNatural ((Dt s).passV m) ((Dt t).passV m) M)
    (hW : ∀ m, MatrixPassNatural ((Dt s).passW m) ((Dt t).passW m) M)
    (hO : ∀ o, MatrixPassNatural (oldMix S (Dt s).code (Dt s).word (Dt s).emb o)ᴴ
      (oldMix S (Dt t).code (Dt t).word (Dt t).emb o)ᴴ M) :
    let N := openedNewCodes Dt L
    let A := frobPairCarrier period N.V' N.W' 0
    MatrixPassNatural (A.pass (Sum.inr t)) (A.pass (Sum.inr s)) (c • Mᴴ) ∧
    ∀ u, MatrixPassNatural (N.family.T (Sum.inr t) u) (N.family.T (Sum.inr s) u) (c • Mᴴ) := by
  intro N A
  refine ⟨(openedNewCodes_pair_natural_adjoint (Dt := Dt) (L := L) hV hW 0).smul c, ?_⟩
  intro u
  exact ((openedNewCodes_T_natural Dt L hV hW hO u).adjoint
    (N.family.laws (Sum.inr s) u).coiso (N.family.laws (Sum.inr t) u).iso).smul c

end SymPlGH.Evaluation.Odd.Record
