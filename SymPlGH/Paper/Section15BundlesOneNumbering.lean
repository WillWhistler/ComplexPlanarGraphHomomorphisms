module

public import SymPlGH.Paper.Section15Pieces

/-!
# Lemma 15.67 ((5c) The bundles, and one numbering)

At every cell of every support pair of a two-power cyclic presentation of entry period at least four, of finite raw
type and with conjugation roots, the bundles of the label wires of the grades, of the centre, of `J` and of `J′` are
the new codes of the cell at the four sorts `RNatSort` (`FrobNewCodes`): special dagger Frobenius codes (ordinary wires
with realisable products and units) which pass one another with the Yang–Baxter relation, each product unchanged when
preceded by its self-passage; which pass the coarse label wires (the old codes, by `mixed`) and the legs `V`, `Vᵛ` of
every kept grade (by `passV`, `passW`, with the half-braids); and which with the coarse label wires form one family of
codes (`FrobNewCodes.family`), whose frame resolutions adjoin one numbering to every string of legs, with a placement
on the local palette by the cell's own codes (`RNatCodes`).

* `lemma_15_67`: **Lemma 15.67**, as the statement `RNatCodesAtCells`;
* `lemma_15_67_laws`: the same, with the passage laws of the family spelled out.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd
open SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Matrix

/-- **Lemma 15.67** ((5c) The bundles, and one numbering): at every cell the bundles of the grade labels, of the
centre and of the two structures of piece labels are new codes of the cell, with a placement on the local palette,
forming with the coarse label wires one family passing every string of legs, on which one numbering is adjoined at
every frame resolution, and the copied points of the old sorts act alike on both sides (`RNatCodesAtCells`). -/
theorem lemma_15_67 : RNatCodesAtCells :=
  SymPlGH.Paper.Section15.pieces_a.1

/-- **Lemma 15.67**, with the laws spelled out: at every cell there are new codes `N` with a placement `Np`, the codes
of
the verification component at the cell (`RNatCodes`), whose sorts are the four sorts of the grades, the centre and the
two comparison structures; the codes pass one another by unitaries with the passage laws and the Yang–Baxter relation,
each self-passage fixing the copying tensor (the product unchanged when preceded by the self-passage); and the codes
pass the right and the left carriers of the legs `V`, `Vᵛ` at every kept grade with the half-braids of the passages of
the coarse codes. -/
theorem lemma_15_67_laws {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) :
    ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np ∧ Nonempty (N.τ ≃ RNatSort) ∧
      (∀ t t', FrobPassLaws (N.G.code t) (N.G.T t t')) ∧
      (∀ t t' t'', ProbeHalfBraid (N.G.T t t') (N.G.T t t'') (N.G.T t' t'')) ∧
      (∀ t, N.G.T t t * (N.G.code t).mᴴ = (N.G.code t).mᴴ) ∧
      (∀ m b t, ProbeHalfBraid (N.mixed.mix b t) ((S.V m.1).pass b) ((N.passV m).pass t)) ∧
      (∀ m b t, ProbeHalfBraid (N.mixed.mix b t) ((S.W m.1).pass b) ((N.passW m).pass t)) := by
  obtain ⟨N, Np, hN⟩ := lemma_15_67 C hs finite roots pair S cell
  exact ⟨N, Np, hN, hN.sorts, N.G.laws, N.G.braid, N.G.fixesCopy, N.braidV_on, N.braidW_on⟩

end SymPlGH.Paper.Section15Steps
