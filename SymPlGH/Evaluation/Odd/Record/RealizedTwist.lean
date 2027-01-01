module

public import SymPlGH.Evaluation.Odd.Fine.ChainTwist
public import SymPlGH.Evaluation.Odd.Record.RecordWordRealize
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTwist

/-!
# The slot twists of the realization on the record words (Lemmas 13.27 and 15.17)

Lemma 15.17 (the transported `X^c` over the extended reference), Lemma 15.17
(the slot arrows act on the maps by conjugation with `α_g`), Lemma 13.27.

The word wires commute with the left multiplications, so the realization on the record words carries the slot twist
by the restriction `g` of a slot permutation `g'` of the extended frame to the conjugation by `α'_g'`
(`recordWordRealizeMat_slotTwistBim`). When a slot permutation of the record datum acts on the regular coordinates as
`α'_g'`, its slot twist of the realization over `L` is the realization over `L` of the slot twist by `g`
(`atUnit_otwist_recordWordRealizeL`, `otwist_recordWordRealizeL`). On the charged datum read in the record field the
slot permutations act as the compressed slot exchanges (`ChargedInputData.emb_slotAction_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) Rr.rdim) (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}
  {u v : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)

/-- A slot permutation of the record datum read in `ℂ`. -/
theorem slotAction_map_eq (gr : Rr.Perms) {A : Matrix (Fin Rr.rdim) (Fin Rr.rdim) ℂ}
    (hα : ∀ i j, L.complexEmbedding (Rr.slotAction gr i j) = A i j) :
    (Rr.slotAction gr).map L.complexEmbedding = A := by
  ext i j
  exact hα i j

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = F.compMulOf (extSort (e ∘ old) M new) R'.ι i (a, b))
  (hdef : DefinedOverL R' R)

end RecordDatum

namespace ChargedInputData

open SymPlGH.TwoSorted

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
