module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QTestLinks

/-!
# The links of the prefix witness of a type Q record

See Lemmas 17.26 and 17.24.

`qCapLinks_of` assembles the links `QCapLinks` of the prefix witness of a Q record, for the kernels of the labelled
atoms given by blocks (`qKerL`) and the reading family at one exterior label, from:

* labelled frames with reflections of the blocks (on the compiled atoms) and of the blocks with the pure cups (on the
  compiled atoms and every pure cup), projecting onto the graded supports, and the loop average at that label;
* the record, the average over the exterior labels of the closed values;
* the value links of the templates: the comparison templates decide the four-copy comparisons on equal keys, and the
  test templates and the last comparison and last test templates read their expressions with the blocks of the
  forgotten atoms (`QReads`), and the empty first comparison has the Q value one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] (κ : L.K →+* ℂ)
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nA nC nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (eJ : J₀ ≃ Fin nJ)

section Printed

variable [NeZero Tb.letters] (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

end Printed

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
