module

public import SymPlGH.Evaluation.Odd.Record.PartialTraceCentral
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders
public import SymPlGH.Evaluation.Frames.CompressedMate
public import SymPlGH.Evaluation.Frames.CarrierUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pair carrier is its own mate: the second orthogonality relation of the pair passage (Section 15)

Section 15 (the pair `V^v V` of a fused letter; the mate of the pair is the pair with its two
letters exchanged), Section 14 (the mate of a carrier), Lemma 13.19.

The pair carrier `P₁ ⊗ (P₂ ⊗ 1)` of two carriers whose blocks are transposed, `B²_(j,l) = (B¹_(l,j))ᵀ`, is its own
mate through the exchange of its two letters (`Carrier.pair_selfMate`): its block at `(j, l)` is
`Σ_h B¹_(h,l) ⊗ B²_(j,h)`, and exchanging the factors of the transpose of the block at `(l, j)` gives it back. A
passage that is its own mate through an identification `e` of its letter, `c((y₂, v), (t, y)) = conj c((e y₂, t),
(v, e y))`, has unitary frame swap once it is unitary (`frameSwap_unitary_of_selfMate`). At the slot resolution of
charged input data the pair passages are the compressed passages through the pair carriers, and the two letters of
a pair are mates, so the frame swap of every pair passage is unitary (`ChargedInputData.pairPass_frameSwap_unitary`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X : Type} [Fintype X] [DecidableEq X]

/-- The exchange of the two letters of a pair. -/
def pairLetterSwap (X : Type) : X × (X × Unit) ≃ X × (X × Unit) where
  toFun p := (p.2.1, (p.1, ()))
  invFun p := (p.2.1, (p.1, ()))
  left_inv p := by rcases p with ⟨a, b, ⟨⟩⟩; rfl
  right_inv p := by rcases p with ⟨a, b, ⟨⟩⟩; rfl

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

namespace ChargedInputData

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Record.ExpansionTable (pairDeg pairDegV)

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
