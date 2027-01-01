module

public import SymPlGH.Evaluation.Odd.Codes.FrobPairPass
public import SymPlGH.Evaluation.Odd.Codes.FrobReader
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement
public import SymPlGH.Even.Record.ResolvedRight
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# The passages through the pair words at the Frobenius frame

See Section 15.

At charged data on the resolved frame of a resolution of the regular frame of a family of codes of
Theorem 13.16 and Lemma 13.19, with the
letters given by the charged carriers, the passage of the frame through a word is the successive passage through its
first letter and the rest (`wordC_cons_successive`), so the passage through the pair word of a fused letter is the
passage through the carrier of the pair, the tensor of the carriers of its two letters
(`ResolvedChargedData.pairPass_carrier`, from `FrameResolution.carrierPass_tensor` and
`FrameResolution.carrierPass_unitC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Words

variable {n : ℕ} {dim : Fin n → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The passage through a word is the successive passage through its first letter and the rest** (Lemma 13.19:
for a word the passages are taken successively). -/
theorem wordC_cons_successive (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) ℂ) (a : Fin n)
    (w : List (Fin n)) : wordC c (a :: w) = successiveCarrierPassage (c a) (wordC c w) := by
  ext ⟨⟨y, Y⟩, l'⟩ ⟨l, ⟨z, Z⟩⟩
  rw [successiveCarrierPassage_apply]
  rfl

end Words

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

section Pair

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}

/-- **The passage of the frame through the pair word of a fused letter is the passage through the carrier of the
pair** (Lemma 13.19: crossings extend to words by cabling; Section 15): the successive passage through the carriers of
its letters of degrees `1` and `-1`, at charged data on the resolved frame of a resolution of the regular frame. -/
theorem ResolvedChargedData.pairPass_carrier
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
    (a : Fin 2) : X.pairPass a = R.carrierPass (frobPairCarrier period V W a) := by
  show wordC (fun b => R.carrierPass (frobChargedCarrier period V W (Charged.chargeOf period b)))
      (chargedPair period a) = R.carrierPass (frobPairCarrier period V W a)
  rw [FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor,
    FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor, FrobCodeFamily.Coords.FrameResolution.carrierPass_unitC,
    wordC_cons_successive, wordC_cons_successive]
  rfl

end Pair

end SymPlGH.Evaluation.Odd.Record
