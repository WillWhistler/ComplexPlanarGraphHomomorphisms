module

public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrier
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMembers
public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix

/-!
# Passages compressed from a larger base (Lemma 13.19 and Section 15)

Lemma 13.19 (carriers, passages and their naturality), Lemma 15.17 (a new code realized
in an opened word passes the carriers by the restrictions of the passages of the opened word), Section 15.

For an isometry `emb : Ω → H` of a code into a larger base, the compression of a passage `Π` with base `Ω` to the base
`H` is `(1 ⊗ emb)ᴴ Π (emb ⊗ 1)` (`compressBase`). The successive passage of two compressions is the compression of the
successive passage when the second passage keeps the range `emb embᴴ` (`compressBase_successive`, from
`Record.compressPass_successive`); a carrier map
natural for the passage is natural for its compression (`compressBase_natural`). So the passage of a code through a
word carrier whose letters pass it by compressions is the compression of the successive passage of the larger base
(`codeWordCarrier_pass_compress`), and a map of tensor carriers natural for the passages of the larger base is natural
for the passage of the code (`Carrier.tensor_block_comm_of_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Compress

variable {Ω H : Type} [Fintype Ω] [DecidableEq Ω] [Fintype H] [DecidableEq H] (e : Matrix Ω H ℂ)

/-- **The compression of a passage to a smaller base** along an isometry `e` of the smaller base into the larger. -/
def compressBase {X : Type} [Fintype X] [DecidableEq X] (A : Matrix (X × Ω) (Ω × X) ℂ) : Matrix (X × H) (H × X) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ e)ᴴ * A * (e ⊗ₖ (1 : Matrix X X ℂ))

/-- Entries of a passage compressed by `e`. -/
theorem compressBase_apply {X : Type} [Fintype X] [DecidableEq X] (A : Matrix (X × Ω) (Ω × X) ℂ) (x x' : X)
    (a c : H) :
    compressBase e A (x, a) (c, x') = ∑ ω, ∑ ω', star (e ω a) * A (x, ω) (ω', x') * e ω' c := by
  simp [compressBase, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  exact Finset.sum_comm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The successive passage of two compressions is the compression of the successive passage**, when the second
passage keeps the range of the isometry. -/
theorem compressBase_successive (hiso : eᴴ * e = 1) (A : Matrix (X × Ω) (Ω × X) ℂ) (B : Matrix (Y × Ω) (Ω × Y) ℂ)
    (hB : MatrixPassNatural B B (e * eᴴ)) :
    successiveCarrierPassage (compressBase e A) (compressBase e B) =
      compressBase e (successiveCarrierPassage A B) := by
  unfold compressBase
  exact (Record.compressPass_successive A B e hiso hB).symm

/-- The compression of the literal exchange is the literal exchange. -/
theorem compressBase_exchange (hiso : eᴴ * e = 1) :
    compressBase e (coordinateCodeExchange (D := Ω) (X := X)) = coordinateCodeExchange (D := H) (X := X) := by
  ext ⟨x, a⟩ ⟨c, x'⟩
  have h := congrFun (congrFun hiso a) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
  rw [compressBase_apply]
  by_cases hx : x = x'
  · subst hx
    simp [coordinateCodeExchange, Matrix.one_apply]
    simpa [Matrix.one_apply] using h
  · simp [coordinateCodeExchange, hx]

/-- The literal exchange keeps every range. -/
theorem exchange_keepsRange (P : Matrix Ω Ω ℂ) :
    MatrixPassNatural (coordinateCodeExchange (D := Ω) (X := X)) (coordinateCodeExchange (D := Ω) (X := X)) P :=
  literalExchange_passNatural (fun w u => coordinateCodeExchange_block w u) P

/-- **The successive passage keeps the range of the isometry** when both passages do. -/
theorem successive_keepsRange {A : Matrix (X × Ω) (Ω × X) ℂ} {B : Matrix (Y × Ω) (Ω × Y) ℂ}
    (hA : MatrixPassNatural A A (e * eᴴ)) (hB : MatrixPassNatural B B (e * eᴴ)) :
    MatrixPassNatural (successiveCarrierPassage A B) (successiveCarrierPassage A B) (e * eᴴ) :=
  successiveCarrierPassage_baseNatural A B (e * eᴴ) (by rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose])
    hA hB

/-- The compression commutes with reading the carrier on new coordinates. -/
theorem reindex_compressBase {X' : Type} [Fintype X'] [DecidableEq X'] (r : X' ≃ X) (A : Matrix (X × Ω) (Ω × X) ℂ) :
    reindexCarrierPassage r (compressBase e A) = compressBase e (reindexCarrierPassage r A) := by
  ext ⟨x, a⟩ ⟨c, x'⟩
  simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, compressBase_apply]

end Compress

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The passage of a code through a tensor carrier, by compressions**: when both carriers pass the code by
compressions of passages of a larger base, and the second keeps the range, the tensor passes it by the compression of
the successive passage. -/
theorem Carrier.tensor_pass_compress (V : F.Carrier X) (W : F.Carrier Y) (s : σ) (e : Matrix Ω (F.code s).H ℂ)
    (hiso : eᴴ * e = 1) {A : Matrix (X × Ω) (Ω × X) ℂ} {B : Matrix (Y × Ω) (Ω × Y) ℂ} (hA : V.pass s = compressBase e A)
    (hB : W.pass s = compressBase e B) (hr : MatrixPassNatural B B (e * eᴴ)) :
    (V.tensor W).pass s = compressBase e (successiveCarrierPassage A B) := by
  rw [Carrier.tensor_pass, hA, hB, compressBase_successive e hiso A B hr]

/-- The successive passage of a larger base through the letters of a word, from passages through each letter. -/
def wordPassOf (Q : ∀ y : σ, Matrix ((F.code y).H × Ω) (Ω × (F.code y).H) ℂ) :
    ∀ v : List σ, Matrix (F.word v × Ω) (Ω × F.word v) ℂ
  | [] => coordinateCodeExchange (D := Ω) (X := F.word [])
  | y :: v => successiveCarrierPassage (Q y) (wordPassOf Q v)

/-- **A word carrier passes a code by compressions** when its letters do, by passages keeping the range: the
compression of the successive passage of the larger base through the letters. -/
theorem codeWordCarrier_pass_compress (s : σ) (e : Matrix Ω (F.code s).H ℂ) (hiso : eᴴ * e = 1)
    (Q : ∀ y : σ, Matrix ((F.code y).H × Ω) (Ω × (F.code y).H) ℂ) :
    ∀ v : List σ, (∀ y ∈ v, (F.codeLetterCarrier y).pass s = compressBase e (Q y) ∧
        MatrixPassNatural (Q y) (Q y) (e * eᴴ)) →
      (F.codeWordCarrier v).pass s = compressBase e (wordPassOf Q v) ∧
        MatrixPassNatural (wordPassOf Q v) (wordPassOf Q v) (e * eᴴ)
  | [], _ => ⟨(compressBase_exchange e hiso).symm, exchange_keepsRange _⟩
  | y :: v, h => by
    obtain ⟨hv, rv⟩ := codeWordCarrier_pass_compress s e hiso Q v fun z hz => h z (List.mem_cons_of_mem y hz)
    obtain ⟨hy, ry⟩ := h y List.mem_cons_self
    exact ⟨Carrier.tensor_pass_compress _ _ s e hiso hy hv rv, successive_keepsRange e ry rv⟩

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
