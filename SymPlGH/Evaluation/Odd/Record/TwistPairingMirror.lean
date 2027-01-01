module

public import SymPlGH.Evaluation.Odd.Record.TurnBlockMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The mirror of the turned side actions for the host pairing twisted by an exchange of the blocks
(Lemma 15.17)

Lemma 15.17 (the Frobenius cup of the vacuum pairs each block with itself), Lemma 15.17.

The nested pairing of a host of two blocks pairs the first block with the second. Twisted on its dual side by an
isomorphism `τ` of the host (`RecordVacua.hostTwistPairing`), for instance the exchange of the two blocks, it pairs
each block with itself. The adjoint of the mate for a pairing twisted on the dual side is that for the untwisted pairing
after the adjoint of the inverse twist (`mateAdjoint_congrRight_source`), and a tensor product with a pairing twisted on
the dual side is the tensor product twisted beside it (`tensor_congrRight_eq`). So when the adjoint of the mate of the
turned right action of each block on `dᵛ` is the turned left action of the same block on `d`
(`RecordVacua.TurnBlockMirrorSame`), the turned side actions of the host are mirrors of each other for the twisted
pairing provided the twist carries the turned left action of the host with the blocks in the exchanged order to the
turned left action of the host (`RecordVacua.turnedSide_mirror_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

section Mates

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [Preadditive C] [Linear ℂ C] (dg : MonoidalDagger C)

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

open scoped Notation.𝔻_𝔼 Notation.𝔹 Notation.n

variable (X d) in
/-- **The host pairing twisted on its dual side** by an isomorphism `τ` of the host (for the exchange of the two
blocks, it pairs each block with itself). -/
@[instance_reducible]
def hostTwistPairing (P₁ : ExactPairing 𝔻 𝔼) (P₂ : ExactPairing 𝔼 𝔻) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (τ : X.rH v ≅ X.rH v) :
    ExactPairing (X.rH v) (X.rH v) :=
  @exactPairingCongrRight (WordCat laws) _ _ (X.rH v) (X.rH v) (X.rH v) (X.hostSelfPairing d P₁ P₂ v hH) τ

/-- **The turned left action of the host with the blocks in the exchanged order**: the first block acts first. -/
def turnedSideRUSwap (B : X.BlockLetterActs d) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) : R.OMap (X.host v ++ [d]) [d] :=
  ocast R (by rw [hH]; rfl) rfl
    (ocomp laws (B.turnD v false) (otensor laws (oid laws [d, R.dual d, d, R.dual d]) (B.turnD v true)) :
      R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d])

/-- **The mirror of each turned block action with itself**: for the pairing of the letter `dᵛ` and the nested pairing
of a block, the adjoint of the mate of the turned right action of each block on `dᵛ` is the turned left action of the
same block on `d`. -/
def TurnBlockMirrorSame (B : X.BlockLetterActs d) (P₁ : ExactPairing 𝔻 𝔼) (P₂ : ExactPairing 𝔼 𝔻) (v : X.V) :
    Prop :=
  ∀ b : Bool, mateAdjoint (wordDagger laws) (P₂ ⊠ ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂))) P₂
      (wordRd laws (B.turnDv v b) : 𝔼 ⊗ 𝔹 ⟶ 𝔼) = (wordRd laws (B.turnD v b) : 𝔹 ⊗ 𝔻 ⟶ 𝔻)

/-- **The mirror of each turned block action with itself from the mirrors of its passages and its chart.** -/
theorem turnBlockMirrorSame_of_parts (hB : B.Obimod) (P₁ : ExactPairing 𝔻 𝔼) (P₂ : ExactPairing 𝔼 𝔻) (v : X.V)
    (hε₂ : P₂.evaluation' = wordRd laws (capDual laws d B.hdd))
    (hη₁ : (wordDagger laws).adjoint P₁.coevaluation' = P₂.evaluation')
    (hpass : ∀ b, mateAdjoint (wordDagger laws) (P₂ ⊠ ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂))) (((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂)) ⊠ P₂)
      ((wordDagger laws).adjoint (wordRd laws (B.passDv v b) : 𝔹 ⊗ 𝔼 ⟶ 𝔼 ⊗ 𝔹)) =
      (wordRd laws (B.passD v b) : 𝔹 ⊗ 𝔻 ⟶ 𝔻 ⊗ 𝔹))
    (hchart : ∀ b, mateAdjoint (wordDagger laws) ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂)) (P₂ ⊠ P₁)
      (wordRd laws (B.chart v b) : 𝔹 ⟶ 𝔼 ⊗ 𝔻) = (wordRd laws (B.chart v b) : 𝔹 ⟶ 𝔼 ⊗ 𝔻)) :
    X.TurnBlockMirrorSame B P₁ P₂ v := by
  intro b
  rw [wordRd_turnDv_eq hB P₂ hε₂ v b, wordRd_turnD_eq hB P₂ hε₂ v b]
  exact turnBlock_mirror (wordDagger laws) P₁ P₂ ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂)) _ _ _ _ (hpass b) (hchart b) hη₁

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
