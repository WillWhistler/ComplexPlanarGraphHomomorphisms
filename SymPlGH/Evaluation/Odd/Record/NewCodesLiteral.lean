module

public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates

/-!
# The new codes with literal crossings (Lemmas 13.19, 13.28 and 15.17)

Section 15 (the crossings with the old codes are the old passage and its inverse, the mixed half-braid with an
old code being the old naturality; onto in coordinate copies), Lemma 15.17 (the structures of the codes act literally
on their copies), Theorem 13.16 (all calculations can be made faithfully with literal exchanges and coordinate COPY on
abstract sets `X_s`), Lemma 13.19 (the merges turn every code crossing into an exchange of copies).

For finite sets `X t`:

* `CodeFamily.Carrier.literal`: a carrier passed by every code of a family by the literal exchanges;
* `chargedCarrier_literal`: the charged carriers of the literal carriers pass the codes literally;
* `NewCodes.literal`: **the new codes of the verification component with literal crossings**, the COPY codes of the
  sets `X t` crossing literally (`Codes.literalCodeFamily`), the literal mixed crossings with the outer codes and the
  literal half-passages through the carriers of every grade; the laws of Lemma 15.17 hold by the lemmas of the literal
  exchange (`Structure/LiteralBraids`), and the entries are `0` and `1`;
* `NewCodes.literal_G`: its codes are the literal family of the sets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The literal carrier**: every code of the family passes `Y` by the literal exchange. -/
def CodeFamily.Carrier.literal (F : CodeFamily σ) (Y : Type) [Fintype Y] [DecidableEq Y] : F.Carrier Y where
  pass s := coordinateCodeExchange (D := F.X s) (X := Y)
  unitary _ := literal_unitary
  magic _ := literal_magic
  braid _ _ := probeHalfBraid_self_literal_literal _

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Frames.CodeFamily

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- **The charged carriers of the literal carriers pass the codes literally.** -/
theorem chargedCarrier_literal {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (a : Fin (2 * period))
    (t : σ) :
    (chargedCarrier period (fun _ => Carrier.literal F (Fin q)) (fun _ => Carrier.literal F (Fin q)) a).pass t =
      coordinateCodeExchange (D := F.X t) (X := Fin q) := by
  unfold chargedCarrier
  split <;> rfl

variable (S : ChargedSupportInputs D period pair)

/-- **The new codes of the verification component with literal crossings** (Lemmas 13.19, 13.28 and 15.17):
the COPY codes of finite sets crossing literally, the literal mixed crossings with the outer codes and the literal
half-passages through the carriers of every grade. -/
def NewCodes.literal {τ : Type} [Fintype τ] [DecidableEq τ] (X : τ → Type) [∀ t, Fintype (X t)]
    [∀ t, DecidableEq (X t)] : NewCodes S where
  τ := τ
  G := Codes.literalCodeFamily X
  mixed := MixedCrossing.literal S.outer (Codes.literalCodeFamily X)
  passV _ := Carrier.literal (Codes.literalCodeFamily X) (Fin q)
  passW _ := Carrier.literal (Codes.literalCodeFamily X) (Fin q)
  braidV_on _ _ _ := probeHalfBraid_literal_self_literal _
  braidV_no _ _ _ := by rw [MixedCrossing.literal, literal_adjoint]; exact probeHalfBraid_literal_literal_self _
  braidW_on _ _ _ := probeHalfBraid_literal_self_literal _
  braidW_no _ _ _ := by rw [MixedCrossing.literal, literal_adjoint]; exact probeHalfBraid_literal_literal_self _
  readerNew a t b d x := by
    rw [chargedCarrier_literal]
    dsimp only [MixedCrossing.literal]
    rw [literal_adjoint]
    by_cases hbd : b = d
    · subst hbd
      simp [literal_block, Matrix.one_apply, ite_smul]
    · simp [literal_block, hbd]
  mateV _ _ _ _ j l := by
    dsimp only [CodeFamily.Carrier.literal]
    rw [literal_block, literal_block]
    by_cases h : j = l
    · subst h
      simp
    · simp [h, Ne.symm h]
  mateW _ _ _ _ j l := by
    dsimp only [CodeFamily.Carrier.literal]
    rw [literal_block, literal_block]
    by_cases h : j = l
    · subst h
      simp
    · simp [h, Ne.symm h]
  cross_algebraic _ _ _ _ := SymPlGH.AlgEntries.one _ _
  mix_algebraic _ _ _ _ := SymPlGH.AlgEntries.one _ _
  passV_algebraic _ _ _ _ := SymPlGH.AlgEntries.one _ _
  passW_algebraic _ _ _ _ := SymPlGH.AlgEntries.one _ _

end SymPlGH.Evaluation.Odd.Record
