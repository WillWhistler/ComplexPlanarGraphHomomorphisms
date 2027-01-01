module

public import SymPlGH.Evaluation.Odd.Record.CompReaderAssembly
public import SymPlGH.Evaluation.Odd.Record.Notation
/-!
# The action square of an action at the reference pin (Lemma 15.17)

Lemma 15.17 (the action is natural for the code passages by the action squares and the
braid relation), Lemma 15.17 (the crossings with the old codes are the old passage and its inverse),
Lemma 15.17, Section 15 (the point flips).

The passage of a code through an opened word passes its pins first and then its letters (`familyCable_eq`). A passage
has a **literal row** at a point `p` when its blocks carry the output `p` literally (`LiteralRow`): the crossings into
an outer code at a point carrying the point flips (`literalRow_of_pointFlips`), the inverse passages of the outer codes
through a new code crossed literally at their reference points (`literalRow_adjoint_of_flip`), and successive passages
of such (`literalRow_successive`). When the pins are passed with a literal row at the reference pin, an action placed at
the reference pin satisfies the action square for a code as soon as the action of the word does for the passage of the
code through the letters of the word (`pinAct_square`). So the action square of `CompJInputs` for an action at the
reference pin reduces to the squares of the action of the word for the passages of the codes through its letters
(`hAct_pinAct`): the old carriers of the letters for an outer code, the word cable for a new code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {A V U : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **A passage with a literal row at a point**: it carries the output `p` literally. -/
def LiteralRow (C : Matrix (A × U) (U × A) ℂ) (p : A) : Prop :=
  ∀ k h a, C (p, k) (h, a) = if k = h ∧ a = p then 1 else 0

/-- **Successive passages with literal rows have the literal row at the pair of points.** -/
theorem literalRow_successive {B : Type} [Fintype B] [DecidableEq B] {C₁ : Matrix (A × U) (U × A) ℂ}
    {C₂ : Matrix (B × U) (U × B) ℂ} {p₁ : A} {p₂ : B} (h₁ : LiteralRow C₁ p₁) (h₂ : LiteralRow C₂ p₂) :
    LiteralRow (successiveCarrierPassage C₁ C₂) (p₁, p₂) := by
  intro k h a
  obtain ⟨a₁, a₂⟩ := a
  rw [successiveCarrierPassage_apply]
  have e : ∀ m, C₁ (p₁, m) (h, a₁) * C₂ (p₂, k) (m, a₂) =
      (if m = h ∧ a₁ = p₁ then 1 else 0) * (if k = m ∧ a₂ = p₂ then 1 else 0) := fun m => by
    rw [h₁ m h a₁, h₂ k m a₂]
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_eq_single h]
  · by_cases hk : k = h <;> by_cases e₁ : a₁ = p₁ <;> by_cases e₂ : a₂ = p₂ <;> simp [hk, e₁, e₂]
  · intro m _ hm
    have : ¬ (m = h ∧ a₁ = p₁) := fun e => hm e.1
    rw [ite_eq_right_iff.mpr fun h' => absurd h' this, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- **The inverse of a passage crossed literally at a point has the literal row at that point.** -/
theorem literalRow_adjoint_of_flip {K : Type} [Fintype K] [DecidableEq K] {C : Matrix (K × A) (A × K) ℂ} {r : A}
    (hflip : ∀ x, passageBlock C x r = if x = r then 1 else 0) : LiteralRow Cᴴ r := by
  intro k h a
  change star (C (h, a) (r, k)) = _
  have e := congrFun (congrFun (hflip a) h) k
  change C (h, a) (r, k) = _ at e
  rw [e]
  by_cases ha : a = r <;> by_cases hk : k = h
  · subst ha; subst hk; simp
  · simp [ha, hk, Ne.symm hk]
  · simp [ha, hk]
  · simp [ha, hk]

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

end Generic

section Opened

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Cable

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt) (J : τ)

/-- **The passage of a code of the opened family through the pins of an opened word**: of an outer code its passage
through the lines of the two outer codes, of a new code the inverses of the passages of the outer codes through it. -/
def familyPin : ∀ t : Bool ⊕ τ, Matrix (oneSlotPt S × ((openedNewCodes Dt L).family.code t).H)
    (((openedNewCodes Dt L).family.code t).H × oneSlotPt S) ℂ
  | Sum.inl o => (pinCarrier S).pass o
  | Sum.inr t => successiveCarrierPassage (oldMix S (Dt t).code (Dt t).word (Dt t).emb false)ᴴ
      (oldMix S (Dt t).code (Dt t).word (Dt t).emb true)ᴴ

/-- **The passage of a code of the opened family through the letters of a word**: of an outer code the old carrier
of the letters, of a new code its word cable. -/
def familyWordCable (w : List (Fin (Charged.dLetters period))) : ∀ t : Bool ⊕ τ,
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w × ((openedNewCodes Dt L).family.code t).H)
      (((openedNewCodes Dt L).family.code t).H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ
  | Sum.inl o => (oldWordCarrier S w).pass o
  | Sum.inr t => (Dt t).wordCable w

/-- **The passage through an opened word passes the pins and then the letters.** -/
theorem familyCable_eq : ∀ t : Bool ⊕ τ, familyCable Dt L J t =
    successiveCarrierPassage (familyPin Dt L t) (familyWordCable Dt L (Dt J).word t)
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

variable {Dt} {L}

end Cable

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {r : ∀ s, S.outer.X s}

end Opened

end SymPlGH.Evaluation.Odd.Record
