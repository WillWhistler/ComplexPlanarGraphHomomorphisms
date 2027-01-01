module

public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# Conditions at the nodes on the offsets below the root

Lemma 14.37: the walk of a text reads the oracle at the offsets of its word
nodes, all below the number of word nodes of the text. A condition on these offsets holds at every node together with
any condition at every node (`NodesFit.and_iv`, `NodesFitB.and_iv`), a conjunction gives its first condition
(`NodesFit.fst`), and a condition at every word node gives any condition it implies at the offsets below the root
(`WordNodesFit.imp_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Intervals

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)
  (isIslandC : CExpr S → Bool)

/-- **A condition at every node holds together with a condition on the offsets of the word nodes below each node**,
when that condition holds below the root. -/
theorem NodesFit.and_iv (Pk : ℕ → Prop) {Q : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q s y off ρ →
      (∀ k, off ≤ k → k < off + nWord s → Pk k) →
      NodesFit outP (fun s y off ρ => Q s y off ρ ∧ ∀ k, off ≤ k → k < off + nWord s → Pk k) s y off ρ
  | .comp f g, y, off, ρ, h, hP =>
      ⟨⟨h.1, hP⟩, NodesFit.and_iv Pk f _ off ρ h.2.1 (fun k h1 h2 => hP k h1 (by simp only [nWord]; omega)),
        NodesFit.and_iv Pk g _ (off + nWord f) ρ h.2.2
          (fun k h1 h2 => hP k (by omega) (by simp only [nWord]; omega))⟩
  | .tensor f g, y, off, ρ, h, hP =>
      ⟨⟨h.1, hP⟩, NodesFit.and_iv Pk f _ off _ h.2.1 (fun k h1 h2 => hP k h1 (by simp only [nWord]; omega)),
        NodesFit.and_iv Pk g _ (off + nWord f) ρ h.2.2
          (fun k h1 h2 => hP k (by omega) (by simp only [nWord]; omega))⟩
  | .table _ _ _, _, _, _, h, hP => ⟨h, hP⟩
  | .identity _, _, _, _, h, hP => ⟨h, hP⟩
  | .cup _, _, _, _, h, hP => ⟨h, hP⟩
  | .cap _, _, _, _, h, hP => ⟨h, hP⟩
  | .occ _, _, _, _, h, hP => ⟨h, hP⟩
  | .read _, _, _, _, h, hP => ⟨h, hP⟩
  | .select _, _, _, _, h, hP => ⟨h, hP⟩

/-- **A conjunction of conditions at every node gives its first condition at every node.** -/
theorem NodesFit.fst {Q R : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      NodesFit outP (fun s y off ρ => Q s y off ρ ∧ R s y off ρ) s y off ρ → NodesFit outP Q s y off ρ
  | .comp f g, _, _, _, h => ⟨h.1.1, NodesFit.fst f _ _ _ h.2.1, NodesFit.fst g _ _ _ h.2.2⟩
  | .tensor f g, _, _, _, h => ⟨h.1.1, NodesFit.fst f _ _ _ h.2.1, NodesFit.fst g _ _ _ h.2.2⟩
  | .table _ _ _, _, _, _, h => h.1
  | .identity _, _, _, _, h => h.1
  | .cup _, _, _, _, h => h.1
  | .cap _, _, _, _, h => h.1
  | .occ _, _, _, _, h => h.1
  | .read _, _, _, _, h => h.1
  | .select _, _, _, _, h => h.1

/-- **Conditions outside and inside the island cores hold together with a condition on the offsets of the word nodes
below each node**, when that condition holds below the root. -/
theorem NodesFitB.and_iv (Pk : ℕ → Prop) {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFitB outP isIslandC Q Q' s y off ρ →
      (∀ k, off ≤ k → k < off + nWord s → Pk k) →
      NodesFitB outP isIslandC (fun s y off ρ => Q s y off ρ ∧ ∀ k, off ≤ k → k < off + nWord s → Pk k)
        (fun s y off ρ => Q' s y off ρ ∧ ∀ k, off ≤ k → k < off + nWord s → Pk k) s y off ρ
  | .comp f g, y, off, ρ, h, hP =>
      ⟨⟨h.1, hP⟩, fun hi => NodesFit.and_iv outP Pk (.comp f g) y off ρ (h.2.1 hi) hP, fun hi =>
        ⟨NodesFitB.and_iv Pk f _ off ρ (h.2.2 hi).1 (fun k h1 h2 => hP k h1 (by simp only [nWord]; omega)),
          NodesFitB.and_iv Pk g _ (off + nWord f) ρ (h.2.2 hi).2
            (fun k h1 h2 => hP k (by omega) (by simp only [nWord]; omega))⟩⟩
  | .tensor f g, y, off, ρ, h, hP =>
      ⟨⟨h.1, hP⟩, NodesFitB.and_iv Pk f _ off _ h.2.1 (fun k h1 h2 => hP k h1 (by simp only [nWord]; omega)),
        NodesFitB.and_iv Pk g _ (off + nWord f) ρ h.2.2
          (fun k h1 h2 => hP k (by omega) (by simp only [nWord]; omega))⟩
  | .table _ _ _, _, _, _, h, hP => ⟨h, hP⟩
  | .identity _, _, _, _, h, hP => ⟨h, hP⟩
  | .cup _, _, _, _, h, hP => ⟨h, hP⟩
  | .cap _, _, _, _, h, hP => ⟨h, hP⟩
  | .occ _, _, _, _, h, hP => ⟨h, hP⟩
  | .read _, _, _, _, h, hP => ⟨h, hP⟩
  | .select _, _, _, _, h, hP => ⟨h, hP⟩

end Intervals

section WordIntervals

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A condition at every word node gives a second one at every word node** when the first implies the second at
the offsets below the root. -/
theorem WordNodesFit.imp_lt {Q Q' : H → CExpr R₀.signature → ℕ → Prop} :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ),
      (∀ ρ' J k, off ≤ k → k < off + nWord c → Q ρ' J k → Q' ρ' J k) →
      WordNodesFit T X ws Q ρ c off → WordNodesFit T X ws Q' ρ c off
  | ρ, .comp f g, off, h, hw =>
      ⟨WordNodesFit.imp_lt ρ f off (fun ρ' J k h1 h2 => h ρ' J k h1 (by simp only [nWord]; omega)) hw.1,
        WordNodesFit.imp_lt ρ g (off + nWord f)
          (fun ρ' J k h1 h2 => h ρ' J k (by omega) (by simp only [nWord]; omega)) hw.2⟩
  | ρ, .tensor f g, off, h, hw =>
      ⟨WordNodesFit.imp_lt _ f off (fun ρ' J k h1 h2 => h ρ' J k h1 (by simp only [nWord]; omega)) hw.1,
        WordNodesFit.imp_lt ρ g (off + nWord f)
          (fun ρ' J k h1 h2 => h ρ' J k (by omega) (by simp only [nWord]; omega)) hw.2⟩
  | ρ, .table _ _ _, off, h, hw => h ρ _ off le_rfl (by simp [nWord]) hw
  | ρ, .identity _, off, h, hw => h ρ _ off le_rfl (by simp [nWord]) hw
  | ρ, .cup _, off, h, hw => h ρ _ off le_rfl (by simp [nWord]) hw
  | ρ, .cap _, off, h, hw => h ρ _ off le_rfl (by simp [nWord]) hw
  | _, .occ _, _, _, _ => trivial
  | _, .read _, _, _, _ => trivial
  | _, .select _, _, _, _ => trivial

end WordIntervals

end SymPlGH.Record.Direct
