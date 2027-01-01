module

public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14PlusLightNodeSimCases

/-!
# The step of the induction at every node, from its cases (proof of Lemma 14.36, with Lemma 14.43)

The step of the induction with the facts of the earlier discs (`NodeSimStepCI'`) holds at every node of the family with
seams when it holds at the maps of rotated forms, the detached trees, the cups placed in fronts and the rotations, and
the step without the facts holds at every other node (`nodeSimStepCI'_of_cases`); at the other nodes it holds under the
hypotheses of the nodes without maps of rotated forms (`lightSteps_of_lightHyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-- **A node of the light kinds**: no map of a rotated form, no detached tree, no cup placed in a front and no
rotation. -/
def ENode.IsLight (e : ENode) : Prop :=
  (∀ tR tL j k, e ≠ .rotMap tR tL j k) ∧ (∀ t w, e ≠ .detached t w) ∧ (∀ p a n, e ≠ .placeCup p a n) ∧
    ∀ a k, e ≠ .rotate a k

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}
  (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (A : Set (PlusVarKey → Option (Fin d)))
  (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (cands : Bool → List Letter) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ)

/-- **The step with the facts of the earlier discs at a node, from its cases.** -/
theorem nodeSimStepCI'_of_cases (e : ENode)
    (hlight : e.IsLight → NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i e)
    (hrot : ∀ tR tL j k, e = .rotMap tR tL j k → NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e)
    (hdet : ∀ t w, e = .detached t w → NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e)
    (hpc : ∀ p a n, e = .placeCup p a n → NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e)
    (hrt : ∀ a k, e = .rotate a k → NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e) :
    NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e := by
  by_cases h1 : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, h⟩ := h1; exact hrot tR tL j k h
  by_cases h2 : ∃ t w, e = .detached t w
  · obtain ⟨t, w, h⟩ := h2; exact hdet t w h
  by_cases h3 : ∃ p a n, e = .placeCup p a n
  · obtain ⟨p, a, n, h⟩ := h3; exact hpc p a n h
  by_cases h4 : ∃ a k, e = .rotate a k
  · obtain ⟨a, k, h⟩ := h4; exact hrt a k h
  push Not at h1 h2 h3 h4
  exact NodeSimStepC'.toCI Cat K ws (hlight ⟨h1, h2, h3, h4⟩)

/-- **The step without the facts at every node of the light kinds**, under the hypotheses of the nodes without maps
of rotated forms. -/
theorem lightSteps_of_lightHyps (h : LightHyps Cat ws Dt X A) :
    ∀ e : ENode, e.NodesBelow ws.length → e.IsLight → NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i e
  | .fixed t s g, _, _ => nodeSimStepC_fixed Cat K ws Dt X A legT legD legs G _ rotT rotD i h t s g
  | .fixedMap t s g, _, _ => nodeSimStepC_fixedMap Cat K ws Dt X A legT legD legs G _ rotT rotD i h t s g
  | .cup _, hb, _ => nodeSimStepC_cup Cat K ws Dt X A legT legD legs G _ rotT rotD i h hb
  | .ident _, hb, _ => nodeSimStepC_ident Cat K ws Dt X A legT legD legs G _ rotT rotD i h hb
  | .juxt a b, _, _ => nodeSimStepC_juxt Cat K ws Dt X A legT legD legs G _ rotT rotD i h a b
  | .mtensor a b, _, _ => nodeSimStepC_mtensor Cat K ws Dt X A legT legD legs G _ rotT rotD i h a b
  | .close a n p, _, _ => nodeSimStepC_close Cat K ws Dt X A legT legD legs G _ rotT rotD i h a n p
  | .apply m a, _, _ => nodeSimStepC_apply Cat K ws Dt X A legT legD legs G _ rotT rotD i h m a
  | .mcomp a b, _, _ => nodeSimStepC_mcomp Cat K ws Dt X A legT legD legs G _ rotT rotD i h a b
  | .scalar c a, _, _ => nodeSimStepC_scalar Cat K ws Dt X A legT legD legs G _ rotT rotD i c a
  | .bend a n, _, _ => nodeSimStepC_bend Cat K ws Dt X A legT legD legs G _ rotT rotD i h a n
  | .transport p w inv, _, _ => nodeSimStepC_transport Cat K ws Dt X A legT legD legs G _ rotT rotD i p w inv
  | .rotMap tR tL j k, _, hl => absurd rfl (hl.1 tR tL j k)
  | .detached t w, _, hl => absurd rfl (hl.2.1 t w)
  | .placeCup p a n, _, hl => absurd rfl (hl.2.2.1 p a n)
  | .rotate a k, _, hl => absurd rfl (hl.2.2.2 a k)

end SymPlGH.Paper.Section14Record
