module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Even.Direct.Compile.CompileNodeExpr

/-!
# The enlarged recursion form of an island core

Lemma 14.37 (at a node `t = (t_1 ... t_k) Λ` of kind F, the enlarged map is
`Λ` applied inside the two rails, with one coevaluation `1 → A_i A_iᵛ` inserted between successive child ports, the
enlarged children applied in order and an identity child for every bounded bare line. At a word
subdivision the enlarged map is the one-letter strip step
with the child replaced by its enlargement; at the root of the tree it is `u`; the completed island coefficient is
`d_Q^(-1/2) u Λ_N`), with Lemma 14.22 (the owner `J_M` fed by the vacuum `ω_N`).

The core `J` of an island owner `J ∘ (ω ⊗ 1)` is written in the enlarged recursion form of Lemma 14.37, every bounded
piece a table coupon of list `1` named by its kind:

* a closure coupon (`closeL`): the chart of the current of the vacuum bent to the dual letter, `Λ_N : [N] → Aᵛ A`;
* a local coupon (`localL`): the local map of a node of kind F inside the two rails, with the coevaluations between
  successive child ports;
* a strip coupon (`stripL`): the enlarged gate of a word subdivision on its word, followed by the identities of the two
  outer words around the enlarged child;
* a leaf coupon (`leafL`): an enlarged leaf disk, or the enlarged identity of a bounded bare line.

A decoder ending a branch of the island tree is an occurrence with its own list (Lemma 14.34, kind F). Its enlarged leaf
disk `(ev ⊗ I)(I ⊗ r_Z)(I ⊗ δ ⊗ I)` is the decoder step (the decoder state on `Z [A]`, its leg capped) between the two
rails, followed by a leaf coupon carrying the passage of the rail and the evaluation.

`EnlargedR` is the form of the recipe, `EnlargedC` the form of its compressed expression; the decoder of an enlarged
leaf of a recipe satisfies `decOK` (a decoder label at its words). The coupons of an island core start no strand read by
a variable of the text: their outputs on the physical rails are not reader-line letters
(Lemmas 14.36 and 14.37), so they have no
fresh flags in the node tables. A decoder is read at its outputs but the last, beside the identity of its leg, which
passes the rail letter (`decoderExpr`, Lemma 14.37). A recipe in the form translates to an expression in the form when
its decoders translate to that form (`enlargedC_translate`, `islandCoreC_translate`), and an island core is a node
of the probe evaluator's form (`probeForm_of_islandCoreC`) for the tests read off the labels (`isLocalC`, `isStripC`,
`isLeafC`). The leaf test asks of an enlarged leaf that its cap close the port beside its decoder, as the enlarged form
does, so the words of the enlarged leaves at the words of a leaf coupon are bounded by the outputs of the decoders.
`isIslandC` recognises the cores by the label of their closure.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr NodeTables couponExpr translateRecipeAt WordProgram decoderExpr couponExpr_of_none
  freshReadOf_eq_none)

section Form

variable {n : ℕ} {S : CouponSignature n} (closeL localL stripL leafL : ℕ → Bool) (decOK : ℕ → ℕ → ℕ → Prop)

/-- **The enlarged recursion form of the tree of an island core** in the compressed expression (Lemma 14.37): a local
coupon followed by a node, a tensor product of nodes, a strip coupon followed by the identities of the outer words
around a node, a leaf coupon, and the enlarged leaf of a decoder: the decoder step between the two rails, followed by a
leaf coupon. The decoder is read at its outputs but the last, beside the identity of its leg (`decoderExpr`,
Lemma 14.37); the identity and the cap of the leg sit at two ports. -/
inductive EnlargedC : CExpr S → Prop
  | node {l : ℕ} {s t : ℕ × Bool} {g : CExpr S} : localL l = true → EnlargedC g → EnlargedC (.comp (.table l s t) g)
  | tensor {f g : CExpr S} : EnlargedC f → EnlargedC g → EnlargedC (.tensor f g)
  | strip {l : ℕ} {s t w₁ w₂ : ℕ × Bool} {C : CExpr S} : stripL l = true → EnlargedC C →
      EnlargedC (.comp (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
  | leaf {l : ℕ} {s t : ℕ × Bool} : leafL l = true → EnlargedC (.table l s t)
  | decLeaf {k : Fin S.coupons} {r l : ℕ} {w₀ w₁ ds ds' i e s t : ℕ × Bool} : leafL l = true →
      EnlargedC (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t))

/-- **An island core** (Lemma 14.37): the closure coupon followed by the enlarged root. -/
def IslandCoreC : CExpr S → Prop
  | .comp (.table l _ _) U => closeL l = true ∧ EnlargedC localL stripL leafL U
  | _ => False

/-- **The island test**: a composite whose first arm is a closure coupon. -/
def isIslandC : CExpr S → Bool
  | .comp (.table l _ _) _ => closeL l
  | _ => false

/-- The local test of the probe evaluator: a closure or local coupon. -/
def isLocalC : CExpr S → Bool
  | .table l _ _ => closeL l || localL l
  | _ => false

/-- The strip test of the probe evaluator: a strip coupon followed by the identities of the outer words around a
node. -/
def isStripC : CExpr S → Bool
  | .comp (.table l _ _) (.tensor (.identity _) (.tensor _ (.identity _))) => stripL l
  | _ => false

/-- The leaf test of the probe evaluator: a leaf coupon, or the enlarged leaf of a decoder (read at its outputs but the
last, beside the identity of its leg), whose cap closes the leg beside the decoder; the identity after the decoder and
the cap may sit at two ports. -/
def isLeafC : CExpr S → Bool
  | .table l _ _ => leafL l
  | .comp (.tensor (.identity _) (.tensor (.comp (.tensor (.comp (.select _) (.comp (.occ _)
      (.tensor (.select _) (.identity _)))) (.identity _)) (.tensor (.identity _) (.tensor (.cap _) (.identity _))))
      (.identity _))) (.table l _ _) =>
      leafL l
  | _ => false

/-- **The enlarged recursion form of an island recipe** (Lemma 14.37), the form written for the tree of an island core:
a local coupon followed by a node, a tensor product of nodes, a strip coupon followed by the identities of the outer
words around a node, a leaf coupon, and the enlarged leaf of a decoder (`decOK` at its label and words): the decoder
step between the two rails, followed by a leaf coupon. -/
inductive EnlargedR : SymPlGH.Record.Direct.Expr → Prop
  | node {l s t : ℕ} {g : SymPlGH.Record.Direct.Expr} : localL l = true → EnlargedR g →
      EnlargedR (.comp (.coupon l s t) g)
  | tensor {f g : SymPlGH.Record.Direct.Expr} : EnlargedR f → EnlargedR g → EnlargedR (.tensor f g)
  | strip {l s t w₁ w₂ : ℕ} {C : SymPlGH.Record.Direct.Expr} : stripL l = true → EnlargedR C →
      EnlargedR (.comp (.coupon l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
  | leaf {l s t : ℕ} : leafL l = true → EnlargedR (.coupon l s t)
  | decLeaf {d e₀ dw ds i e l w₀ w₁ s t : ℕ} : decOK d e₀ dw → leafL l = true →
      EnlargedR (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (.coupon d e₀ dw) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds) (.identity e)))) (.identity w₁))) (.coupon l s t))

/-- **An island core recipe** (Lemma 14.37): the closure coupon followed by the enlarged root. -/
def IslandCoreR : SymPlGH.Record.Direct.Expr → Prop
  | .comp (.coupon l _ _) U => closeL l = true ∧ EnlargedR localL stripL leafL decOK U
  | _ => False

variable {closeL localL stripL leafL decOK}

end Form

section Probe

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}

/-- **The tree of an island core is in the probe evaluator's form**, when no strip label is a closure or local label. -/
theorem probeForm_of_enlargedC (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    {c : CExpr S} (h : EnlargedC localL stripL leafL c) :
    ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) c := by
  induction h with
  | node hl _ ih =>
      unfold ProbeForm
      simp only [isLocalC, hl, Bool.or_true, ↓reduceIte]
      exact ih
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | strip hl _ ih =>
      obtain ⟨h1, h2⟩ := hdisj _ hl
      unfold ProbeForm
      simp only [isLocalC, h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, isStripC, hl]
      exact ih
  | leaf hl =>
      unfold ProbeForm
      exact hl
  | decLeaf hl =>
      unfold ProbeForm
      simp only [isLocalC, isLeafC, decoderExpr, Bool.false_eq_true, ↓reduceIte]
      exact hl

/-- **An island core is in the probe evaluator's form**, the closure being a local map of the evaluator. -/
theorem probeForm_of_islandCoreC (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    {c : CExpr S} (h : IslandCoreC closeL localL stripL leafL c) :
    ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) c := by
  cases c with
  | comp f U =>
      cases f with
      | table l s t =>
          obtain ⟨hl, hU⟩ := h
          unfold ProbeForm
          simp only [isLocalC, hl, Bool.true_or, ↓reduceIte]
          exact probeForm_of_enlargedC hdisj hU
      | _ => simp [IslandCoreC] at h
  | _ => simp [IslandCoreC] at h

end Probe

end SymPlGH.Evaluation.Odd.Record
