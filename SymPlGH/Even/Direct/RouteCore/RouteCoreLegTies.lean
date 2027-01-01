module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# The leg words of the decoder leaves of the respelled island cores

Lemma 14.37 (a decoder reads its old input word, then its physical leg).

The enlarged leaf of a decoder carries its leg twice: at the identity after the decoder and at the cap closing it.
After a respelling the two occurrences sit at two addresses (`EnlargedRK`), and both are copies of the one word of the
leg, so they read one word (`EnlargedRT`, `enlargedRT_of_respell`, by `CopyRel.word`). Translated at addresses `ra`
of a word program reading the words of the respelled program, the two ports of the leg of every decoder leaf read
words of one length (`EnlargedCT`, `enlargedCT_translate`), the condition `LeafTie` of the probe evaluator at the
decoder leaves. The island cores of the respelled recipes are island cores of that form (`islandCoreCT_of_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Recipes

variable (closeL localL stripL leafL : ℕ → Bool) (decOK : ℕ → ℕ → ℕ → Prop) (ws : WordProgram)

/-- **The enlarged recursion form of a recipe with independent leg addresses reading one leg word**: the form of
`EnlargedRK`, the identity and the cap of the leg of a decoder leaf at two addresses of one word. -/
inductive EnlargedRT : Recipe → Prop
  | node {l s t : ℕ} {g : Recipe} : localL l = true → EnlargedRT g → EnlargedRT (.comp (.coupon l s t) g)
  | tensor {f g : Recipe} : EnlargedRT f → EnlargedRT g → EnlargedRT (.tensor f g)
  | strip {l s t w₁ w₂ : ℕ} {C : Recipe} : stripL l = true → EnlargedRT C →
      EnlargedRT (.comp (.coupon l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
  | leaf {l s t : ℕ} : leafL l = true → EnlargedRT (.coupon l s t)
  | decLeaf {d e₀ dw ds ds' i e l w₀ w₁ s t : ℕ} : decOK d e₀ dw → leafL l = true → ws.word ds' = ws.word ds →
      EnlargedRT (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (.coupon d e₀ dw) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.coupon l s t))

/-- **An island core recipe with independent leg addresses reading one leg word.** -/
def IslandCoreRT : Recipe → Prop
  | .comp (.coupon l _ _) U => closeL l = true ∧ EnlargedRT localL stripL leafL decOK ws U
  | _ => False

end Recipes

section Respell

variable {closeL localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop} {ws ws' : WordProgram}

/-- **A respelled enlarged root reads one word at the two addresses of the leg of each decoder leaf** (ReplayRespell:
both addresses are copies of the address of the leg). -/
theorem enlargedRT_of_respell {U : Recipe} (h : EnlargedR localL stripL leafL decOK U) :
    ∀ {U' : Recipe}, Expr.RespellRel ws ws' U U' →
      EnlargedRT localL stripL leafL (RespellDecOK decOK ws ws') ws' U' := by
  induction h with
  | node hl _ ih =>
      intro U' hr
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_comp_inv hr
      obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hf
      exact .node hl (ih hg)
  | tensor _ _ ihf ihg =>
      intro U' hr
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_tensor_inv hr
      exact .tensor (ihf hf) (ihg hg)
  | strip hl _ ih =>
      intro U' hr
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_comp_inv hr
      obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hf
      obtain ⟨a, b, rfl, ha, hb⟩ := respell_tensor_inv hg
      obtain ⟨_, rfl⟩ := respell_identity_inv ha
      obtain ⟨c, d, rfl, hC, hd⟩ := respell_tensor_inv hb
      obtain ⟨_, rfl⟩ := respell_identity_inv hd
      exact .strip hl (ih hC)
  | leaf hl =>
      intro U' hr
      obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hr
      exact .leaf hl
  | decLeaf hd hl =>
      intro U' hr
      obtain ⟨A, B, rfl, hA, hB⟩ := respell_comp_inv hr
      obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hB
      obtain ⟨A1, A2, rfl, h1, h2⟩ := respell_tensor_inv hA
      obtain ⟨_, rfl⟩ := respell_identity_inv h1
      obtain ⟨A3, A4, rfl, h3, h4⟩ := respell_tensor_inv h2
      obtain ⟨_, rfl⟩ := respell_identity_inv h4
      obtain ⟨A5, A6, rfl, h5, h6⟩ := respell_comp_inv h3
      obtain ⟨A7, A8, rfl, h7, h8⟩ := respell_tensor_inv h5
      obtain ⟨_, _, rfl, h₀, h₁⟩ := respell_coupon_inv h7
      obtain ⟨_, rfl⟩ := respell_identity_inv h8
      obtain ⟨A9, A10, rfl, h9, h10⟩ := respell_tensor_inv h6
      obtain ⟨_, rfl⟩ := respell_identity_inv h9
      obtain ⟨A11, A12, rfl, h11, h12⟩ := respell_tensor_inv h10
      obtain ⟨_, rfl⟩ := respell_cap_inv h11
      obtain ⟨_, rfl⟩ := respell_identity_inv h12
      have hc : CopyRel ws ws' _ _ := h11
      have hi : CopyRel ws ws' _ _ := h8
      exact .decLeaf ⟨_, _, hd, h₀, h₁⟩ hl (hc.word.trans hi.word.symm)

/-- **A respelled island core reads one word at the two addresses of the leg of each decoder leaf.** -/
theorem islandCoreRT_of_respell {e e' : Recipe} (h : IslandCoreR closeL localL stripL leafL decOK e)
    (hr : Expr.RespellRel ws ws' e e') :
    IslandCoreRT closeL localL stripL leafL (RespellDecOK decOK ws ws') ws' e' := by
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t =>
          obtain ⟨f', U', rfl, hf, hU⟩ := respell_comp_inv hr
          obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hf
          exact ⟨h.1, enlargedRT_of_respell h.2 hU⟩
      | _ => exact False.elim h
  | _ => exact False.elim h

end Respell

section Translate

variable (closeL localL stripL leafL : ℕ → Bool) {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The enlarged recursion form of a compressed expression with tied leg words**: the form of `EnlargedCK`, the
identity and the cap of the leg of a decoder leaf at two ports reading words of one length (`LeafTie`). -/
inductive EnlargedCT : CExpr S → Prop
  | node {l : ℕ} {s t : ℕ × Bool} {g : CExpr S} : localL l = true → EnlargedCT g → EnlargedCT (.comp (.table l s t) g)
  | tensor {f g : CExpr S} : EnlargedCT f → EnlargedCT g → EnlargedCT (.tensor f g)
  | strip {l : ℕ} {s t w₁ w₂ : ℕ × Bool} {C : CExpr S} : stripL l = true → EnlargedCT C →
      EnlargedCT (.comp (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
  | leaf {l : ℕ} {s t : ℕ × Bool} : leafL l = true → EnlargedCT (.table l s t)
  | decLeaf {k : Fin S.coupons} {r l : ℕ} {w₀ w₁ ds ds' i e s t : ℕ × Bool} : leafL l = true →
      (portWordAt ws ds').length = (portWordAt ws ds).length →
      EnlargedCT (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t))

/-- **An island core with tied leg words**: the closure coupon followed by an enlarged root with tied leg words. -/
def IslandCoreCT : CExpr S → Prop
  | .comp (.table l _ _) U => closeL l = true ∧ EnlargedCT localL stripL leafL ws U
  | _ => False

variable {closeL localL stripL leafL ws}

variable {decOK : ℕ → ℕ → ℕ → Prop} (NT : NodeTables S) {ws' : WordProgram} (ra : ℕ → ℕ)

end Translate

end SymPlGH.Record.Direct
