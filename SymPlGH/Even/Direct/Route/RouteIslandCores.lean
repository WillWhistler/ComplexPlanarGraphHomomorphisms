module

public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Even.Direct.Route.RouteIslandDecoders
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Replay.ReplayRespell

/-!
# The island cores of the recipes of the route

Lemma 14.37 (the island cores, ending at the root of the tree and retaining every coordinate in both physical rails),
Lemma 14.34, and Lemma 14.13 (a decoder reads its old input word, then its physical leg).

A recipe passes the island test when it is a composite whose first node is a closure coupon (`isIslandR`), the recipe
form of the island test of the compressed expressions (`isIslandC`). A property holds at the islands of a recipe when
every subrecipe passing the island test has it (`Expr.IslandsR`). A recipe without closure coupons has no island
(`Expr.islandsR_of_noCloseCoupon`). An enlarged root has no closure coupon when its local, strip and leaf labels and
the labels of its decoders are no closure labels (`noCloseCoupon_of_enlargedR`), so the recipe of an island owner, a
recipe without closure coupons followed by an island core, has its islands where the core has the property
(`Expr.islandsR_owner`). The decoders of an enlarged root of a compressed expression read their legs on summed letters
when the identity of the leg of every decoder leaf is a word of summed letters (`EnlargedLegsC`).

The island cores of a translated recipe are the translations of its islands when the closure labels read no fresh
output (`islandsR_translate`): a coupon expression holds no island core (`not_island_couponExpr`), and a composite whose
first node translates to a table is a composite whose first node is a coupon of the same label. The translation of an
enlarged root, and of an island core, reads the legs of its decoders on summed letters when every admitted decoder
translates to a decoder whose leg is a word of summed letters (`enlargedLegsC_translate`,
`enlargedLegsC_islandCore_translate`). At the route the admitted decoders of the islands are such decoders, their legs
being words of rail letters (`RouteCoupons.islandDec_routeCore_summed`), since the types of the decoders end in the
letter of the strand of their shore (`routeDecoderTypes_rail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The islands of a recipe -/

section Islands

variable (closeL : ℕ → Bool)

/-- **The island test of a recipe** (Lemma 14.37): a composite whose first node is a closure coupon. -/
def isIslandR : Recipe → Bool
  | .comp (.coupon l _ _) _ => closeL l
  | _ => false

/-- **A property at the islands of a recipe**: every subrecipe passing the island test has it. -/
def Expr.IslandsR (P : Recipe → Prop) : Recipe → Prop
  | .comp f g => (isIslandR closeL (.comp f g) = true → P (.comp f g)) ∧ Expr.IslandsR P f ∧ Expr.IslandsR P g
  | .tensor f g => Expr.IslandsR P f ∧ Expr.IslandsR P g
  | _ => True

variable {closeL}

/-- A composite whose first node is no closure coupon fails the island test. -/
theorem isIslandR_comp_of_noCloseCoupon {f g : Recipe} (hf : NoCloseCoupon closeL f) :
    isIslandR closeL (.comp f g) = false := by
  cases f with
  | coupon l s t =>
      have h : closeL l = false := hf
      simp [isIslandR, h]
  | _ => simp [isIslandR]

/-- **A recipe without closure coupons has no island.** -/
theorem Expr.islandsR_of_noCloseCoupon {P : Recipe → Prop} :
    ∀ {r : Recipe}, NoCloseCoupon closeL r → Expr.IslandsR closeL P r
  | .comp _ _, h => ⟨fun hi => absurd hi (by rw [isIslandR_comp_of_noCloseCoupon h.1]; exact Bool.false_ne_true),
      Expr.islandsR_of_noCloseCoupon h.1, Expr.islandsR_of_noCloseCoupon h.2⟩
  | .tensor _ _, h => ⟨Expr.islandsR_of_noCloseCoupon h.1, Expr.islandsR_of_noCloseCoupon h.2⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

variable {localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop}

/-- **An enlarged root has no closure coupon** (Lemma 14.37) when its local, strip and leaf labels and the labels of its
decoders are no closure labels. -/
theorem noCloseCoupon_of_enlargedR (hloc : ∀ l, localL l = true → closeL l = false)
    (hstr : ∀ l, stripL l = true → closeL l = false) (hleaf : ∀ l, leafL l = true → closeL l = false)
    (hdec : ∀ d s t, decOK d s t → closeL d = false) {U : Recipe} (h : EnlargedR localL stripL leafL decOK U) :
    NoCloseCoupon closeL U := by
  induction h with
  | node hl _ ih => exact ⟨hloc _ hl, ih⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | strip hl _ ih => exact ⟨hstr _ hl, trivial, ih, trivial⟩
  | leaf hl => exact hleaf _ hl
  | decLeaf hd hl => exact ⟨⟨trivial, ⟨⟨hdec _ _ _ hd, trivial⟩, trivial, trivial, trivial⟩, trivial⟩, hleaf _ hl⟩

/-- **The recipe of an island owner has its islands at its island core** (Lemma 14.37): a recipe without closure
coupons followed by an island core, whose enlarged root has no closure coupon, has the property at its islands when
the core has it. -/
theorem Expr.islandsR_owner (hloc : ∀ l, localL l = true → closeL l = false)
    (hstr : ∀ l, stripL l = true → closeL l = false) (hleaf : ∀ l, leafL l = true → closeL l = false)
    (hdec : ∀ d s t, decOK d s t → closeL d = false) {P : Recipe → Prop} {V e : Recipe} (hV : NoCloseCoupon closeL V)
    (hc : IslandCoreR closeL localL stripL leafL decOK e) (hP : P e) : Expr.IslandsR closeL P (.comp V e) := by
  refine ⟨fun hi => absurd hi (by rw [isIslandR_comp_of_noCloseCoupon hV]; exact Bool.false_ne_true),
    Expr.islandsR_of_noCloseCoupon hV, ?_⟩
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t =>
          exact ⟨fun _ => hP, trivial,
            Expr.islandsR_of_noCloseCoupon (noCloseCoupon_of_enlargedR hloc hstr hleaf hdec hc.2)⟩
      | _ => exact False.elim hc
  | _ => exact False.elim hc

end Islands

/-! ## The legs of the decoders of an enlarged root -/

section Legs

variable {n : ℕ} {S : CouponSignature n} (sm : Fin n → Bool) (lo : Letter → Fin n) (ws : WordProgram)

/-- **The decoders of an enlarged root read their legs on summed letters** (Lemma 14.37: every coordinate in both
physical rails is retained): at every decoder leaf, the identity of its leg is a word of summed letters. -/
def EnlargedLegsC : CExpr S → Prop
  | .comp (.tensor (.identity _) (.tensor (.comp (.tensor (.comp (.select _) (.comp (.occ _) (.tensor (.select _)
      (.identity q)))) (.identity _)) _) (.identity _))) _ => ∀ a ∈ portWordAt ws q, sm (lo a) = true
  | .comp _ g => EnlargedLegsC g
  | .tensor f g => EnlargedLegsC f ∧ EnlargedLegsC g
  | _ => True

end Legs

/-! ## The island cores with independent leg addresses -/

section Relaxed

variable (closeL localL stripL leafL : ℕ → Bool) (decOK : ℕ → ℕ → ℕ → Prop)

/-- **The enlarged recursion form of a recipe with independent leg addresses** (Lemma 14.37): the form of `EnlargedR`,
the identity and the cap of the leg of a decoder leaf at two addresses. -/
inductive EnlargedRK : Recipe → Prop
  | node {l s t : ℕ} {g : Recipe} : localL l = true → EnlargedRK g → EnlargedRK (.comp (.coupon l s t) g)
  | tensor {f g : Recipe} : EnlargedRK f → EnlargedRK g → EnlargedRK (.tensor f g)
  | strip {l s t w₁ w₂ : ℕ} {C : Recipe} : stripL l = true → EnlargedRK C →
      EnlargedRK (.comp (.coupon l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
  | leaf {l s t : ℕ} : leafL l = true → EnlargedRK (.coupon l s t)
  | decLeaf {d e₀ dw ds ds' i e l w₀ w₁ s t : ℕ} : decOK d e₀ dw → leafL l = true →
      EnlargedRK (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (.coupon d e₀ dw) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.coupon l s t))

/-- **An island core recipe with independent leg addresses**: the closure coupon followed by an enlarged root. -/
def IslandCoreRK : Recipe → Prop
  | .comp (.coupon l _ _) U => closeL l = true ∧ EnlargedRK localL stripL leafL decOK U
  | _ => False

variable {closeL localL stripL leafL decOK}

end Relaxed

section RelaxedC

variable (closeL localL stripL leafL : ℕ → Bool) {n : ℕ} {S : CouponSignature n}

/-- **The enlarged recursion form of a compressed expression with independent leg addresses** (Lemma 14.37): the form
of `EnlargedC`, the identity and the cap of the leg of a decoder leaf at two ports. -/
inductive EnlargedCK : CExpr S → Prop
  | node {l : ℕ} {s t : ℕ × Bool} {g : CExpr S} : localL l = true → EnlargedCK g → EnlargedCK (.comp (.table l s t) g)
  | tensor {f g : CExpr S} : EnlargedCK f → EnlargedCK g → EnlargedCK (.tensor f g)
  | strip {l : ℕ} {s t w₁ w₂ : ℕ × Bool} {C : CExpr S} : stripL l = true → EnlargedCK C →
      EnlargedCK (.comp (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
  | leaf {l : ℕ} {s t : ℕ × Bool} : leafL l = true → EnlargedCK (.table l s t)
  | decLeaf {k : Fin S.coupons} {r l : ℕ} {w₀ w₁ ds ds' i e s t : ℕ × Bool} : leafL l = true →
      EnlargedCK (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t))

/-- **An island core with independent leg addresses**: the closure coupon followed by an enlarged root. -/
def IslandCoreCK : CExpr S → Prop
  | .comp (.table l _ _) U => closeL l = true ∧ EnlargedCK localL stripL leafL U
  | _ => False

variable {closeL localL stripL leafL}

/-- An enlarged compiled expression is enlarged with independent leg addresses. -/
theorem enlargedCK_of_enlargedC {U : CExpr S} (h : EnlargedC localL stripL leafL U) :
    EnlargedCK localL stripL leafL U := by
  induction h with
  | node hl _ ih => exact .node hl ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hl _ ih => exact .strip hl ih
  | leaf hl => exact .leaf hl
  | decLeaf hl => exact .decLeaf hl

variable {decOK : ℕ → ℕ → ℕ → Prop} (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ)

/-- **A recipe in the enlarged form with independent leg addresses translates to an expression of that form**, its
coupons being of list `1` without fresh outputs and its decoders read at their outputs but the last, beside the
identities of their legs. -/
theorem enlargedCK_translate
    (hone : ∀ l, localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, localL l = true ∨ stripL l = true ∨ leafL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt,
      b = false)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r)
    {e : Recipe} (h : EnlargedRK localL stripL leafL decOK e) :
    EnlargedCK localL stripL leafL (translateRecipeAt ra (couponExpr NT ws) e) := by
  have hc : ∀ l s t, localL l = true ∨ stripL l = true ∨ leafL l = true →
      couponExpr NT ws l s t = .table l (s, false) (t, false) := fun l s t h =>
    couponExpr_of_none (hone l h) (freshReadOf_eq_none (hfresh l h))
  induction h with
  | node hl _ ih =>
      simp only [translateRecipeAt, hc _ _ _ (Or.inl hl)]
      exact .node hl ih
  | tensor _ _ ihf ihg =>
      simp only [translateRecipeAt]
      exact .tensor ihf ihg
  | strip hl _ ih =>
      simp only [translateRecipeAt, hc _ _ _ (Or.inr (Or.inl hl))]
      exact .strip hl ih
  | leaf hl =>
      simp only [translateRecipeAt, hc _ _ _ (Or.inr (Or.inr hl))]
      exact .leaf hl
  | decLeaf hd hl =>
      obtain ⟨k, r, hk⟩ := hdec _ _ _ hd
      simp only [translateRecipeAt, hk, hc _ _ _ (Or.inr (Or.inr hl))]
      exact .decLeaf hl

/-- **An island core recipe with independent leg addresses translates to an island core of that form.** -/
theorem islandCoreCK_translate
    (hone : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true →
      ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r)
    {e : Recipe} (h : IslandCoreRK closeL localL stripL leafL decOK e) :
    IslandCoreCK closeL localL stripL leafL (translateRecipeAt ra (couponExpr NT ws) e) := by
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t =>
          obtain ⟨hl, hU⟩ := h
          simp only [translateRecipeAt, couponExpr_of_none (hone _ (Or.inl hl))
            (freshReadOf_eq_none (hfresh _ (Or.inl hl)))]
          exact ⟨hl, enlargedCK_translate NT ws ra (fun l h => hone l (Or.inr h))
            (fun l h => hfresh l (Or.inr h)) hdec hU⟩
      | _ => exact False.elim h
  | _ => exact False.elim h

end RelaxedC

/-! ## The islands of a respelled recipe -/

section Respell

variable {closeL localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop} {ws ws' : WordProgram}

/-- A respelling keeps the island test. -/
theorem isIslandR_respell {f f' : Recipe} (g g' : Recipe) (h : Expr.RespellRel ws ws' f f') :
    isIslandR closeL (.comp f' g') = isIslandR closeL (.comp f g) := by
  cases f <;> cases f' <;> first | rfl | exact h.elim | simp only [isIslandR, h.1]

/-- **The islands of a respelled recipe are respellings of the islands of the recipe** (ReplayRespell): a property at
the islands of a recipe holds, up to the respelling, at the islands of a recipe of its shape. -/
theorem Expr.islandsR_respell {P : Recipe → Prop} :
    ∀ {r r' : Recipe}, Expr.IslandsR closeL P r → Expr.RespellRel ws ws' r r' →
      Expr.IslandsR closeL (fun e' => ∃ e, P e ∧ Expr.RespellRel ws ws' e e') r'
  | .comp _ g, .comp _ g', hr, h => ⟨fun hi => ⟨_, hr.1 ((isIslandR_respell g g' h.1).symm.trans hi), h⟩,
      Expr.islandsR_respell hr.2.1 h.1, Expr.islandsR_respell hr.2.2 h.2⟩
  | .tensor _ _, .tensor _ _, hr, h => ⟨Expr.islandsR_respell hr.1 h.1, Expr.islandsR_respell hr.2 h.2⟩
  | .coupon _ _ _, .coupon _ _ _, _, _ => trivial
  | .identity _, .identity _, _, _ => trivial
  | .cup _, .cup _, _, _ => trivial
  | .cap _, .cap _, _, _ => trivial
  | .coupon _ _ _, .identity _, _, h => h.elim
  | .coupon _ _ _, .cup _, _, h => h.elim
  | .coupon _ _ _, .cap _, _, h => h.elim
  | .coupon _ _ _, .comp _ _, _, h => h.elim
  | .coupon _ _ _, .tensor _ _, _, h => h.elim
  | .identity _, .coupon _ _ _, _, h => h.elim
  | .identity _, .cup _, _, h => h.elim
  | .identity _, .cap _, _, h => h.elim
  | .identity _, .comp _ _, _, h => h.elim
  | .identity _, .tensor _ _, _, h => h.elim
  | .cup _, .coupon _ _ _, _, h => h.elim
  | .cup _, .identity _, _, h => h.elim
  | .cup _, .cap _, _, h => h.elim
  | .cup _, .comp _ _, _, h => h.elim
  | .cup _, .tensor _ _, _, h => h.elim
  | .cap _, .coupon _ _ _, _, h => h.elim
  | .cap _, .identity _, _, h => h.elim
  | .cap _, .cup _, _, h => h.elim
  | .cap _, .comp _ _, _, h => h.elim
  | .cap _, .tensor _ _, _, h => h.elim
  | .comp _ _, .coupon _ _ _, _, h => h.elim
  | .comp _ _, .identity _, _, h => h.elim
  | .comp _ _, .cup _, _, h => h.elim
  | .comp _ _, .cap _, _, h => h.elim
  | .comp _ _, .tensor _ _, _, h => h.elim
  | .tensor _ _, .coupon _ _ _, _, h => h.elim
  | .tensor _ _, .identity _, _, h => h.elim
  | .tensor _ _, .cup _, _, h => h.elim
  | .tensor _ _, .cap _, _, h => h.elim
  | .tensor _ _, .comp _ _, _, h => h.elim

/-- **The admitted decoders of a respelled recipe**: the decoder triples whose words are copies of those of an
admitted triple. -/
def RespellDecOK (decOK : ℕ → ℕ → ℕ → Prop) (ws ws' : WordProgram) (d s t : ℕ) : Prop :=
  ∃ s₀ t₀, decOK d s₀ t₀ ∧ CopyRel ws ws' s₀ s ∧ CopyRel ws ws' t₀ t

/-- A respelling of a composite is a composite of respellings. -/
theorem respell_comp_inv {f g r' : Recipe} (h : Expr.RespellRel ws ws' (.comp f g) r') :
    ∃ f' g', r' = .comp f' g' ∧ Expr.RespellRel ws ws' f f' ∧ Expr.RespellRel ws ws' g g' := by
  cases r' with
  | comp f' g' => exact ⟨f', g', rfl, h.1, h.2⟩
  | _ => exact h.elim

/-- A respelling of a tensor is a tensor of respellings. -/
theorem respell_tensor_inv {f g r' : Recipe} (h : Expr.RespellRel ws ws' (.tensor f g) r') :
    ∃ f' g', r' = .tensor f' g' ∧ Expr.RespellRel ws ws' f f' ∧ Expr.RespellRel ws ws' g g' := by
  cases r' with
  | tensor f' g' => exact ⟨f', g', rfl, h.1, h.2⟩
  | _ => exact h.elim

/-- A respelling of a coupon is the same coupon on copied addresses. -/
theorem respell_coupon_inv {l s t : ℕ} {r' : Recipe} (h : Expr.RespellRel ws ws' (.coupon l s t) r') :
    ∃ s' t', r' = .coupon l s' t' ∧ CopyRel ws ws' s s' ∧ CopyRel ws ws' t t' := by
  cases r' with
  | coupon l' s' t' =>
      obtain ⟨rfl, hs, ht⟩ := h
      exact ⟨s', t', rfl, hs, ht⟩
  | _ => exact h.elim

/-- A respelling of an identity is an identity. -/
theorem respell_identity_inv {w : ℕ} {r' : Recipe} (h : Expr.RespellRel ws ws' (.identity w) r') :
    ∃ w', r' = .identity w' := by
  cases r' with
  | identity w' => exact ⟨w', rfl⟩
  | _ => exact h.elim

/-- A respelling of a cap is a cap. -/
theorem respell_cap_inv {w : ℕ} {r' : Recipe} (h : Expr.RespellRel ws ws' (.cap w) r') : ∃ w', r' = .cap w' := by
  cases r' with
  | cap w' => exact ⟨w', rfl⟩
  | _ => exact h.elim

/-- **A respelled enlarged root is in the enlarged form with independent leg addresses** (ReplayRespell: the
respelling gives every occurrence of a word its own address). -/
theorem enlargedRK_of_respell {U : Recipe} (h : EnlargedR localL stripL leafL decOK U) :
    ∀ {U' : Recipe}, Expr.RespellRel ws ws' U U' → EnlargedRK localL stripL leafL (RespellDecOK decOK ws ws') U' := by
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
      exact .decLeaf ⟨_, _, hd, h₀, h₁⟩ hl

/-- **A respelled island core is an island core with independent leg addresses.** -/
theorem islandCoreRK_of_respell {e e' : Recipe} (h : IslandCoreR closeL localL stripL leafL decOK e)
    (hr : Expr.RespellRel ws ws' e e') :
    IslandCoreRK closeL localL stripL leafL (RespellDecOK decOK ws ws') e' := by
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t =>
          obtain ⟨f', U', rfl, hf, hU⟩ := respell_comp_inv hr
          obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hf
          exact ⟨h.1, enlargedRK_of_respell h.2 hU⟩
      | _ => exact False.elim h
  | _ => exact False.elim h

end Respell

/-! ## The island cores of a translated recipe -/

section Translate

variable {n : ℕ} {S : CouponSignature n} (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ) {closeL : ℕ → Bool}

/-- **A table of list `1` with the readers of its fresh outputs holds no island core** when the closure labels read no
fresh output: the readers hold no table, and a closure label has none. -/
theorem not_island_tableExpr (hfresh : ∀ l, closeL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    {l s t : ℕ} {J : CExpr S} (hJ : COccurs J (tableExpr NT ws l s t)) (hi : isIslandC closeL J = true) : False := by
  unfold tableExpr at hJ
  split at hJ
  · rename_i r hr
    rcases hJ.comp_inv with rfl | h | h
    · have hl : closeL l = true := hi
      rw [freshReadOf_eq_none (hfresh l hl)] at hr
      cases hr
    · cases h
      simp [isIslandC] at hi
    · unfold freshReadOf at hr
      split_ifs at hr
      exact false_of_island_tableFree h (cTableFree_tensorList _ (cTableFree_zipWith_freshPiece _ _ _ _) hr) hi
  · cases hJ
    simp [isIslandC] at hi

/-- **A coupon expression holds no island core** when the closure labels read no fresh output (Lemma 14.37): at a
label of list `1` it is its table with the readers of its fresh outputs, after the readers of its read inputs if it
has any, which hold no table; at another label it is a decoder, an occurrence read at its words or an identity, none of
which holds a table. -/
theorem not_island_couponExpr (hfresh : ∀ l, closeL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    {l s t : ℕ} {J : CExpr S} (hJ : COccurs J (couponExpr NT ws l s t)) (hi : isIslandC closeL J = true) : False := by
  unfold couponExpr at hJ
  split_ifs at hJ
  · split at hJ
    · rename_i r hr
      have hrf := cTableFree_inReadOf hr
      rcases island_comp (cNotTable_of_tableFree hrf) hJ hi with h | h
      · exact false_of_island_tableFree h hrf hi
      · exact not_island_tableExpr NT ws hfresh h hi
    · exact not_island_tableExpr NT ws hfresh hJ hi
  · split at hJ
    · split at hJ
      · exact false_of_island_tableFree hJ ⟨trivial, trivial, trivial, trivial⟩ hi
      · exact false_of_island_tableFree hJ ⟨trivial, trivial, trivial⟩ hi
    · cases hJ
      simp [isIslandC] at hi

/-- **The island cores of a translated recipe are the translations of its islands** (Lemma 14.37) when the closure
labels read no fresh output: a composite passing the island test in the translation is the translation of a subrecipe
passing the island test, so it is the translation of a recipe with every property at the islands of the recipe. -/
theorem islandsR_translate (hfresh : ∀ l, closeL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    {P : Recipe → Prop} : ∀ {r : Recipe}, Expr.IslandsR closeL P r → ∀ {J : CExpr S},
      COccurs J (translateRecipeAt ra (couponExpr NT ws) r) → isIslandC closeL J = true →
        ∃ e, P e ∧ isIslandR closeL e = true ∧ J = translateRecipeAt ra (couponExpr NT ws) e
  | .coupon _ _ _, _, _, hJ, hi => (not_island_couponExpr NT ws hfresh hJ hi).elim
  | .identity w, _, _, hJ, hi => by
      change COccurs _ (.identity (ra w, false)) at hJ
      cases hJ
      simp [isIslandC] at hi
  | .cup w, _, _, hJ, hi => by
      change COccurs _ (.cup (ra w, false)) at hJ
      cases hJ
      simp [isIslandC] at hi
  | .cap w, _, _, hJ, hi => by
      change COccurs _ (.cap (ra w, false)) at hJ
      cases hJ
      simp [isIslandC] at hi
  | .comp f g, hr, _, hJ, hi => by
      rcases COccurs.comp_inv hJ with rfl | h | h
      · obtain ⟨l, s', t', U, e, hl⟩ := isIslandC_eq_true hi
        injection e with ef
        cases f with
        | coupon l₀ s₀ t₀ =>
            have hl₀ : l = l₀ := couponExpr_table ef
            subst hl₀
            exact ⟨_, hr.1 hl, hl, rfl⟩
        | _ => simp [translateRecipeAt] at ef
      · exact islandsR_translate hfresh hr.2.1 h hi
      · exact islandsR_translate hfresh hr.2.2 h hi
  | .tensor f g, hr, _, hJ, hi => by
      rcases island_tensor hJ hi with h | h
      · exact islandsR_translate hfresh hr.1 h hi
      · exact islandsR_translate hfresh hr.2 h hi

variable (sm : Fin n → Bool) (lo : Letter → Fin n) {localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop}

/-- **The translation of an enlarged root reads the legs of its decoders on summed letters** (Lemma 14.37) when its
local, strip and leaf coupons are of list `1` without fresh outputs and every admitted decoder translates to a decoder
whose leg is a word of summed letters. -/
theorem enlargedLegsC_translate
    (hone : ∀ l, localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, localL l = true ∨ stripL l = true ∨ leafL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt,
      b = false)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r ∧
      ∀ a ∈ portWordAt ws (r, false), sm (lo a) = true)
    {e : Recipe} (h : EnlargedRK localL stripL leafL decOK e) :
    EnlargedLegsC sm lo ws (translateRecipeAt ra (couponExpr NT ws) e) := by
  have hc : ∀ l s t, localL l = true ∨ stripL l = true ∨ leafL l = true →
      couponExpr NT ws l s t = .table l (s, false) (t, false) := fun l s t h =>
    couponExpr_of_none (hone l h) (freshReadOf_eq_none (hfresh l h))
  induction h with
  | node hl _ ih =>
      simp only [translateRecipeAt, hc _ _ _ (Or.inl hl)]
      exact ih
  | tensor _ _ ihf ihg =>
      simp only [translateRecipeAt]
      exact ⟨ihf, ihg⟩
  | strip hl _ ih =>
      simp only [translateRecipeAt, hc _ _ _ (Or.inr (Or.inl hl))]
      exact ⟨trivial, ih, trivial⟩
  | leaf hl =>
      simp only [translateRecipeAt, hc _ _ _ (Or.inr (Or.inr hl))]
      trivial
  | decLeaf hd hl =>
      obtain ⟨k, r, hk, hlegs⟩ := hdec _ _ _ hd
      simp only [translateRecipeAt, hk, hc _ _ _ (Or.inr (Or.inr hl))]
      exact hlegs

/-- **The translation of an island core reads the legs of its decoders on summed letters** (Lemma 14.37): the
closure coupon is a table, followed by the translation of the enlarged root. -/
theorem enlargedLegsC_islandCore_translate
    (hone : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true →
      ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r ∧
      ∀ a ∈ portWordAt ws (r, false), sm (lo a) = true)
    {e : Recipe} (h : IslandCoreRK closeL localL stripL leafL decOK e) :
    EnlargedLegsC sm lo ws (translateRecipeAt ra (couponExpr NT ws) e) := by
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t =>
          obtain ⟨hl, hU⟩ := h
          simp only [translateRecipeAt, couponExpr_of_none (hone _ (Or.inl hl))
            (freshReadOf_eq_none (hfresh _ (Or.inl hl)))]
          exact enlargedLegsC_translate NT ws ra sm lo (fun l h => hone l (Or.inr h))
            (fun l h => hfresh l (Or.inr h)) hdec hU
      | _ => exact False.elim h
  | _ => exact False.elim h

end Translate

/-! ## The legs of the island decoders of the route -/

section DecoderLegs

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **An occurrence of the node tables with the island cores is the datum coupon of a key of the
catalogue** (Lemma 14.34),
whose output is the output word of the key. -/
theorem routeCoreNodeTables_key_of_occOf (transportLabel : ℕ) (lab : IslandShape → ℕ) {l : ℕ} {u v : Word}
    {k : Fin (C.datum f conj).signature.coupons}
    (h : (H.routeCoreNodeTables f conj transportLabel lab).occOf l u v = some k) :
    CouponKey.occ l u v ∈ κ.keys (T := T) ∧ (C.datum f conj).signature.output k = v.map C.lo := by
  have h' : ((routeCatalogue κ (T := T)).occOf l u v).map
      (C.catIdx (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons) = some k := h
  obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h'
  unfold Catalogue.occOf at hk'
  split_ifs at hk' with hm
  cases hk'
  refine ⟨hm, ?_⟩
  rw [EvenDatumCore.catIdx, C.tableCoupon_output, H.words, Catalogue.couponWords_index]
  rfl

/-- **The island decoders of the route read their legs on summed letters** (Lemmas 14.13 and 14.37) when the types of
the decoders end in rail letters: an admitted decoder compiles to its read form beside the identity of its leg, a word
whose letters read as the last output letter of the occurrence, the last letter of the target word of its type, a
rail letter. -/
theorem islandDec_routeCore_summed (transportLabel : ℕ) (lab : IslandShape → ℕ) (ws : WordProgram) (ra : ℕ → ℕ)
    (hrail : ∀ d ∈ decoderLabels T, ∀ t ∈ routeTypes T κ.couponType κ.extraTypes d, ∀ y, t.2.getLast? = some y →
      y ∈ κ.railLetters)
    (railNames : ∀ a ∈ κ.railLetters, a.1 ∈ κ.names) :
    ∀ d s t, H.IslandDecOK f conj transportLabel lab ws ra d s t →
      ∃ k r, couponExpr (H.routeCoreNodeTables f conj transportLabel lab) ws d (ra s) (ra t) = decoderExpr k r ∧
        ∀ a ∈ portWordAt ws (r, false), routeSm κ (C.lo a) = true := by
  rintro d s t ⟨hd, hL, k, c, r, x, hk, ht, hc, hr, hx, hlast⟩
  refine ⟨k, r, couponExpr_decoder_of_cat hL hk (by rw [routeCoreNodeTables_decoder]; exact decide_eq_true hd) ht hc
    hr hx hlast, fun a ha => ?_⟩
  obtain ⟨hkey, hout⟩ := H.routeCoreNodeTables_key_of_occOf f conj transportLabel lab hk
  have hlast' : ((ws.word (ra t)).map C.lo).getLast? = some x := (congrArg List.getLast? hout).symm.trans hlast
  rw [List.getLast?_map] at hlast'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hlast'
  have hyr : y ∈ κ.railLetters := hrail d hd _ ((mem_keys_occ κ).mp hkey).2 y hy
  have ha' : a ∈ ws.word r := by simpa [portWordAt] using ha
  have hca : C.lo a = C.lo y := by
    have hm : C.lo a ∈ (ws.word r).map C.lo := List.mem_map_of_mem ha'
    rw [hx] at hm
    simpa using hm
  rw [hca]
  unfold routeSm
  rw [nameLetterOf_lo (C := C) (railNames y hyr)]
  exact decide_eq_true hyr

/-- **A decoder at its words is a decoder at copies of its words** (ReplayRespell, `CopyRel`): the copies read the
same words, and the concatenation at the target is copied with its two pieces. -/
theorem islandDecOK_copy (transportLabel : ℕ) (lab : IslandShape → ℕ) {ws ws' : WordProgram} {d s t s' t' : ℕ}
    (hs : CopyRel ws ws' s s') (ht : CopyRel ws ws' t t')
    (h : H.IslandDecOK f conj transportLabel lab ws id d s t) :
    H.IslandDecOK f conj transportLabel lab ws' id d s' t' := by
  obtain ⟨hd, hL, k, c, r, x, hk, hnode, hc, hr, hx, hlast⟩ := h
  have htw := ht.word
  have hnode' : ws.getD t .empty = .cat c r := hnode
  cases ht with
  | empty h1 _ => rw [h1] at hnode'; cases hnode'
  | letter h1 _ => rw [h1] at hnode'; cases hnode'
  | dual h1 _ _ _ => rw [h1] at hnode'; cases hnode'
  | @cat _ _ l₀ r₀ l' r' h1 h2 hl hr' _ hcr =>
      rw [h1] at hnode'
      injection hnode' with e1 e2
      have hc₀ : l₀ < t := by rw [e1]; exact hc
      have hr₀ : r₀ < t := by rw [e2]; exact hr
      refine ⟨hd, hL, k, l', r', x, ?_, h2, hl.mp hc₀, hr'.mp hr₀, ?_, hlast⟩
      · simp only [id_eq]
        rw [hs.word, htw]
        exact hk
      · rw [(hcr hr₀).word, e2]
        exact hx

end RouteCoupons

end DecoderLegs

/-! ## The types of the decoders of the route -/

section RouteDecoders

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The types of the decoders of the route end in a rail letter** (Lemma 14.13: a decoder reads its old input
word, then its physical leg): a decoder label is no old label and no closure label, so its types in the catalogue are
the types its decoder lists, whose target words end in the letter of the strand of its shore. -/
theorem routeDecoderTypes_rail : ∀ d ∈ decoderLabels (routeTable X R),
    ∀ t ∈ routeTypes (routeTable X R) (routeKeyData X R).couponType (routeKeyData X R).extraTypes d,
      ∀ y, t.2.getLast? = some y → y ∈ (routeKeyData X R).railLetters := by
  intro d hd t ht y hy
  obtain ⟨s, hds⟩ : ∃ s, d ∈ (routeTable X R).decoders s := by
    rcases List.mem_append.mp hd with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hold : d ∉ (routeTable X R).oldLabels := ((routeTable X R).decodersApart s d hds).1
  have hcl : closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R) d = [] := by
    unfold closureTypes
    simp only [List.flatMap_eq_nil_iff]
    intro s' _ ch _
    rw [ite_eq_right_iff]
    exact fun e => absurd (e ▸ hds) (((routeTable X R).islandLabel_apart _).2.2.2.2.2.2 s).2.1
  simp only [routeTypes, hold, ↓reduceIte] at ht
  change t ∈ ([] ++ decoderTypesAt (routeTable X R) (routeTableInputs X).decoderTypes d) ++
    closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R) d at ht
  rw [hcl, List.append_nil, List.nil_append] at ht
  simp only [decoderTypesAt, hd, ↓reduceIte] at ht
  have hstrand : ∀ b : Bool, (routeLetters X).strandLetter b = (routeTable X R).L.strandL ∨
      (routeLetters X).strandLetter b = (routeTable X R).L.strandR := by
    intro b
    cases b <;> simp [EvenTableLetters.strandLetter, routeStrandL_eq, routeStrandR_eq]
  rw [mem_routeRailLetters]
  unfold EvenTableInputs.decoderTypes at ht
  split at ht
  · rename_i b _ _
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hy
    subst hy
    exact hstrand b
  · rename_i b _ _
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
    subst hy
    exact hstrand b
  · rename_i b _
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy
    exact hstrand b
  · simp at ht

end RouteDecoders

end SymPlGH.Record.Direct
