module

public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.Route.RouteReplayOccRead
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLiftedP

/-!
# The occurrences of the compressed expression of a state are read, island-aware

Section 14 (an occurrence of kind F is read by a reader layer at its
output), Lemma 14.37 (the decoders sit inside the island cores), read at the compressed expression of a state.

The island-aware condition of the occurrences (`CExpr.OccReadOI`: an occurrence carries positions or is read at its
output, an island core reads its decoders beside the identities of their legs) is closed under products and
compositions (`compClosed_occReadOI`), so the elimination, the closing product and the readers of the strand starts
keep it (`compClosed_eliminate`, `compClosed_closeNodes`, `compClosed_withReads`): the compressed expression of a
state has it where the expression of every node has it (`occReadOI_compressReplayC`). An occurrence of a node of a
label is read at its output (`occReadOI_occExpr`); a coupon at a label of no decoder compiles to a table with readers,
an occurrence read at its output or an identity (`occReadOI_couponExpr_of`). The decoders are not read at their
output, so a recipe is asked the condition outside its islands (`RecipeOI`, `occReadOI_translateRecipeCut`): an
island core with independent leg addresses has the condition of the island cores (`occReadS_of_islandCoreCK`) and
passes the island test (`isIslandC_of_islandCoreCK`), so a recipe whose islands translate to such cores and whose
coupons outside its islands are at labels of no decoder (`DecOutR`) is `RecipeOI` (`recipeOI_of_islands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section OccRead

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- A composite of two expressions with the island-aware condition of the occurrences has it. -/
theorem occReadOI_comp_of {f g : CExpr S} (hf : CExpr.OccReadOI carries island f)
    (hg : CExpr.OccReadOI carries island g) : CExpr.OccReadOI carries island (.comp f g) :=
  Or.inr (Or.inr ⟨hf, hg⟩)

/-- **The island-aware condition of the occurrences is closed under products and compositions.** -/
theorem compClosed_occReadOI : CExpr.CompClosed (CExpr.OccReadOI (S := S) carries island) where
  comp hf hg := occReadOI_comp_of carries island hf hg
  tensor hf hg := ⟨hf, hg⟩
  identity _ := trivial
  cup _ := trivial
  cap _ := trivial
  select _ := trivial
  read _ := trivial
  table _ _ _ := trivial

/-- **An occurrence read at its output and at its input has the island-aware condition**, whether it carries positions
or not. -/
theorem occReadOI_occExpr (k : Fin S.coupons) : CExpr.OccReadOI carries island (occExpr k) := by
  refine occReadOI_comp_of carries island trivial ?_
  cases hk : carries k with
  | true => exact occReadOI_comp_of carries island hk trivial
  | false =>
      refine Or.inr (Or.inl ?_)
      simp [occReadNode, hk]

/-- **A coupon of a recipe at a label of no decoder compiles to an expression with the island-aware condition of the
occurrences**: a table with readers, an occurrence read at its input and output, or an identity. -/
theorem occReadOI_couponExpr_of (NT : NodeTables S) (ws : WordProgram) {l : ℕ} (hdec : NT.decoder l = false)
    (s t : ℕ) : CExpr.OccReadOI carries island (couponExpr NT ws l s t) := by
  have hQ := compClosed_occReadOI carries island
  unfold couponExpr
  split
  · cases hri : inReadOf NT ws l s t with
    | some ri => exact hQ.comp (compClosed_inReadOf hQ NT ws l s t hri) (compClosed_tableExpr hQ NT ws l s t)
    | none => exact compClosed_tableExpr hQ NT ws l s t
  · split
    · rename_i k _
      rw [decoderLeg_of_not k hdec]
      exact occReadOI_occExpr carries island k
    · trivial

end OccRead

section Recipes

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S)

/-- **A recipe whose translation has the island-aware condition of the occurrences** (Lemma 14.37): its coupons
translate to expressions with the condition and its caps compile to such expressions, outside the composites whose
translations pass the island test with the condition of the island cores (`CExpr.OccReadS`). -/
def RecipeOI : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t => CExpr.OccReadOI carries island (couponOf l (ra s) (ra t))
  | .cap w => CExpr.OccReadOI carries island (capOf w)
  | .comp f g =>
      (island (translateRecipeCut ra couponOf capOf (.comp f g)) = true ∧
        CExpr.OccReadS carries (translateRecipeCut ra couponOf capOf (.comp f g))) ∨ (RecipeOI f ∧ RecipeOI g)
  | .tensor f g => RecipeOI f ∧ RecipeOI g
  | _ => True

/-- **The translation of a recipe has the island-aware condition of the occurrences where the recipe is `RecipeOI`.** -/
theorem occReadOI_translateRecipeCut : ∀ r : SymPlGH.Record.Direct.Expr,
    RecipeOI carries island ra couponOf capOf r →
      CExpr.OccReadOI carries island (translateRecipeCut ra couponOf capOf r)
  | .coupon _ _ _, h => h
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, h => h
  | .comp f g, h => by
      rcases h with h | h
      · exact Or.inl h
      · exact occReadOI_comp_of carries island (occReadOI_translateRecipeCut f h.1)
          (occReadOI_translateRecipeCut g h.2)
  | .tensor f g, h => ⟨occReadOI_translateRecipeCut f h.1, occReadOI_translateRecipeCut g h.2⟩

end Recipes

section Compress

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K] (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool)

/-- **The compressed expression of a state has the island-aware condition of the occurrences** (Lemma 14.37) when the
expression of every node with compiled caps has it: the elimination, the closing product and the readers of the strand
starts keep it (`compClosed_eliminate`, `compClosed_closeNodes`, `compClosed_withReads`). -/
theorem occReadOI_compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState)
    (hnode : ∀ v ∈ p.1.2.2, CExpr.OccReadOI carries island
      (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (capOf p) v)) :
    CExpr.OccReadOI carries island (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  have hQ := compClosed_occReadOI carries island
  unfold compressReplayC
  refine compClosed_closeNodes hQ _ _ (compClosed_eliminate hQ _ _ _ _ fun z hz => ?_)
  unfold drawingNodes at hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact compClosed_withReads hQ _ _ _ _ _ _ _ (hnode v hv)

/-- **The expression of a node with compiled caps has the island-aware condition of the occurrences** (Lemma 14.37):
at a node of a label, a node of list `1` with the condition, an occurrence read at its output or an identity; at a
node of a recipe, a recipe whose translation has the condition (`occReadOI_translateRecipeCut`). -/
theorem occReadOI_nodeExprC (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (capOf : ℕ → CExpr S) (v : MacroVertex)
    (hone : ∀ l, v.1 = .inl l → NT.listOne l = true →
      CExpr.OccReadOI carries island (NT.listOneNode ws addr l v.2))
    (hrec : ∀ r, v.1 = .inr r → RecipeOI carries island ra (couponExpr NT ws) capOf r) :
    CExpr.OccReadOI carries island (nodeExprC NT T ws₀ ws addr ra capOf v) := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      unfold nodeExprC nodeExpr
      dsimp only
      split
      · rename_i h1
        exact hone l rfl h1
      · split
        · exact occReadOI_occExpr carries island _
        · trivial
  | inr r => exact occReadOI_translateRecipeCut carries island ra (couponExpr NT ws) capOf r (hrec r rfl)

end Compress

section Cores

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) {localL stripL leafL : ℕ → Bool}

/-- An enlarged root with independent leg addresses has the condition of the island cores. -/
theorem occReadS_of_enlargedCK {U : CExpr S} (h : EnlargedCK localL stripL leafL U) : CExpr.OccReadS carries U := by
  induction h with
  | node _ _ ih => exact Or.inr ⟨trivial, ih⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | strip _ _ ih => exact Or.inr ⟨trivial, trivial, ih, trivial⟩
  | leaf _ => trivial
  | decLeaf _ =>
      refine Or.inr ⟨⟨trivial, Or.inr ⟨⟨occReadS_decoderExpr carries _ _, trivial⟩, trivial, trivial, trivial⟩,
        trivial⟩, trivial⟩

variable {closeL : ℕ → Bool}

/-- **An island core with independent leg addresses has the condition of the island cores.** -/
theorem occReadS_of_islandCoreCK {J : CExpr S} (h : IslandCoreCK closeL localL stripL leafL J) :
    CExpr.OccReadS carries J := by
  cases J with
  | comp f g =>
      cases f with
      | table l s t => exact Or.inr ⟨trivial, occReadS_of_enlargedCK carries h.2⟩
      | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- **An island core with independent leg addresses passes the island test.** -/
theorem isIslandC_of_islandCoreCK {J : CExpr S} (h : IslandCoreCK closeL localL stripL leafL J) :
    isIslandC closeL J = true := by
  cases J with
  | comp f g =>
      cases f with
      | table l s t => exact h.1
      | _ => exact (h : False).elim
  | _ => exact (h : False).elim

end Cores

section Recipes

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (closeL localL stripL leafL : ℕ → Bool)
  (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ) (capOf : ℕ → CExpr S)

/-- **The coupons of a recipe outside its islands are at labels of no decoder** (Lemma 14.37: the decoders sit
inside the island cores). -/
def DecOutR : Recipe → Prop
  | .coupon l _ _ => NT.decoder l = false
  | .comp f g => isIslandR closeL (.comp f g) = true ∨ (DecOutR f ∧ DecOutR g)
  | .tensor f g => DecOutR f ∧ DecOutR g
  | _ => True

end Recipes

end SymPlGH.Record.Direct
