module

public import SymPlGH.Paper.Section14PlusColourDropUnique
public import SymPlGH.Paper.Section14DiscLinkedDefs
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowDetermine

/-!
# The coordinates of the colour turns of an expansion of `D⁺` (proof of Lemma 14.36, the colour summands)

The turn coordinates of a closed expansion of `D⁺` are the reader slots of its word nodes (`wordCoords_sub_readSlots`).
The colour turns are the turn coordinates carried by a letter on a colour wire (`ColourTurnC`); their coordinates
(`plusColourCoords`) are the coordinates at which the readers are replaced by identities when the colour summands are
summed. They avoid the variables of the text (`plusColourCoords_vars`), and every coordinate of the closed expansion
is a variable, a turn coordinate off the colour turns, fixed by consistency, or the slot of a reader replaced by an
identity (`plusColourCoords_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

/-! ## The turn coordinates are reader slots -/

section Generic

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) {wp : CExpr S → List ℕ}

/-- **The turn coordinates of an expansion are reader slots of the expansion**, when those of every word node are
reader slots of its expansion. -/
theorem wordCoords_sub_readSlots
    (hws : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p ∈ readSlots E.2.2) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wordCoords ws X wp c, p ∈ readSlots E.2.2
  | .occ _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .read _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .select _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .table l s t, _, _, hE => hws (.table l s t) trivial hE
  | .identity q, _, _, hE => hws (.identity q) trivial hE
  | .cup q, _, _, hE => hws (.cup q) trivial hE
  | .cap q, _, _, hE => hws (.cap q) trivial hE
  | .comp f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro p hp
        simp only [readSlots, readSlots_castSource, List.mem_append, List.mem_map]
        simp only [wordCoords, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl ⟨x, wordCoords_sub_readSlots hws f hf x hx, rfl⟩
        · refine Or.inr ⟨x, wordCoords_sub_readSlots hws g hg x hx, ?_⟩
          rw [arityC_eq ws hf]
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro p hp
        simp only [readSlots, List.mem_append, List.mem_map]
        simp only [wordCoords, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl ⟨x, wordCoords_sub_readSlots hws f hf x hx, rfl⟩
        · refine Or.inr ⟨x, wordCoords_sub_readSlots hws g hg x hx, ?_⟩
          rw [arityC_eq ws hf]
      · exact absurd hE (by simp)

end Generic

/-! ## The colour turns of `D⁺` -/

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- **The turn coordinates of a word node of `D⁺` are the reader slots of its expansion.** -/
theorem plusWp_eq_readSlots (ws : WordProgram) (J : CExpr (plusRD X R ex).signature) (hJ : IsWordNode J)
    {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (h : CExpr.expandVars (plusX X R ex) ws J = some (E', ps')) : plusWp X R ex ws J = readSlots E'.2.2 :=
  turnCoords_eq_readSlots (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) J hJ h

/-- **The turn coordinates of an expansion of `D⁺` are reader slots of the expansion.** -/
theorem plusWordCoords_sub_readSlots (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) :
    ∀ p ∈ wordCoords ws (plusX X R ex) (plusWp X R ex ws) c, p ∈ readSlots E.2.2 :=
  wordCoords_sub_readSlots (plusX X R ex) ws (fun J hJ _ _ h p hp => by
    rwa [plusWp_eq_readSlots X R ex ws J hJ h] at hp) c hE

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (wsr ws : WordProgram)

/-- **The coordinates of the colour turns** of an expression of `D⁺` over the program `ws` of the expansion of the
program `wsr`: the turn coordinates carried by a letter on a colour wire (`ColourTurnC`). -/
def plusColourCoords (c : CExpr (plusRD X R ex).signature) (j : ℕ) : Bool :=
  decide (∃ (x₁ : ℕ × ℕ) (m : ℕ), (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 ∧
    ColourTurnC Cat wsr c x₁ ∧ (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)[m]? = some j)

variable {Cat wsr ws}

/-- A coordinate of a colour turn is a turn coordinate. -/
theorem mem_wordCoords_of_plusColourCoords {c : CExpr (plusRD X R ex).signature} {j : ℕ}
    (h : plusColourCoords X R ex Cat wsr ws c j = true) :
    j ∈ wordCoords ws (plusX X R ex) (plusWp X R ex ws) c := by
  obtain ⟨-, m, -, -, hm⟩ := of_decide_eq_true h
  exact List.mem_of_getElem? hm

/-- **The coordinates of the colour turns avoid the variables of the text.** -/
theorem plusColourCoords_vars {c : CExpr (plusRD X R ex).signature}
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) :
    ∀ p ∈ ps, plusColourCoords X R ex Cat wsr ws c p = false := by
  intro p hp
  by_contra h
  have hw := mem_wordCoords_of_plusColourCoords X R ex (Bool.eq_true_of_not_eq_false h)
  refine disjoint_vars_wordCoords ws (fun J hJ _ _ h' p hp => ?_) c hE p hp hw
  exact readSlots_lt _ p (by rwa [plusWp_eq_readSlots X R ex ws J hJ h'] at hp)

/-- **Every coordinate of an expansion of `D⁺` is a variable, a turn coordinate off the colour turns, fixed by
consistency, or the slot of a reader at a colour turn** (Lemma 14.37, Lemma 14.47; Lemma 14.36, the colour
summands). -/
theorem plusColourCoords_cover {c : CExpr (plusRD X R ex).signature}
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    ∀ j, j < Expr.arity E.2.2 →
      (j ∈ ps ∨ (j ∈ wordCoords ws (plusX X R ex) (plusWp X R ex ws) c ∧
          plusColourCoords X R ex Cat wsr ws c j = false)) ∨
        (𝐓𝐋𝐔).FreeCoord (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) ρ E.2.2 j ∨
        DropSlot (plusColourCoords X R ex Cat wsr ws c) E.2.2 j := by
  intro j hj
  rcases plusExpansion_cover X R ex ws c ρ hE j hj with (h | h) | h
  · exact Or.inl (Or.inl h)
  · cases hq : plusColourCoords X R ex Cat wsr ws c j
    · exact Or.inl (Or.inr ⟨h, rfl⟩)
    · exact Or.inr (Or.inr (dropSlot_of_mem_readSlots _ _ j (plusWordCoords_sub_readSlots X R ex ws c hE j h) hq))
  · exact Or.inr (Or.inl h)

end Plus

end SymPlGH.Paper.Section14Record
