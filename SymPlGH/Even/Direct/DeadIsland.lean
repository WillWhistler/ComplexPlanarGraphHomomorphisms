module

public import SymPlGH.Even.Direct.DeadFed
public import SymPlGH.Even.Direct.RecipeAnchorsIsland
public import SymPlGH.Even.Direct.RecipeAnchorsCongr

/-!
# The dead ends of the island owner and of the base owners

Lemma 14.22 (the enlarged island recipe, the strand and its dual on the two
rails), Lemma 14.22 (the island is replaced by the owner `J_M` fed by the vacuum `ω_N`) and
Lemma 14.34.

The closure of a chart `[Nᵛ] → [Aᵛ, A]` continues no input letter: its input is a dead input end. The other tables of
the enlarged island recipe read words of the rails at their dead inputs: the unit, the splits and the strips read the
rails only, and a leaf `[Aᵛ] Z [A] → Z` continues the letters of `Z` (`Expr.deadRail_enlargedTree`). So the strand of
the closure input leaves the enlarged recipe at its source, where the vacuum, an occurrence, starts it: the owner of a
retired island feeds its dead ends (`Expr.deadFedRecipe_island`). The completed owners and the junctions have no table
(`Expr.deadFedRecipe_completedOwner`, `Expr.deadFedRecipe_junction`). The dead ends read only the words at the addresses
of the recipe (`Expr.deadFed_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## The words at the addresses -/

/-- Dead ends depend only on the words of the recipe. -/
theorem deadIn_congr {ws' : WordProgram} {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r)
    {e : (ℕ × ℕ) × Bool} : DeadIn ws' listOne tsrc tl r e ↔ DeadIn ws listOne tsrc tl r e := by
  have h1 : ∀ c ∈ recipeTriples r, ws'.word c.2.1 = ws.word c.2.1 := fun c hc =>
    h c.2.1 (recipeTriples_addresses r c hc).1
  have hcoup : ∀ c ∈ recipeTriples r, WordsAgree ws ws' (.coupon c.1 c.2.1 c.2.2) := by
    intro c hc a ha
    simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h1 c hc
    · exact h _ (recipeTriples_addresses r c hc).2
  constructor
  · rintro ⟨c, hc, a1, a2, a3, a4, a5, a6⟩
    refine ⟨c, hc, a1, a2, by rw [← h1 c hc]; exact a3, a4, ?_, by rw [← h1 c hc]; exact a6⟩
    rw [← joinPartner_congr _ (hcoup c hc)]
    exact a5
  · rintro ⟨c, hc, a1, a2, a3, a4, a5, a6⟩
    refine ⟨c, hc, a1, a2, by rw [h1 c hc]; exact a3, a4, ?_, by rw [h1 c hc]; exact a6⟩
    rw [joinPartner_congr _ (hcoup c hc)]
    exact a5

/-- **Feeding the dead ends reads only the words at the addresses of the recipe.** -/
theorem deadFed_congr {ws' : WordProgram} {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r)
    (hA : DeadFed ws listOne tsrc rail tl r) : DeadFed ws' listOne tsrc rail tl r := by
  intro e he hoff e' he' hl hne
  have he₀ : DeadIn ws listOne tsrc tl r e := (deadIn_congr h).mp he
  have hoff₀ : OffRails ws listOne tsrc rail r e := by
    intro e'' hl''
    have hp := mem_positions_of_endLinked hl'' (positions_of_deadIn he₀)
    rw [← letterOf_congr h hp]
    exact hoff e'' ((endLinked_congr h).mpr hl'')
  rcases hA e he₀ hoff₀ e' (by rw [← joinPartner_congr r h]; exact he') ((endLinked_congr h).mp hl) hne with h₁ | h₁
  · exact Or.inl ((anchorEnd_congr h).mpr h₁)
  · exact Or.inr (by rw [srcEnds_congr h]; exact h₁)

/-! ## Tables with their dead inputs on the rails -/

/-- A coupon whose table is dead railed is dead railed. -/
theorem deadRail_coupon {l s t : ℕ} (h : TableDeadRail ws listOne tsrc rail tl l s t) :
    DeadRail ws listOne tsrc rail tl (.coupon l s t) := by
  intro c hc
  simp only [recipeTriples, List.mem_singleton] at hc
  subst hc
  exact h

/-- A table reading a word of the rails has its dead input letters on the rails. -/
theorem tableDeadRail_of_rails {l s t : ℕ} (h : ∀ a ∈ ws.word s, rail a = true) :
    TableDeadRail ws listOne tsrc rail tl l s t := by
  intro _ i hi _ _
  rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem hi)

/-- **A leaf `[Aᵛ] Z [A] → Z` continues the letters of `Z`**: its dead input letters are the two rails. -/
theorem tableDeadRail_dl {l s t A : ℕ} {Z : Word} (hs : ws.word s = [(A, true)] ++ (Z ++ [(A, false)]))
    (ht : ws.word t = Z) (hsrc : ∀ j, tsrc l (Z.length + 2) Z.length j = some (j + 1))
    (hr : rail (A, true) = true ∧ rail (A, false) = true) : TableDeadRail ws listOne tsrc rail tl l s t := by
  intro _ i hi hno _
  have hlen : (ws.word s).length = Z.length + 2 := by rw [hs]; simp
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hs]
    simpa using hr.1
  by_cases hlast : i = Z.length + 1
  · subst hlast
    rw [hs, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega)]
    simpa using hr.2
  · exfalso
    refine hno (i - 1) (by rw [ht]; omega) ?_
    rw [hlen, ht, hsrc]
    congr 1
    omega

/-! ## The enlarged island recipe -/

section Island

variable {ta : TreeAddrs} {ea : EnlargedAddrs} {lab : IslandShape → ℕ} {A : ℕ}

/-- A decoder step with a decoder not of list one is dead railed. -/
theorem deadRail_decoderStep {dec j : ℕ} (hdec : listOne dec = false) :
    DeadRail ws listOne tsrc rail tl (ta.decoderStep dec j) :=
  deadRail_of_occ fun c hc => by
    simp only [TreeAddrs.decoderStep, recipeTriples, List.append_nil, List.mem_singleton] at hc
    rw [hc]
    exact hdec

/-- An enlarged branch with a decoder not of list one is dead railed. -/
theorem deadRail_enlargedBranch {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs)
    {dec j : ℕ} (hdec : listOne dec = false) :
    ∀ (k : ℕ) (links : List StripLink), ea.ChainFits ta ws A j k links →
      DeadRail ws listOne tsrc rail tl (ta.enlargedBranch ea ws lab A dec j k links)
  | k, [], efits => by
      have efits0 : ws.word (ea.leafIn j) = [(A, true)] ++ (ws.word (ta.input j) ++ [(A, false)]) := efits
      exact ((deadRail_of_nil rfl).tensor ((deadRail_decoderStep hdec).tensor (deadRail_of_nil rfl))).comp
        (deadRail_coupon (tableDeadRail_dl efits0 rfl (F.tables.dl _) F.rails))
  | k, l :: rest, efits => by
      obtain ⟨-, erest⟩ := efits
      exact (deadRail_coupon (tableDeadRail_of_rails (by rw [F.enlarged.leg]; exact rail_enlargedLegWord F.rails))).comp
        ((deadRail_of_nil rfl).tensor ((deadRail_enlargedBranch F hdec (k + 1) rest erest).tensor
          (deadRail_of_nil rfl)))

/-- An enlarged comb whose decoders are not of list one is dead railed. -/
theorem deadRail_enlargedComb {word : ℕ → Word} {N chartL : ℕ} {gs₀ : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL
      gs₀) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (∀ g ∈ gs, listOne g.decoder = false) → ea.GraftsFit ta ws A j gs →
      DeadRail ws listOne tsrc rail tl (ta.enlargedComb ea ws lab A j gs)
  | _, [], _, _ => deadRail_of_nil rfl
  | j, [g], hd, efits => deadRail_enlargedBranch F (hd g List.mem_cons_self) 0 g.links efits.1
  | j, g :: g' :: gs, hd, efits =>
      (deadRail_coupon (tableDeadRail_of_rails (by rw [F.enlarged.leg]; exact rail_enlargedLegWord F.rails))).comp
        ((deadRail_enlargedBranch F (hd g List.mem_cons_self) 0 g.links efits.1).tensor
          (deadRail_enlargedComb F (j + 1) (g' :: gs) (fun g'' hg'' => hd g'' (List.mem_cons_of_mem _ hg'')) efits.2))

/-- **The enlarged island tree has its dead input letters on the rails** (Lemma 14.22). -/
theorem deadRail_enlargedTree {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs) :
    DeadRail ws listOne tsrc rail tl (ta.enlargedTree ea ws lab A gs) := by
  have hroot : ∀ a ∈ ws.word ea.root, rail a = true := by
    rw [F.enlarged.root]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact F.rails.1
    · exact F.rails.2
  exact (deadRail_coupon (tableDeadRail_of_rails hroot)).comp
    (deadRail_enlargedComb F 0 gs F.decoders F.enlarged.grafts)

/-- **The enlarged recipe of an island owner feeds its dead ends** (Lemma 14.22): the strand of the input of the
closure reaches the source along its letter, every other dead input letter being a rail. -/
theorem deadFedRecipe_islandJE {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder} (ad : IslandAddrs)
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs) :
    DeadFedRecipe ws listOne tsrc rail tl (islandJE ta ea ws lab A ad N chartL gs) :=
  deadFedRecipe_comp_rail (deadFedRecipe_coupon _ _ _) (deadRail_enlargedTree F)

/-- The island vacua with a vacuum not of list one are dead railed. -/
theorem deadRail_islandVacua (s : Bool) {e ω src tgt : ℕ} (hω : listOne ω = false) :
    DeadRail ws listOne tsrc rail tl (islandVacua s e (.coupon ω src tgt)) :=
  deadRail_of_occ fun c hc => by
    cases s <;> simp only [islandVacua, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton,
      Bool.false_eq_true, ↓reduceIte] at hc <;> rw [hc] <;> exact hω

/-- **The owner of a retired island feeds its dead ends** (Lemma 14.22): the vacuum, an occurrence, starts
the strand of the input of the closure. -/
theorem deadFedRecipe_island (s : Bool) {e ω src tgt : ℕ} (hω : listOne ω = false) {word : ℕ → Word}
    {N chartL : ℕ} {gs : List GraftedDecoder} (ad : IslandAddrs)
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs) :
    DeadFedRecipe ws listOne tsrc rail tl
      (.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws lab A ad N chartL gs)) :=
  deadFedRecipe_comp (fedRecipe_islandVacua s hω) (deadRail_islandVacua s hω).dead_fed_recipe
    (deadFedRecipe_islandJE ad F)

end Island

/-! ## The base owners -/

/-- **The owner of a completed coupon feeds its dead ends**: it has no table. -/
theorem deadFedRecipe_completedOwner {lb la lc e₀ xB xA xc xIn xV w : ℕ} (hb : listOne lb = false)
    (ha : listOne la = false) (hc : listOne lc = false) :
    DeadFedRecipe ws listOne tsrc rail tl (completedOwner lb la lc e₀ xB xA xc xIn xV w) :=
  (deadRail_of_occ fun c hc' => by
    simp only [completedOwner, completedMap, recipeTriples, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact hb
    · exact ha
    · exact hc).dead_fed_recipe

/-- **A junction feeds its dead ends**: it has no coupon. -/
theorem deadFedRecipe_junction (e₀ w : ℕ) : DeadFedRecipe ws listOne tsrc rail tl (junctionRecipe e₀ w) :=
  (deadRail_of_nil (by simp [junctionRecipe, recipeTriples])).dead_fed_recipe

end Expr

end SymPlGH.Record.Direct
