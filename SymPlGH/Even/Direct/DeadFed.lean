module

public import SymPlGH.Even.Direct.DeadShapes
public import SymPlGH.Even.Direct.RecipeAnchorsRecipe

/-!
# Dead strands reach starts or the source

Lemma 14.34 (a strand ends at a leg of a bounded coupon that is not a
continuation, or at a current argument of a transport) and Lemma 14.34 (every strand has a
chosen start).

A recipe feeds its dead input ends (`Expr.DeadFed`) when every strand off the rails from a dead input end has its other
end without a partner at a start (`Expr.AnchorEnd`) or at a place of the source. Starts and places of the source are no
dead input ends, so such a recipe joins no two dead input ends (`Expr.DeadFed.dead_ok`). The notion composes like the
feeding of the needy ends (`Expr.Fed`): a tensor product of recipes feeding their dead ends feeds them
(`Expr.deadFed_tensor`), and so does a composite whose first arm is fed (`Expr.deadFed_comp`) or whose second arm has
its dead input letters on the rails (`Expr.deadFed_comp_rail`, `Expr.DeadRail`). A coupon feeds its dead ends, each
reaching the source along its letter (`Expr.deadFed_coupon`). The spelled versions (`Expr.DeadFedRecipe`) follow.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
  (tl : ℕ)

/-- **A recipe feeding its dead input ends**: every strand off the rails from a dead input end has its other ends
without a partner at starts or at places of the source. -/
def DeadFed (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ e, DeadIn ws listOne tsrc tl r e → OffRails ws listOne tsrc rail r e →
    ∀ e', joinPartner ws listOne tsrc r e' = none → EndLinked ws listOne tsrc r e e' → e' ≠ e →
      AnchorEnd ws listOne tl r e' ∨ e' ∈ srcEnds ws r

/-- **Every spelling feeds its dead input ends**: every spelling reading distinct addresses, typed, whose tables
continue every letter once and continue their letters. -/
def DeadFedRecipe (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ ws' r', WordsRel ws ws' r r' → r'.addresses.Nodup → r'.TablesOnce ws' listOne tsrc → r'.Typed ws' →
    TablesContinue ws' listOne tsrc r' → DeadFed ws' listOne tsrc rail tl r'

/-- **A table with its dead input letters on the rails**: every input letter of a table of list `1` that no output
continues and that is not the current argument of a transport is a letter of the rails. -/
def TableDeadRail (l s t : ℕ) : Prop :=
  listOne l = true → ∀ i < (ws.word s).length,
    (∀ j < (ws.word t).length, tsrc l (ws.word s).length (ws.word t).length j ≠ some i) →
    ¬ (l = tl ∧ i + 1 = (ws.word s).length) → rail ((ws.word s).getD i (0, false)) = true

/-- **A recipe with its dead input letters on the rails**: every table of it is. -/
def DeadRail (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ c ∈ recipeTriples r, TableDeadRail ws listOne tsrc rail tl c.1 c.2.1 c.2.2

variable {ws listOne tsrc rail tl}

/-! ## Dead input ends -/

/-- An uncontinued input letter of a table: no output names it as its source. -/
theorem tsrc_ne_of_free {l s t i : ℕ} (hl : listOne l = true) (hi : i < (ws.word s).length)
    (h : joinPartner ws listOne tsrc (.coupon l s t) ((s, i), true) = none) :
    ∀ j < (ws.word t).length, tsrc l (ws.word s).length (ws.word t).length j ≠ some i := by
  intro j hj he
  simp only [joinPartner, hl, ↓reduceIte, Bool.true_eq_false, and_false, false_and, hi, and_self,
    Option.map_eq_none_iff, List.find?_eq_none, List.mem_range, decide_eq_true_eq] at h
  exact h j hj he

/-- The ends inside a coupon of a dead input end. -/
theorem DeadIn.inside_end {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : DeadIn ws listOne tsrc tl r e) : ∃ c ∈ recipeTriples r, InsideEnd c e := by
  obtain ⟨c, hc, -, h1, -, h2, -⟩ := h
  exact ⟨c, hc, Or.inr ⟨h1, h2⟩⟩

/-- **A dead input end has no partner.** -/
theorem joinPartner_of_deadIn {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : DeadIn ws listOne tsrc tl r e) : joinPartner ws listOne tsrc r e = none := by
  obtain ⟨c, hc, -, h1, -, h2, h3, -⟩ := h
  rw [joinPartner_insideEnd ws listOne tsrc r hnd c hc e (Or.inr ⟨h1, h2⟩)]
  exact h3

/-- A dead end lies at a position of the recipe. -/
theorem positions_of_deadIn {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : DeadIn ws listOne tsrc tl r e) : e.1 ∈ positions ws r := by
  obtain ⟨c, hc, -, h1, h2, -⟩ := h
  exact List.mem_flatMap.mpr ⟨c.2.1, (recipeTriples_addresses r c hc).1, (mem_posWord ws).mpr ⟨h1, h1 ▸ h2⟩⟩

/-- A dead end of a recipe with distinct addresses is neither a source nor a target end. -/
theorem deadIn_not_boundary {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : DeadIn ws listOne tsrc tl r e) : e ∉ srcEnds ws r ∧ e ∉ tgtEnds ws r := by
  obtain ⟨c, hc, hin⟩ := h.inside_end
  exact insideEnd_not_boundary ws r hnd c hc e hin

/-- A dead end stays dead in a recipe containing all its triples. -/
theorem deadIn_of_sub {r r' : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r')
    {e : (ℕ × ℕ) × Bool} (he : DeadIn ws listOne tsrc tl r e) : DeadIn ws listOne tsrc tl r' e := by
  obtain ⟨c, hc, h1⟩ := he
  exact ⟨c, h c hc, h1⟩

/-- A dead end of a composite is dead in one of its factors. -/
theorem deadIn_comp {f g : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : DeadIn ws listOne tsrc tl (.comp f g) e) : DeadIn ws listOne tsrc tl f e ∨ DeadIn ws listOne tsrc tl g e := by
  obtain ⟨c, hc, h1⟩ := h
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl ⟨c, hc, h1⟩
  · exact Or.inr ⟨c, hc, h1⟩

/-- A dead end of a tensor is dead in one of its factors. -/
theorem deadIn_tensor {f g : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : DeadIn ws listOne tsrc tl (.tensor f g) e) :
    DeadIn ws listOne tsrc tl f e ∨ DeadIn ws listOne tsrc tl g e := by
  obtain ⟨c, hc, h1⟩ := h
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl ⟨c, hc, h1⟩
  · exact Or.inr ⟨c, hc, h1⟩

/-- **Two coupons of a recipe reading distinct addresses with one source address are one coupon.** -/
theorem triple_eq_of_src : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup →
    ∀ c ∈ recipeTriples r, ∀ c' ∈ recipeTriples r, c.2.1 = c'.2.1 → c = c'
  | .coupon _ _ _, _, c, hc, c', hc', _ => by
      simp only [recipeTriples, List.mem_singleton] at hc hc'
      rw [hc, hc']
  | .identity _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, c', hc', he => by
      have hnf := (List.nodup_append.mp hnd).1
      have hng := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hc' with hc' | hc'
      · exact triple_eq_of_src f hnf c hc c' hc' he
      · exact absurd he ((List.nodup_append.mp hnd).2.2 _ (recipeTriples_addresses f c hc).1 _
          (recipeTriples_addresses g c' hc').1)
      · exact absurd he.symm ((List.nodup_append.mp hnd).2.2 _ (recipeTriples_addresses f c' hc').1 _
          (recipeTriples_addresses g c hc).1)
      · exact triple_eq_of_src g hng c hc c' hc' he
  | .tensor f g, hnd, c, hc, c', hc', he => by
      have hnf := (List.nodup_append.mp hnd).1
      have hng := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hc' with hc' | hc'
      · exact triple_eq_of_src f hnf c hc c' hc' he
      · exact absurd he ((List.nodup_append.mp hnd).2.2 _ (recipeTriples_addresses f c hc).1 _
          (recipeTriples_addresses g c' hc').1)
      · exact absurd he.symm ((List.nodup_append.mp hnd).2.2 _ (recipeTriples_addresses f c' hc').1 _
          (recipeTriples_addresses g c hc).1)
      · exact triple_eq_of_src g hng c hc c' hc' he

/-- **A start is no dead input end**: the end inside an output letter, or the current argument of a transport, which
the dead input ends exclude. -/
theorem not_deadIn_of_anchorEnd {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (ha : AnchorEnd ws listOne tl r e) : ¬ DeadIn ws listOne tsrc tl r e := by
  rintro ⟨c', hc', -, h1', -, h3', -, hn'⟩
  rcases ha with ⟨c, -, -, -, -, h⟩ | ⟨c, -, -, -, -, -, h⟩ | ⟨c, hc, hct, h1, h2, -⟩
  · rw [h3'] at h; exact absurd h (by decide)
  · rw [h3'] at h; exact absurd h (by decide)
  · obtain rfl := triple_eq_of_src r hnd c hc c' hc' (h1.symm.trans h1')
    exact hn' ⟨hct, h2⟩

/-- A source end of a recipe with distinct addresses is not dead. -/
theorem not_deadIn_of_src {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (hs : e ∈ srcEnds ws r) : ¬ DeadIn ws listOne tsrc tl r e := fun h => (deadIn_not_boundary hnd h).1 hs

/-! ## Feeding the dead ends gives no strand between two dead ends -/

/-- **A recipe feeding its dead input ends joins no two of them.** -/
theorem DeadFed.dead_ok {r : SymPlGH.Record.Direct.Expr} (h : DeadFed ws listOne tsrc rail tl r)
    (hnd : r.addresses.Nodup) : DeadOK ws listOne tsrc rail tl r := by
  intro e he hoff e' he' hl hne hd
  rcases h e he hoff e' he' hl hne with ha | hs
  · exact not_deadIn_of_anchorEnd hnd ha hd
  · exact not_deadIn_of_src hnd hs hd

/-- A dead-fed recipe has its dead ends fed. -/
theorem DeadFedRecipe.dead_recipe {r : SymPlGH.Record.Direct.Expr} (h : DeadFedRecipe ws listOne tsrc rail tl r) :
    DeadRecipe ws listOne tsrc rail tl r := fun ws' r' hr hnd hT hTy hC => (h ws' r' hr hnd hT hTy hC).dead_ok hnd

/-! ## Dead input letters on the rails -/

/-- The letter of a dead input end of a recipe with its dead input letters on the rails is a rail. -/
theorem DeadRail.onRail {r : SymPlGH.Record.Direct.Expr} (hR : DeadRail ws listOne tsrc rail tl r)
    {e : (ℕ × ℕ) × Bool} (h : DeadIn ws listOne tsrc tl r e) : rail (letterOf ws e.1) = true := by
  obtain ⟨c, hc, hl, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only at h1 h2 h3 h5
  subst h1 h3
  exact hR c hc hl i h2 (tsrc_ne_of_free hl h2 h4) h5

/-- **A recipe with its dead input letters on the rails feeds its dead ends**: no strand off the rails meets one. -/
theorem DeadRail.dead_fed {r : SymPlGH.Record.Direct.Expr} (hR : DeadRail ws listOne tsrc rail tl r) :
    DeadFed ws listOne tsrc rail tl r := by
  intro e he hoff
  have := hoff e (EndLinked.refl' e)
  rw [hR.onRail he] at this
  exact absurd this (by decide)

/-- A composite of dead-railed recipes is dead railed. -/
theorem DeadRail.comp {f g : SymPlGH.Record.Direct.Expr} (hf : DeadRail ws listOne tsrc rail tl f)
    (hg : DeadRail ws listOne tsrc rail tl g) : DeadRail ws listOne tsrc rail tl (.comp f g) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hf c hc
  · exact hg c hc

/-- A tensor of dead-railed recipes is dead railed. -/
theorem DeadRail.tensor {f g : SymPlGH.Record.Direct.Expr} (hf : DeadRail ws listOne tsrc rail tl f)
    (hg : DeadRail ws listOne tsrc rail tl g) : DeadRail ws listOne tsrc rail tl (.tensor f g) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hf c hc
  · exact hg c hc

/-- A recipe whose triples are among those of a dead-railed recipe is dead railed. -/
theorem DeadRail.of_sub {r r' : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r')
    (hR : DeadRail ws listOne tsrc rail tl r') : DeadRail ws listOne tsrc rail tl r := fun c hc => hR c (h c hc)

/-- A recipe without triples is dead railed. -/
theorem deadRail_of_nil {r : SymPlGH.Record.Direct.Expr} (h : recipeTriples r = []) :
    DeadRail ws listOne tsrc rail tl r := by
  intro c hc
  rw [h] at hc
  exact absurd hc List.not_mem_nil

/-- A coupon of no list `1` has no dead input letter. -/
theorem tableDeadRail_occ {l s t : ℕ} (hl : listOne l = false) : TableDeadRail ws listOne tsrc rail tl l s t := by
  intro h
  rw [hl] at h
  exact absurd h (by decide)

/-- A recipe of occurrences has no dead input letter. -/
theorem deadRail_of_occ {r : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, listOne c.1 = false) :
    DeadRail ws listOne tsrc rail tl r := fun c hc => tableDeadRail_occ (h c hc)

/-- **A spelling has its dead input letters on the rails** when the recipe has: a spelling reads the words of the
recipe at its coupons. -/
theorem DeadRail.of_wordsRel {ws' : WordProgram} :
    ∀ {r r' : SymPlGH.Record.Direct.Expr}, WordsRel ws ws' r r' → DeadRail ws listOne tsrc rail tl r →
      DeadRail ws' listOne tsrc rail tl r'
  | .coupon l s t, .coupon l' s' t', h, hR => by
      obtain ⟨rfl, hs, ht⟩ := h
      intro c hc
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      have := hR (l, s, t) (by simp [recipeTriples])
      simp only [TableDeadRail] at this ⊢
      rw [hs, ht]
      exact this
  | .identity _, .identity _, _, _ => deadRail_of_nil rfl
  | .cup _, .cup _, _, _ => deadRail_of_nil rfl
  | .cap _, .cap _, _, _ => deadRail_of_nil rfl
  | .comp f g, .comp f' g', h, hR =>
      (DeadRail.of_wordsRel h.1 fun c hc => hR c (List.mem_append_left _ hc)).comp
        (DeadRail.of_wordsRel h.2 fun c hc => hR c (List.mem_append_right _ hc))
  | .tensor f g, .tensor f' g', h, hR =>
      (DeadRail.of_wordsRel h.1 fun c hc => hR c (List.mem_append_left _ hc)).tensor
        (DeadRail.of_wordsRel h.2 fun c hc => hR c (List.mem_append_right _ hc))

/-- A dead-railed recipe is dead fed. -/
theorem DeadRail.dead_fed_recipe {r : SymPlGH.Record.Direct.Expr} (hR : DeadRail ws listOne tsrc rail tl r) :
    DeadFedRecipe ws listOne tsrc rail tl r := fun _ _ hr _ _ _ _ => (hR.of_wordsRel hr).dead_fed

/-- A recipe with its dead input letters on the rails keeps them there when words are appended to its program. -/
theorem DeadRail.append {r : SymPlGH.Record.Direct.Expr} (h : DeadRail ws listOne tsrc rail tl r)
    (hin : r.Within ws.length) (more : WordProgram) : DeadRail (ws ++ more) listOne tsrc rail tl r :=
  h.of_wordsRel (wordsRel_of_agree r fun a ha => WordProgram.word_append ws more (Expr.addresses_lt r hin a ha))

/-! ## Finding the other end -/

/-- **Feeding the dead ends from the other ends found.** -/
theorem deadFed_of_other {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    (h : ∀ e, DeadIn ws listOne tsrc tl r e → OffRails ws listOne tsrc rail r e →
      ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r e x ∧ x ≠ e ∧
        (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r)) :
    DeadFed ws listOne tsrc rail tl r := by
  intro e he hoff e' he' hl hne
  obtain ⟨x, hx, hxl, hxe, hxa⟩ := h e he hoff
  rw [eq_of_otherEnd hnd hT hC (joinPartner_of_deadIn hnd he) (positions_of_deadIn he) hx hxl hxe he' hl hne]
  exact hxa

/-- The other end of a dead end of a recipe feeding its dead ends. -/
theorem DeadFed.other {r : SymPlGH.Record.Direct.Expr} (hA : DeadFed ws listOne tsrc rail tl r)
    (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    {e : (ℕ × ℕ) × Bool} (he : DeadIn ws listOne tsrc tl r e) (hoff : OffRails ws listOne tsrc rail r e) :
    ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r e x ∧ x ≠ e ∧
      (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r) := by
  obtain ⟨b, L, hw, hbe, hb, -⟩ := exists_otherEnd hnd hT hC (joinPartner_of_deadIn hnd he) (positions_of_deadIn he)
  have hl : EndLinked ws listOne tsrc r e b := endLinked_of_pairSeq L hw
  exact ⟨b, hb, hl, hbe, hA e he hoff b hb hl hbe⟩

/-! ## Composites and tensor products -/

section Compose

variable {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup)
  (hT : (Expr.comp f g).TablesOnce ws listOne tsrc) (hTy : (Expr.comp f g).Typed ws)
  (hC : TablesContinue ws listOne tsrc (.comp f g))

include hnd hT hC in
/-- The other end, in the first arm, of a dead end of the first arm. -/
theorem deadFed_via_left (hf : DeadFed ws listOne tsrc rail tl f) {e : (ℕ × ℕ) × Bool}
    (he : DeadIn ws listOne tsrc tl f e) (hoff : OffRails ws listOne tsrc rail (.comp f g) e) :
    ∃ y, joinPartner ws listOne tsrc (.comp f g) y = none ∧ EndLinked ws listOne tsrc (.comp f g) e y ∧ y ≠ e ∧
      (AnchorEnd ws listOne tl (.comp f g) y ∨ y ∈ srcEnds ws (.comp f g)) := by
  have hnf := (List.nodup_append.mp hnd).1
  obtain ⟨y, hy, hyl, hye, hya⟩ := hf.other hnf hT.1 hC.1 he (hoff.mono fun _ _ h => h.comp_left)
  have hpy := mem_positions_of_endLinked hyl (positions_of_deadIn he)
  have hyt : y ∉ tgtEnds ws f := by
    rcases hya with hya | hya
    · exact (anchorEnd_not_boundary hnf hya).2
    · exact srcEnds_tgtEnds_disjoint ws f hnf y hya
  exact ⟨y, free_comp_left hnd hpy hyt hy, hyl.comp_left, hye, hya.imp (anchorEnd_of_sub (sub_comp_left f g)) id⟩

include hnd hT hC in
/-- **A composite feeds its dead ends** when both arms do and every dead strand of the second arm reaching a place of
its source goes on, through the composite, to a start or a place of the source. -/
theorem deadFed_comp_of_mid (hf : DeadFed ws listOne tsrc rail tl f) (hg : DeadFed ws listOne tsrc rail tl g)
    (hmid : ∀ e x, DeadIn ws listOne tsrc tl g e → EndLinked ws listOne tsrc g e x → x ∈ srcEnds ws g →
      OffRails ws listOne tsrc rail (.comp f g) e →
      ∃ y, joinPartner ws listOne tsrc (.comp f g) y = none ∧ EndLinked ws listOne tsrc (.comp f g) e y ∧ y ≠ e ∧
        (AnchorEnd ws listOne tl (.comp f g) y ∨ y ∈ srcEnds ws (.comp f g))) :
    DeadFed ws listOne tsrc rail tl (.comp f g) := by
  have hng := (List.nodup_append.mp hnd).2.1
  refine deadFed_of_other hnd hT hC fun e he hoff => ?_
  rcases deadIn_comp he with hef | heg
  · exact deadFed_via_left hnd hT hC hf hef hoff
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := hg.other hng hT.2 hC.2 heg (hoff.mono fun _ _ h => h.comp_right hnd)
    have hpx := mem_positions_of_endLinked hxl (positions_of_deadIn heg)
    rcases hxa with hxa | hxs
    · exact ⟨x, free_comp_right hnd hpx (anchorEnd_not_boundary hng hxa).1 hx, hxl.comp_right hnd, hxe,
        Or.inl (anchorEnd_of_sub (sub_comp_right f g) hxa)⟩
    · exact hmid e x heg hxl hxs hoff

include hnd hT hTy hC in
/-- **A composite with a fed first arm feeds its dead ends** when both arms do. -/
theorem deadFed_comp (hfF : Fed ws listOne tsrc rail tl f) (hf : DeadFed ws listOne tsrc rail tl f)
    (hg : DeadFed ws listOne tsrc rail tl g) : DeadFed ws listOne tsrc rail tl (.comp f g) :=
  deadFed_comp_of_mid hnd hT hC hf hg fun _ _ heg hxl hxs hoff =>
    fed_via_mid hnd hT hTy hC hfF (positions_of_deadIn heg) hxl hxs hoff

include hnd hT hC in
/-- **A composite feeds its dead ends** when its first arm does and its second arm has its dead input letters on the
rails. -/
theorem deadFed_comp_rail (hf : DeadFed ws listOne tsrc rail tl f) (hg : DeadRail ws listOne tsrc rail tl g) :
    DeadFed ws listOne tsrc rail tl (.comp f g) :=
  deadFed_comp_of_mid hnd hT hC hf hg.dead_fed fun e _ heg _ _ hoff => by
    have := hoff e (EndLinked.refl' e)
    rw [hg.onRail heg] at this
    exact absurd this (by decide)

end Compose

section Tensor

variable {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
  (hT : (Expr.tensor f g).TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc (.tensor f g))

include hnd hT hC in
/-- **A tensor product of recipes feeding their dead ends feeds them.** -/
theorem deadFed_tensor (hf : DeadFed ws listOne tsrc rail tl f) (hg : DeadFed ws listOne tsrc rail tl g) :
    DeadFed ws listOne tsrc rail tl (.tensor f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  refine deadFed_of_other hnd hT hC fun e he hoff => ?_
  rcases deadIn_tensor he with hef | heg
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := hf.other hnf hT.1 hC.1 hef (hoff.mono fun _ _ h => h.tensor_left)
    have hpx := mem_positions_of_endLinked hxl (positions_of_deadIn hef)
    refine ⟨x, by rw [joinPartner_tensor_of_left hnd hpx, hx], hxl.tensor_left, hxe, ?_⟩
    rcases hxa with h | h
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_left f g) h)
    · exact Or.inr (by rw [srcEnds_tensor]; exact List.mem_append_left _ h)
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := hg.other hng hT.2 hC.2 heg (hoff.mono fun _ _ h => h.tensor_right hnd)
    have hpx := mem_positions_of_endLinked hxl (positions_of_deadIn heg)
    refine ⟨x, by rw [joinPartner_tensor_of_right hnd hpx, hx], hxl.tensor_right hnd, hxe, ?_⟩
    rcases hxa with h | h
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_right f g) h)
    · exact Or.inr (by rw [srcEnds_tensor]; exact List.mem_append_right _ h)

end Tensor

/-! ## The coupon -/

/-- **A coupon feeds its dead ends**: the strand of a dead input end is its letter, whose other end is a place of the
source. -/
theorem deadFed_coupon {l s t : ℕ} (hnd : (Expr.coupon l s t).addresses.Nodup)
    (hT : (Expr.coupon l s t).TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc (.coupon l s t)) :
    DeadFed ws listOne tsrc rail tl (.coupon l s t) := by
  refine deadFed_of_other hnd hT hC fun e he _ => ?_
  obtain ⟨c, hc, -, h1, h2, h3, -⟩ := he
  simp only [recipeTriples, List.mem_singleton] at hc
  subst hc
  have hs : (e.1, !e.2) ∈ srcEnds ws (.coupon l s t) := mem_srcEnds_coupon.mpr ⟨h1, h2, by simp [h3]⟩
  exact ⟨(e.1, !e.2), joinPartner_boundary ws listOne tsrc _ hnd _ (Or.inl hs), endLinked_flip e,
    fun h => by have := congrArg Prod.snd h; simp [h3] at this, Or.inr hs⟩

/-! ## Spellings -/

/-- **Every spelling of a recipe feeding its dead ends in a program feeds them in every program agreeing at its
addresses.** -/
theorem DeadFedRecipe.of_agree {r : SymPlGH.Record.Direct.Expr} {ws₁ : WordProgram}
    (h : DeadFedRecipe ws listOne tsrc rail tl r) (hagree : ∀ a ∈ r.addresses, ws₁.word a = ws.word a) :
    DeadFedRecipe ws₁ listOne tsrc rail tl r := fun ws' r' hr' =>
  h ws' r' ((wordsRel_of_agree r hagree).trans hr')

/-- A dead-fed recipe stays dead fed after appending words. -/
theorem DeadFedRecipe.append {r : SymPlGH.Record.Direct.Expr} (h : DeadFedRecipe ws listOne tsrc rail tl r)
    (hin : r.Within ws.length) (more : WordProgram) : DeadFedRecipe (ws ++ more) listOne tsrc rail tl r :=
  h.of_agree fun a ha => WordProgram.word_append ws more (Expr.addresses_lt r hin a ha)

/-- A composite of dead-fed recipes, with a fed left factor, is dead fed. -/
theorem deadFedRecipe_comp {f g : SymPlGH.Record.Direct.Expr} (hfF : FedRecipe ws listOne tsrc rail tl f)
    (hf : DeadFedRecipe ws listOne tsrc rail tl f) (hg : DeadFedRecipe ws listOne tsrc rail tl g) :
    DeadFedRecipe ws listOne tsrc rail tl (.comp f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_comp hr
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  exact deadFed_comp hnd hT hTy hC (hfF ws' f' hf' hnf hT.1 hTy.1 hC.1) (hf ws' f' hf' hnf hT.1 hTy.1 hC.1)
    (hg ws' g' hg' hng hT.2 hTy.2.1 hC.2)

/-- A composite of a dead-fed recipe with a dead-railed recipe is dead fed. -/
theorem deadFedRecipe_comp_rail {f g : SymPlGH.Record.Direct.Expr} (hf : DeadFedRecipe ws listOne tsrc rail tl f)
    (hg : DeadRail ws listOne tsrc rail tl g) : DeadFedRecipe ws listOne tsrc rail tl (.comp f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_comp hr
  exact deadFed_comp_rail hnd hT hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg.of_wordsRel hg')

/-- A tensor of dead-fed recipes is dead fed. -/
theorem deadFedRecipe_tensor {f g : SymPlGH.Record.Direct.Expr} (hf : DeadFedRecipe ws listOne tsrc rail tl f)
    (hg : DeadFedRecipe ws listOne tsrc rail tl g) : DeadFedRecipe ws listOne tsrc rail tl (.tensor f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_tensor hr
  exact deadFed_tensor hnd hT hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' (List.nodup_append.mp hnd).2.1 hT.2 hTy.2 hC.2)

/-- A coupon is dead fed. -/
theorem deadFedRecipe_coupon (l s t : ℕ) : DeadFedRecipe ws listOne tsrc rail tl (.coupon l s t) := by
  intro ws' r' hr hnd hT _ hC
  obtain ⟨s', t', rfl, -, -⟩ := wordsRel_coupon hr
  exact deadFed_coupon hnd hT hC

end Expr

end SymPlGH.Record.Direct
