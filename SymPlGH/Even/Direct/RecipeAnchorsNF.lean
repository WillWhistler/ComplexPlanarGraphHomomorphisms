module

public import SymPlGH.Even.Direct.RecipeAnchorsFuse
public import SymPlGH.Even.Direct.RecipeAnchorsUnglue

/-!
# The anchoring along the steps of the fusion

Lemmas 14.20 and 14.23 (the node of the fusion, its rotation, the cap of
two ports and the juxtaposition of two nodes).

The map of a node of the fusion stays anchored along its steps:

* an owner starts the fusion as its map with its vacuum coupons replaced by the identities of their words
  (`Expr.anchoredRecipe_replace`): the strands are the same, and an end inside the output of a vacuum, a start, becomes
  a place of the source;
* the rotation of the first port (`Expr.anchoredRecipe_rotPastE`): the port word is snaked around the map, its two
  turns join the ports of the cup and the cap, and the factors are carried across the dual port word by the transport
  of their currents; a strand of the map reaching a place of its source, an old factor, ends at the current argument of
  the transport of that factor, so the snake turns back only the strands of the port word
  (`Expr.anchoredOn_comp_bounce`);
* the cap of two ports (`Expr.anchoredRecipe_capAtE`), whose strands from its source reach the boundary;
* the juxtaposition of two nodes (`Expr.anchoredRecipe_tensorPay`), fed by the normalization of the four factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## Caps -/

/-- The source ends of a cap are the ends of its word in both orientations. -/
theorem mem_srcEnds_cap {w : ℕ} {e : (ℕ × ℕ) × Bool} :
    e ∈ srcEnds ws (.cap w) ↔ e.1.1 = w ∧ e.1.2 < (ws.word w).length := by
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only [srcEnds, srcPos, List.mem_append, List.mem_reverse, List.mem_map, mem_posWord]
  constructor
  · rintro (⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩ | ⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩) <;>
    · simp only [Prod.mk.injEq] at h3
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h3
      exact ⟨h1, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩
    cases b
    · exact Or.inr ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp⟩
    · exact Or.inl ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp⟩

/-- **The strands of a cap from its source reach its source**: both ends of a letter of a cap are places of its
source. -/
theorem srcOK_cap (w : ℕ) : SrcOK ws listOne tsrc rail tl (.cap w) := by
  refine srcOK_of_other (by simp [addresses]) trivial trivial (not_occIn_of_triples rfl) fun s hs _ => ?_
  obtain ⟨h1, h2⟩ := mem_srcEnds_cap.mp hs
  exact ⟨(s.1, !s.2), joinPartner_cap w _, endLinked_flip s, flip_ne s, Or.inr (Or.inl (mem_srcEnds_cap.mpr ⟨h1, h2⟩))⟩

/-- A cap has sources in order. -/
theorem srcOKRecipe_cap (w : ℕ) : SrcOKRecipe ws listOne tsrc rail tl (.cap w) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨w', rfl, -⟩ := wordsRel_cap hr
  exact srcOK_cap w'

/-! ## An owner at the start of the fusion -/

section Replace

variable {l x y : ℕ} {W J : SymPlGH.Record.Direct.Expr}

/-- Replacing an empty coupon by its vacuum on the left keeps the join partners. -/
theorem joinPartner_replace (hl : listOne l = false) (e : (ℕ × ℕ) × Bool) :
    joinPartner ws listOne tsrc (.comp (.tensor (.identity y) W) J) e =
      joinPartner ws listOne tsrc (.comp (.tensor (.coupon l x y) W) J) e := by
  have htgt : tgtEnds ws (Expr.tensor (.identity y) W) = tgtEnds ws (.tensor (.coupon l x y) W) := by
    simp [tgtEnds, tgtPos]
  have hj : joinPartner ws listOne tsrc (Expr.tensor (.identity y) W) e =
      joinPartner ws listOne tsrc (.tensor (.coupon l x y) W) e := by
    simp [joinPartner, hl]
  rw [joinPartner_comp, joinPartner_comp, htgt, hj]

/-- Replacing an empty coupon by its vacuum on the left keeps the links of ends. -/
theorem endLinked_replace (hl : listOne l = false) {a b : (ℕ × ℕ) × Bool} :
    EndLinked ws listOne tsrc (.comp (.tensor (.identity y) W) J) a b ↔
      EndLinked ws listOne tsrc (.comp (.tensor (.coupon l x y) W) J) a b := by
  have h : ∀ u e e', endPartner ws listOne tsrc (.comp (.tensor (.identity y) W) J) u e = some e' ↔
      endPartner ws listOne tsrc (.comp (.tensor (.coupon l x y) W) J) u e = some e' := by
    intro u e e'
    cases u
    · simp only [endPartner, Bool.false_eq_true, ↓reduceIte, joinPartner_replace (x := x) hl]
    · rfl
  exact ⟨fun hab => hab.mono fun u e e' hu => (h u e e').mp hu, fun hab => hab.mono fun u e e' hu => (h u e e').mpr hu⟩

/-- **An owner with a vacuum coupon on the empty word replaced by the identity of its output word is anchored when the
owner is**: the strands are the same, and an end inside the output of the vacuum becomes a place of the source. -/
theorem anchoredOn_replace (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : AnchoredOn ws listOne tsrc rail tl (.comp (.tensor (.coupon l x y) W) J)) :
    AnchoredOn ws listOne tsrc rail tl (.comp (.tensor (.identity y) W) J) := by
  intro e he hoff e' he' hlk hne
  have hsub : ∀ c ∈ recipeTriples (Expr.comp (.tensor (.identity y) W) J),
      c ∈ recipeTriples (Expr.comp (.tensor (.coupon l x y) W) J) := by
    intro c hc
    simp only [recipeTriples, List.nil_append, List.mem_append] at hc ⊢
    tauto
  have he2 : OccIn ws listOne (.comp (.tensor (.coupon l x y) W) J) e ∨
      e ∈ tgtEnds ws (.comp (.tensor (.coupon l x y) W) J) := he.imp (occIn_of_sub hsub) id
  have hoff2 : ∀ e'', EndLinked ws listOne tsrc (.comp (.tensor (.coupon l x y) W) J) e e'' →
      rail (letterOf ws e''.1) = false := fun e'' h => hoff e'' ((endLinked_replace hl).mpr h)
  have he'2 : joinPartner ws listOne tsrc (.comp (.tensor (.coupon l x y) W) J) e' = none := by
    rw [← joinPartner_replace hl]
    exact he'
  have hsrc : srcEnds ws (Expr.comp (.tensor (.coupon l x y) W) J) ⊆
      srcEnds ws (.comp (.tensor (.identity y) W) J) := by
    intro s hs
    simp only [srcEnds_comp, srcEnds_tensor, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · rw [mem_srcEnds_coupon, hx] at hs
      exact absurd hs.2.1 (Nat.not_lt_zero _)
    · exact Or.inr hs
  rcases h e he2 hoff2 e' he'2 ((endLinked_replace hl).mp hlk) hne with ha | hs | ht
  · -- a start: inside the output of the vacuum it is a place of the source
    have key : ∀ c ∈ recipeTriples (Expr.comp (.tensor (.coupon l x y) W) J), c = (l, x, y) ∨
        c ∈ recipeTriples (Expr.comp (.tensor (.identity y) W) J) := by
      intro c hc
      simp only [recipeTriples, List.nil_append, List.mem_append, List.cons_append, List.mem_cons] at hc ⊢
      tauto
    rcases ha with ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩
    · rcases key c hc with rfl | hc'
      · obtain ⟨-, h2, h3, h4⟩ := h1
        simp only at h2 h3
        refine Or.inr (Or.inl ?_)
        simp only [srcEnds_comp, srcEnds_tensor, List.mem_append]
        exact Or.inl (mem_srcEnds_identity.mpr ⟨h2, h3, h4⟩)
      · exact Or.inl (Or.inl ⟨c, hc', h1⟩)
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inl ⟨c, hc', h1⟩))
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inr ⟨c, hc', h1⟩))
  · exact Or.inr (Or.inl (hsrc hs))
  · exact Or.inr (Or.inr ht)

/-- **Every spelling of an owner with a vacuum coupon on the empty word replaced by the identity of its output word is
anchored when the owner is anchored.** -/
theorem anchoredRecipe_replace (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : AnchoredRecipe ws listOne tsrc rail tl (.comp (.tensor (.coupon l x y) W) J)) :
    AnchoredRecipe ws listOne tsrc rail tl (.comp (.tensor (.identity y) W) J) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', J', rfl, hF', hJ'⟩ := wordsRel_comp hr
  obtain ⟨I', W', rfl, hI', hW'⟩ := wordsRel_tensor hF'
  obtain ⟨y', rfl, hy'⟩ := wordsRel_identity hI'
  obtain ⟨x₀, hx₀n, hx₀⟩ := exists_fresh ws' (Expr.comp (.tensor (.identity y') W') J').addresses
  have hr'' : WordsRel ws ws' (.comp (.tensor (.coupon l x y) W) J) (.comp (.tensor (.coupon l x₀ y') W') J') :=
    ⟨⟨⟨rfl, by rw [hx₀, hx], hy'⟩, hW'⟩, hJ'⟩
  have hnd'' : (Expr.comp (.tensor (.coupon l x₀ y') W') J').addresses.Nodup := by
    simp only [addresses] at hnd hx₀n ⊢
    exact List.nodup_cons.mpr ⟨by simpa using hx₀n, hnd⟩
  have hT'' : (Expr.comp (.tensor (.coupon l x₀ y') W') J').TablesOnce ws' listOne tsrc :=
    ⟨⟨fun h' => absurd h' (by rw [hl]; decide), hT.1.2⟩, hT.2⟩
  have hTy'' : (Expr.comp (.tensor (.coupon l x₀ y') W') J').Typed ws' :=
    ⟨⟨trivial, hTy.1.2⟩, hTy.2.1, by rw [← hTy.2.2]; rfl⟩
  have hC'' : TablesContinue ws' listOne tsrc (.comp (.tensor (.coupon l x₀ y') W') J') :=
    ⟨⟨fun h' => absurd h' (by rw [hl]; decide), hC.1.2⟩, hC.2⟩
  exact anchoredOn_replace hl hltl hx₀ (h ws' _ hr'' hnd'' hT'' hTy'' hC'')

/-- Replacing an empty coupon by its vacuum on the right keeps the join partners. -/
theorem joinPartner_replace_right (hl : listOne l = false) (e : (ℕ × ℕ) × Bool) :
    joinPartner ws listOne tsrc (.comp (.tensor W (.identity y)) J) e =
      joinPartner ws listOne tsrc (.comp (.tensor W (.coupon l x y)) J) e := by
  have htgt : tgtEnds ws (Expr.tensor W (.identity y)) = tgtEnds ws (.tensor W (.coupon l x y)) := by
    simp [tgtEnds, tgtPos]
  have hj : joinPartner ws listOne tsrc (Expr.tensor W (.identity y)) e =
      joinPartner ws listOne tsrc (.tensor W (.coupon l x y)) e := by
    simp [joinPartner, hl]
  rw [joinPartner_comp, joinPartner_comp, htgt, hj]

/-- Replacing an empty coupon by its vacuum on the right keeps the links of ends. -/
theorem endLinked_replace_right (hl : listOne l = false) {a b : (ℕ × ℕ) × Bool} :
    EndLinked ws listOne tsrc (.comp (.tensor W (.identity y)) J) a b ↔
      EndLinked ws listOne tsrc (.comp (.tensor W (.coupon l x y)) J) a b := by
  have h : ∀ u e e', endPartner ws listOne tsrc (.comp (.tensor W (.identity y)) J) u e = some e' ↔
      endPartner ws listOne tsrc (.comp (.tensor W (.coupon l x y)) J) u e = some e' := by
    intro u e e'
    cases u
    · simp only [endPartner, Bool.false_eq_true, ↓reduceIte, joinPartner_replace_right (x := x) hl]
    · rfl
  exact ⟨fun hab => hab.mono fun u e e' hu => (h u e e').mp hu, fun hab => hab.mono fun u e e' hu => (h u e e').mpr hu⟩

/-- **The replacement of the second factor.** -/
theorem anchoredOn_replace_right (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : AnchoredOn ws listOne tsrc rail tl (.comp (.tensor W (.coupon l x y)) J)) :
    AnchoredOn ws listOne tsrc rail tl (.comp (.tensor W (.identity y)) J) := by
  intro e he hoff e' he' hlk hne
  have hsub : ∀ c ∈ recipeTriples (Expr.comp (.tensor W (.identity y)) J),
      c ∈ recipeTriples (Expr.comp (.tensor W (.coupon l x y)) J) := by
    intro c hc
    simp only [recipeTriples, List.append_nil, List.mem_append, List.mem_cons] at hc ⊢
    tauto
  have he2 : OccIn ws listOne (.comp (.tensor W (.coupon l x y)) J) e ∨
      e ∈ tgtEnds ws (.comp (.tensor W (.coupon l x y)) J) := he.imp (occIn_of_sub hsub) id
  have hoff2 : ∀ e'', EndLinked ws listOne tsrc (.comp (.tensor W (.coupon l x y)) J) e e'' →
      rail (letterOf ws e''.1) = false := fun e'' h => hoff e'' ((endLinked_replace_right hl).mpr h)
  have he'2 : joinPartner ws listOne tsrc (.comp (.tensor W (.coupon l x y)) J) e' = none := by
    rw [← joinPartner_replace_right hl]
    exact he'
  have hsrc : srcEnds ws (Expr.comp (.tensor W (.coupon l x y)) J) ⊆
      srcEnds ws (.comp (.tensor W (.identity y)) J) := by
    intro s hs
    simp only [srcEnds_comp, srcEnds_tensor, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inl hs
    · rw [mem_srcEnds_coupon, hx] at hs
      exact absurd hs.2.1 (Nat.not_lt_zero _)
  rcases h e he2 hoff2 e' he'2 ((endLinked_replace_right hl).mp hlk) hne with ha | hs | ht
  · have key : ∀ c ∈ recipeTriples (Expr.comp (.tensor W (.coupon l x y)) J), c = (l, x, y) ∨
        c ∈ recipeTriples (Expr.comp (.tensor W (.identity y)) J) := by
      intro c hc
      simp only [recipeTriples, List.append_nil, List.mem_append, List.mem_cons] at hc ⊢
      tauto
    rcases ha with ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩
    · rcases key c hc with rfl | hc'
      · obtain ⟨-, h2, h3, h4⟩ := h1
        simp only at h2 h3
        refine Or.inr (Or.inl ?_)
        simp only [srcEnds_comp, srcEnds_tensor, List.mem_append]
        exact Or.inr (mem_srcEnds_identity.mpr ⟨h2, h3, h4⟩)
      · exact Or.inl (Or.inl ⟨c, hc', h1⟩)
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inl ⟨c, hc', h1⟩))
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inr ⟨c, hc', h1⟩))
  · exact Or.inr (Or.inl (hsrc hs))
  · exact Or.inr (Or.inr ht)

/-- Replacing an empty coupon on the right keeps a recipe anchored. -/
theorem anchoredRecipe_replace_right (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : AnchoredRecipe ws listOne tsrc rail tl (.comp (.tensor W (.coupon l x y)) J)) :
    AnchoredRecipe ws listOne tsrc rail tl (.comp (.tensor W (.identity y)) J) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', J', rfl, hF', hJ'⟩ := wordsRel_comp hr
  obtain ⟨W', I', rfl, hW', hI'⟩ := wordsRel_tensor hF'
  obtain ⟨y', rfl, hy'⟩ := wordsRel_identity hI'
  obtain ⟨x₀, hx₀n, hx₀⟩ := exists_fresh ws' (Expr.comp (.tensor W' (.identity y')) J').addresses
  have hr'' : WordsRel ws ws' (.comp (.tensor W (.coupon l x y)) J) (.comp (.tensor W' (.coupon l x₀ y')) J') :=
    ⟨⟨hW', ⟨rfl, by rw [hx₀, hx], hy'⟩⟩, hJ'⟩
  have hnd'' : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').addresses.Nodup := by
    have hperm : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').addresses.Perm
        (x₀ :: (Expr.comp (.tensor W' (.identity y')) J').addresses) := by
      simp only [addresses, List.append_assoc, List.cons_append]
      exact List.perm_middle
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx₀n, hnd⟩)
  have hT'' : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').TablesOnce ws' listOne tsrc :=
    ⟨⟨hT.1.1, fun h' => absurd h' (by rw [hl]; decide)⟩, hT.2⟩
  have hTy'' : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').Typed ws' :=
    ⟨⟨hTy.1.1, trivial⟩, hTy.2.1, by rw [← hTy.2.2]; rfl⟩
  have hC'' : TablesContinue ws' listOne tsrc (.comp (.tensor W' (.coupon l x₀ y')) J') :=
    ⟨⟨hC.1.1, fun h' => absurd h' (by rw [hl]; decide)⟩, hC.2⟩
  exact anchoredOn_replace_right hl hltl hx₀ (h ws' _ hr'' hnd'' hT'' hTy'' hC'')

end Replace

/-! ## The rotation of a port -/

/-- **The other end of the strand from a place of the source carried by an identity is the place of the target.** -/
theorem tgt_of_identity_src {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r) {s : (ℕ × ℕ) × Bool}
    (hs : s ∈ srcEnds ws r) (hflip : (s.1, !s.2) ∈ tgtEnds ws r) {x : (ℕ × ℕ) × Bool}
    (hx : joinPartner ws listOne tsrc r x = none) (hl : EndLinked ws listOne tsrc r s x) (hne : x ≠ s) :
    x ∈ tgtEnds ws r := by
  rw [eq_of_otherEnd hnd hT hC (joinPartner_boundary ws listOne tsrc r hnd s (Or.inl hs))
    (mem_positions_of_srcEnds ws hs)
    (joinPartner_boundary ws listOne tsrc r hnd _ (Or.inr hflip)) (endLinked_flip s) (flip_ne s) hx hl hne]
  exact hflip

/-- **The rotation of the first port of a map, spelled**: the cup of the dual port word beside the identities of the
factors, the transport of the factors across the dual port word beside the identity of the port word, the map between
the identities of the two port words, and the cap of the port word beside the identities of the rest of the row and of
the port word. -/
abbrev rotSpell (Ius T' J' Irs : SymPlGH.Record.Direct.Expr) (A1 A2 A3 A4 A5 A6 : ℕ) :
    SymPlGH.Record.Direct.Expr :=
  .comp (.comp (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2)))
      (.tensor (.identity A3) (.tensor J' (.identity A4))))
    (.tensor (.cap A5) (.tensor Irs (.identity A6)))

/-- Rotating past is a rotation spelling. -/
theorem rotPastE_eq_rotSpell (e₀ a a' : ℕ) (us rs : List ℕ) (T J : SymPlGH.Record.Direct.Expr) :
    rotPastE e₀ a a' us rs T J = rotSpell (idsE e₀ us) T J (idsE e₀ rs) a' a a' a a a := rfl

section Rot

variable {Ius T' J' Irs : SymPlGH.Record.Direct.Expr} {A1 A2 A3 A4 A5 A6 n : ℕ}
  (hnd : (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6).addresses.Nodup)
  (hT : (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6).TablesOnce ws listOne tsrc)
  (hTy : (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6).Typed ws)
  (hC : TablesContinue ws listOne tsrc (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6))

include hnd hT hTy hC in
/-- **The rotation of a port keeps a map anchored** (Section 14), when the transport of the factors is fed,
its strands from the source reach a start or the target, and the places of its target after the port word reach
current arguments: a strand of the map reaching an old factor ends at the current argument of its transport, so the
snake turns back only the strands of the port word, which the identities carry to the target. -/
theorem anchoredOn_rotSpell (hIus : Fed ws listOne tsrc rail tl Ius) (hIrs : Fed ws listOne tsrc rail tl Irs)
    (hIrsS : SrcOK ws listOne tsrc rail tl Irs) (hTf : Fed ws listOne tsrc rail tl T')
    (hTs : SrcOK ws listOne tsrc rail tl T') (hTa : ArgTargets ws listOne tsrc tl T' n)
    (hJ : AnchoredOn ws listOne tsrc rail tl J') (hJo : ∀ e, ¬ OccIn ws listOne J' e)
    (hA3 : (ws.word A3).length = n) (hA24 : (ws.word A2).length = (ws.word A4).length) :
    AnchoredOn ws listOne tsrc rail tl (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6) := by
  have hF := (List.nodup_append.mp hnd).1
  have hnG := (List.nodup_append.mp hF).1
  have hnB := (List.nodup_append.mp hF).2.1
  have hnC := (List.nodup_append.mp hnd).2.1
  have hn₁ := (List.nodup_append.mp hnG).1
  have hn₂ := (List.nodup_append.mp hnG).2.1
  have hnT := (List.nodup_append.mp hn₂).1
  have hnJ4 := (List.nodup_append.mp hnB).2.1
  have hnIrs6 := (List.nodup_append.mp hnC).2.1
  -- the transport with the snake prefix is anchored
  have hAf₁ := anchoredOn_tensor hn₁ hT.1.1.1 hC.1.1.1 hIus.anchored_on (anchoredOn_cup (ws := ws) (listOne := listOne)
    (tsrc := tsrc) (rail := rail) (tl := tl) A1)
  have hAf₂ := anchoredOn_tensor hn₂ hT.1.1.2 hC.1.1.2 hTf.anchored_on (fed_identity (ws := ws) (listOne := listOne)
    (tsrc := tsrc) (rail := rail) (tl := tl) A2).anchored_on
  have hSf₂ := srcOK_tensor hn₂ hT.1.1.2 hC.1.1.2 hTs (srcOK_identity A2)
  have hAG := anchoredOn_comp_src hnG hT.1.1 hTy.1.1 hC.1.1 hAf₁ hAf₂ hSf₂.1 hSf₂.2
  -- the map between the identities of the port words
  have hAB := anchoredOn_tensor hnB hT.1.2 hC.1.2 (fed_identity (ws := ws) (listOne := listOne) (tsrc := tsrc)
    (rail := rail) (tl := tl) A3).anchored_on (anchoredOn_tensor hnJ4 hT.1.2.2 hC.1.2.2 hJ
      (fed_identity (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) (tl := tl) A4).anchored_on)
  have hBo : ∀ e, ¬ OccIn ws listOne (.tensor (.identity A3) (.tensor J' (.identity A4))) e := by
    intro e he
    rcases occIn_tensor he with h | h
    · exact not_occIn_of_triples rfl e h
    · rcases occIn_tensor h with h | h
      · exact hJo e h
      · exact not_occIn_of_triples rfl e h
  -- the snake turns back only the strands of the port word
  have hb : BounceOK ws listOne tsrc rail tl (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2)))
      (.tensor (.identity A3) (.tensor J' (.identity A4))) := by
    intro s hs t ht hjt hbounce _ x hx hl hne
    have hsB : srcEnds ws (Expr.tensor (.identity A3) (.tensor J' (.identity A4))) =
        srcEnds ws (.identity A3) ++ (srcEnds ws J' ++ srcEnds ws (.identity A4)) := rfl
    have htB : ∀ y, y ∈ tgtEnds ws (.identity A3) ∨ y ∈ tgtEnds ws (.identity A4) →
        y ∈ tgtEnds ws (.tensor (.identity A3) (.tensor J' (.identity A4))) := by
      intro y hy
      simp only [tgtEnds_tensor, List.mem_append]
      tauto
    rcases List.mem_append.mp (hsB ▸ hs) with hs3 | hs'
    · obtain ⟨h1, h2, h3⟩ := mem_srcEnds_identity.mp hs3
      exact Or.inr (Or.inr (tgt_of_identity_src hnB hT.1.2 hC.1.2 hs
        (htB _ (Or.inl (mem_tgtEnds_identity.mpr ⟨h1, h2, by simp [h3]⟩))) hx hl hne))
    rcases List.mem_append.mp hs' with hsJ | hs4
    swap
    · obtain ⟨h1, h2, h3⟩ := mem_srcEnds_identity.mp hs4
      exact Or.inr (Or.inr (tgt_of_identity_src hnB hT.1.2 hC.1.2 hs
        (htB _ (Or.inr (mem_tgtEnds_identity.mpr ⟨h1, h2, by simp [h3]⟩))) hx hl hne))
    exfalso
    obtain ⟨t', ht', ht'ne, ht'l⟩ := hbounce
    -- the index of the facing place
    have hjt' : joinPartner ws listOne tsrc (.comp (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2)))
        (.tensor (.identity A3) (.tensor J' (.identity A4)))) t =
        (srcEnds ws (.tensor (.identity A3) (.tensor J' (.identity A4))))[(tgtEnds ws (.comp (.tensor Ius (.cup A1))
          (.tensor T' (.identity A2)))).idxOf t]? := by
      rw [joinPartner_comp, joinPartner_boundary ws listOne tsrc _ hnG t (Or.inr ht), Option.orElse_none,
        joinPartner_eq_none_of_not_mem ws listOne tsrc
          (fun h => disjoint_positions_append ws hF (mem_positions_of_tgtEnds ws ht) h),
        Option.orElse_none]
      simp only [ht, ↓reduceIte]
    rw [hjt'] at hjt
    have hklt := List.idxOf_lt_length_of_mem ht
    set k := (tgtEnds ws (Expr.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2)))).idxOf t with hkdef
    have htk : (tgtEnds ws (Expr.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))))[k]? = some t := by
      rw [List.getElem?_eq_getElem hklt, List.getElem_idxOf hklt]
    -- the facing place lies in the transport, after the port word
    have hlen3 : (srcEnds ws (.identity A3)).length = n := by rw [length_srcEnds]; simpa [Expr.src] using hA3
    have hkge : n ≤ k := by
      by_contra hlt
      rw [Nat.not_le] at hlt
      rw [hsB, List.getElem?_append_left (by omega), srcEnds_identity_get (by omega), Option.some.injEq] at hjt
      subst hjt
      have hp : (A3, k) ∈ positions ws (.tensor J' (.identity A4)) := by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp (mem_positions_of_srcEnds ws hsJ)
        exact List.mem_flatMap.mpr ⟨a, by simp only [addresses, List.mem_append]; exact Or.inl ha, hxa⟩
      have hk3 : k < (ws.word A3).length := by omega
      exact disjoint_positions_append ws hnB (List.mem_flatMap.mpr ⟨A3, by simp [addresses],
        (mem_posWord ws).mpr ⟨rfl, hk3⟩⟩) hp
    have hklt' : k < n + (srcEnds ws J').length := by
      by_contra hge
      rw [Nat.not_lt] at hge
      have hk4 : k - (n + (srcEnds ws J').length) < (ws.word A4).length := by
        have := (List.getElem?_eq_some_iff.mp hjt).1
        rw [hsB, List.length_append, List.length_append, hlen3, length_srcEnds (.identity A4)] at this
        simp only [Expr.src] at this
        omega
      rw [hsB, List.getElem?_append_right (by omega), hlen3, List.getElem?_append_right (by omega),
        show k - n - (srcEnds ws J').length = k - (n + (srcEnds ws J').length) by omega, srcEnds_identity_get hk4,
        Option.some.injEq] at hjt
      subst hjt
      have hpJ := mem_positions_of_srcEnds ws hsJ
      exact disjoint_positions_append ws hnJ4 hpJ (List.mem_flatMap.mpr ⟨A4, by simp [addresses],
        (mem_posWord ws).mpr ⟨rfl, hk4⟩⟩)
    have hmid := length_mid (ws := ws) hTy.1
    have hkT : k < (tgtEnds ws T').length := by
      rw [tgtEnds_comp, tgtEnds_tensor, List.length_append, length_tgtEnds (.identity A2), hsB, List.length_append,
        List.length_append, hlen3, length_srcEnds (.identity A4)] at hmid
      simp only [Expr.tgt, Expr.src, hA24] at hmid
      omega
    have htT : (tgtEnds ws T')[k]? = some t := by
      rw [tgtEnds_comp, tgtEnds_tensor_get_left hkT] at htk
      exact htk
    obtain ⟨m, hmA, hmfree, hml⟩ := hTa k t hkge htT
    have hsub : ∀ c ∈ recipeTriples T',
        c ∈ recipeTriples (Expr.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) :=
      fun c hc => sub_comp_right _ _ c (sub_tensor_left _ _ c hc)
    have hml' := hml.tensor_left (g := .identity A2) |>.comp_right (f := .tensor Ius (.cup A1)) hnG
    have hmG : joinPartner ws listOne tsrc (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) m = none := by
      rw [joinPartner_lift_transportArg hnT hnG hsub hmA]
      exact hmfree
    have hmt : m ∉ tgtEnds ws (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) := by
      obtain ⟨c, hc, -, h1, -, h3⟩ := hmA
      exact (insideEnd_not_boundary ws _ hnG c (hsub c hc) m (Or.inr ⟨h1, h3⟩)).2
    have := eq_of_otherEnd hnG hT.1.1 hC.1.1 (joinPartner_boundary ws listOne tsrc _ hnG t (Or.inr ht))
      (mem_positions_of_tgtEnds ws ht) hmG hml' (fun h => hmt (h ▸ ht))
      (joinPartner_boundary ws listOne tsrc _ hnG t' (Or.inr ht')) ht'l ht'ne
    exact hmt (this ▸ ht')
  have hAF := anchoredOn_comp_bounce hF hT.1 hTy.1 hC.1 hAG hAB hBo hb
  -- the cap of the port word
  have hAC := (fed_tensor hnC hT.2 hC.2 (fed_cap (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail)
    (tl := tl) A5) (fed_tensor hnIrs6 hT.2.2 hC.2.2 hIrs (fed_identity A6))).anchored_on
  have hSC := srcOK_tensor hnC hT.2 hC.2 (srcOK_cap A5) (srcOK_tensor hnIrs6 hT.2.2 hC.2.2 hIrsS (srcOK_identity A6))
  exact anchoredOn_comp_src hnd hT hTy hC hAF hAC hSC.1 hSC.2

end Rot

/-- **Every spelling of the rotation of a port of an anchored map is anchored** (Section 14). -/
theorem anchoredRecipe_rotSpell {Ius T J Irs : SymPlGH.Record.Direct.Expr} {A1 A2 A3 A4 A5 A6 : ℕ}
    (hIus : FedRecipe ws listOne tsrc rail tl Ius) (hIrs : FedRecipe ws listOne tsrc rail tl Irs)
    (hIrsS : SrcOKRecipe ws listOne tsrc rail tl Irs) (hTf : FedRecipe ws listOne tsrc rail tl T)
    (hTs : SrcOKRecipe ws listOne tsrc rail tl T) (hTa : ArgTargetsRecipe ws listOne tsrc tl T (ws.word A3).length)
    (hJ : AnchoredRecipe ws listOne tsrc rail tl J) (hJo : OccEmpty ws listOne J)
    (hA24 : (ws.word A2).length = (ws.word A4).length) :
    AnchoredRecipe ws listOne tsrc rail tl (rotSpell Ius T J Irs A1 A2 A3 A4 A5 A6) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', C', rfl, hF', hC'⟩ := wordsRel_comp hr
  obtain ⟨G', B', rfl, hG', hB'⟩ := wordsRel_comp hF'
  obtain ⟨f₁', f₂', rfl, hf₁', hf₂'⟩ := wordsRel_comp hG'
  obtain ⟨Ius', cup', rfl, hIus', hcup'⟩ := wordsRel_tensor hf₁'
  obtain ⟨A1', rfl, -⟩ := wordsRel_cup hcup'
  obtain ⟨T', id₂, rfl, hT', hid₂⟩ := wordsRel_tensor hf₂'
  obtain ⟨A2', rfl, hA2'⟩ := wordsRel_identity hid₂
  obtain ⟨id₃, JI, rfl, hid₃, hJI⟩ := wordsRel_tensor hB'
  obtain ⟨A3', rfl, hA3'⟩ := wordsRel_identity hid₃
  obtain ⟨J', id₄, rfl, hJ', hid₄⟩ := wordsRel_tensor hJI
  obtain ⟨A4', rfl, hA4'⟩ := wordsRel_identity hid₄
  obtain ⟨cap', IR, rfl, hcap', hIR⟩ := wordsRel_tensor hC'
  obtain ⟨A5', rfl, -⟩ := wordsRel_cap hcap'
  obtain ⟨Irs', id₆, rfl, hIrs', hid₆⟩ := wordsRel_tensor hIR
  obtain ⟨A6', rfl, -⟩ := wordsRel_identity hid₆
  have hF := (List.nodup_append.mp hnd).1
  have hnG := (List.nodup_append.mp hF).1
  have hnB := (List.nodup_append.mp hF).2.1
  have hnC := (List.nodup_append.mp hnd).2.1
  have hn₁ := (List.nodup_append.mp hnG).1
  have hn₂ := (List.nodup_append.mp hnG).2.1
  have hnJ4 := (List.nodup_append.mp hnB).2.1
  have hnIrs6 := (List.nodup_append.mp hnC).2.1
  exact anchoredOn_rotSpell (n := (ws.word A3).length) hnd hT hTy hC
    (hIus ws' Ius' hIus' (List.nodup_append.mp hn₁).1 hT.1.1.1.1 hTy.1.1.1.1 hC.1.1.1.1)
    (hIrs ws' Irs' hIrs' (List.nodup_append.mp hnIrs6).1 hT.2.2.1 hTy.2.1.2.1 hC.2.2.1)
    (hIrsS ws' Irs' hIrs' (List.nodup_append.mp hnIrs6).1 hT.2.2.1 hTy.2.1.2.1 hC.2.2.1)
    (hTf ws' T' hT' (List.nodup_append.mp hn₂).1 hT.1.1.2.1 hTy.1.1.2.1.1 hC.1.1.2.1)
    (hTs ws' T' hT' (List.nodup_append.mp hn₂).1 hT.1.1.2.1 hTy.1.1.2.1.1 hC.1.1.2.1)
    (hTa ws' T' hT' (List.nodup_append.mp hn₂).1 hT.1.1.2.1 hTy.1.1.2.1.1 hC.1.1.2.1)
    (hJ ws' J' hJ' (List.nodup_append.mp hnJ4).1 hT.1.2.2.1 hTy.1.2.1.2.1 hC.1.2.2.1)
    (not_occIn_of_empty (OccEmpty.of_wordsRel hJ' hJo)) (by rw [hA3']) (by rw [hA2', hA4', hA24])

/-! ## The cap of two ports and the juxtaposition of two nodes -/

/-- **The cap of two adjacent ports keeps a map anchored**: the strands of the cap from its source reach its source
or its target. -/
theorem anchoredRecipe_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr}
    (hJ : AnchoredRecipe ws listOne tsrc rail tl J) :
    AnchoredRecipe ws listOne tsrc rail tl (capAtE e₀ a' ls rs J) :=
  anchoredRecipe_comp_src hJ
    (fedRecipe_tensor (fedRecipe_idsE e₀ ls)
      (fedRecipe_tensor (fedRecipe_cap a') (fedRecipe_idsE e₀ rs))).anchored_recipe
    (srcOKRecipe_tensor (srcOKRecipe_idsE e₀ ls) (srcOKRecipe_tensor (srcOKRecipe_cap a') (srcOKRecipe_idsE e₀ rs)))

/-- **The juxtaposition of two anchored maps fed by a fed normalization is anchored.** -/
theorem anchoredRecipe_normTensor {N J₁ J₂ : SymPlGH.Record.Direct.Expr} (hN : FedRecipe ws listOne tsrc rail tl N)
    (h₁ : AnchoredRecipe ws listOne tsrc rail tl J₁) (h₂ : AnchoredRecipe ws listOne tsrc rail tl J₂) :
    AnchoredRecipe ws listOne tsrc rail tl (.comp N (.tensor J₁ J₂)) :=
  anchoredRecipe_comp hN (anchoredRecipe_tensor h₁ h₂)


end Expr

end SymPlGH.Record.Direct
