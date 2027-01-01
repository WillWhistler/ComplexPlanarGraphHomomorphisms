module

public import SymPlGH.Even.Direct.RecipeAnchorsRecipe
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# The strands of a recipe read only the words at its addresses

See Section 9.

The ends of a recipe, their partners, its typing and the continuations of its tables read the word program only at
the addresses of the recipe (`Expr.joinPartner_congr`, `Expr.typed_congr`, …). So two programs agreeing there give
one anchoring (`Expr.anchoredOn_congr`). A program extended by empty words and one word read at a fresh address agrees
with the program off that address (`Expr.word_extend_ne`); this places a spelling of a recipe at a fresh address with a
given word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws ws' : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {tl : ℕ}

/-- **Two programs agreeing at the addresses of a recipe.** -/
def WordsAgree (ws ws' : WordProgram) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ a ∈ r.addresses, ws'.word a = ws.word a

/-- Agreeing words for a composite agree for its left factor. -/
theorem WordsAgree.left {f g : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' (.comp f g)) :
    WordsAgree ws ws' f :=
  fun a ha => h a (List.mem_append_left _ ha)

/-- Agreeing words for a composite agree for its right factor. -/
theorem WordsAgree.right {f g : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' (.comp f g)) :
    WordsAgree ws ws' g :=
  fun a ha => h a (List.mem_append_right _ ha)

/-- Agreeing words for a tensor agree for its left factor. -/
theorem WordsAgree.left' {f g : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' (.tensor f g)) :
    WordsAgree ws ws' f :=
  fun a ha => h a (List.mem_append_left _ ha)

/-- Agreeing words for a tensor agree for its right factor. -/
theorem WordsAgree.right' {f g : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' (.tensor f g)) :
    WordsAgree ws ws' g :=
  fun a ha => h a (List.mem_append_right _ ha)

/-- The positions of an address depend only on its word. -/
theorem posWord_congr {a : ℕ} (h : ws'.word a = ws.word a) : posWord ws' a = posWord ws a := by
  simp [posWord, h]

/-- The source positions depend only on the words at the addresses. -/
theorem srcPos_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r → srcPos ws' r = srcPos ws r
  | .coupon _ s _, h => by simp only [srcPos, posWord_congr (h s (by simp [addresses]))]
  | .identity w, h => by simp only [srcPos, posWord_congr (h w (by simp [addresses]))]
  | .cup _, _ => rfl
  | .cap w, h => by simp only [srcPos, posWord_congr (h w (by simp [addresses]))]
  | .comp f _, h => srcPos_congr f h.left
  | .tensor f g, h => by simp only [srcPos, srcPos_congr f h.left', srcPos_congr g h.right']

/-- The target positions depend only on the words at the addresses. -/
theorem tgtPos_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r → tgtPos ws' r = tgtPos ws r
  | .coupon _ _ t, h => by simp only [tgtPos, posWord_congr (h t (by simp [addresses]))]
  | .identity w, h => by simp only [tgtPos, posWord_congr (h w (by simp [addresses]))]
  | .cup w, h => by simp only [tgtPos, posWord_congr (h w (by simp [addresses]))]
  | .cap _, _ => rfl
  | .comp _ g, h => tgtPos_congr g h.right
  | .tensor f g, h => by simp only [tgtPos, tgtPos_congr f h.left', tgtPos_congr g h.right']

/-- The target ends depend only on the words at the addresses. -/
theorem tgtEnds_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) : tgtEnds ws' r = tgtEnds ws r := by
  unfold tgtEnds
  rw [tgtPos_congr r h]

/-- The source ends depend only on the words at the addresses. -/
theorem srcEnds_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) : srcEnds ws' r = srcEnds ws r :=
  srcPos_congr r h

/-- The positions depend only on the words at the addresses. -/
theorem positions_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) :
    positions ws' r = positions ws r :=
  List.flatMap_congr fun a ha => posWord_congr (h a ha)

/-- The join partners depend only on the words at the addresses. -/
theorem joinPartner_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r →
    ∀ e, joinPartner ws' listOne tsrc r e = joinPartner ws listOne tsrc r e
  | .coupon l s t, h, e => by
      simp only [joinPartner, h s (by simp [addresses]), h t (by simp [addresses])]
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, h, e => by
      simp only [joinPartner, joinPartner_congr f h.left e, joinPartner_congr g h.right e, tgtEnds_congr h.left,
        srcEnds_congr h.right]
  | .tensor f g, h, e => by simp only [joinPartner, joinPartner_congr f h.left' e, joinPartner_congr g h.right' e]

/-- Linking of ends depends only on the words at the addresses. -/
theorem endLinked_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) {a b : (ℕ × ℕ) × Bool} :
    EndLinked ws' listOne tsrc r a b ↔ EndLinked ws listOne tsrc r a b := by
  have hp : (fun e e' => ∃ u, endPartner ws' listOne tsrc r u e = some e') =
      fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e' := by
    funext e e'
    refine propext ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩
    · cases u
      · simpa [endPartner, joinPartner_congr r h e] using hu
      · exact hu
    · cases u
      · simpa [endPartner, joinPartner_congr r h e] using hu
      · exact hu
  unfold EndLinked
  rw [hp]

/-- The letter at a position depends only on the words at the addresses. -/
theorem letterOf_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) {x : ℕ × ℕ}
    (hx : x ∈ positions ws r) : letterOf ws' x = letterOf ws x := by
  unfold letterOf
  rw [h x.1 (addr_of_mem_positions ws hx)]

/-- Occurrence inputs depend only on the words at the addresses. -/
theorem occIn_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) {e : (ℕ × ℕ) × Bool} :
    OccIn ws' listOne r e ↔ OccIn ws listOne r e := by
  constructor <;> rintro ⟨c, hc, h1, h2, h3, h4⟩ <;>
    refine ⟨c, hc, h1, h2, ?_, h4⟩ <;> [rw [← h c.2.1 (recipeTriples_addresses r c hc).1]; rw [h c.2.1
      (recipeTriples_addresses r c hc).1]] <;> exact h3

/-- Anchor ends depend only on the words at the addresses. -/
theorem anchorEnd_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r) {e : (ℕ × ℕ) × Bool} :
    AnchorEnd ws' listOne tl r e ↔ AnchorEnd ws listOne tl r e := by
  have h1 : ∀ c ∈ recipeTriples r, ws'.word c.2.1 = ws.word c.2.1 := fun c hc =>
    h c.2.1 (recipeTriples_addresses r c hc).1
  have h2 : ∀ c ∈ recipeTriples r, ws'.word c.2.2 = ws.word c.2.2 := fun c hc =>
    h c.2.2 (recipeTriples_addresses r c hc).2
  constructor
  · rintro (⟨c, hc, a⟩ | ⟨c, hc, a⟩ | ⟨c, hc, a⟩)
    · exact Or.inl ⟨c, hc, by rw [← h2 c hc]; exact a⟩
    · exact Or.inr (Or.inl ⟨c, hc, by rw [← h2 c hc]; exact a⟩)
    · exact Or.inr (Or.inr ⟨c, hc, by rw [← h1 c hc]; exact a⟩)
  · rintro (⟨c, hc, a⟩ | ⟨c, hc, a⟩ | ⟨c, hc, a⟩)
    · exact Or.inl ⟨c, hc, by rw [h2 c hc]; exact a⟩
    · exact Or.inr (Or.inl ⟨c, hc, by rw [h2 c hc]; exact a⟩)
    · exact Or.inr (Or.inr ⟨c, hc, by rw [h1 c hc]; exact a⟩)

/-- **The anchoring of a recipe reads only the words at its addresses.** -/
theorem anchoredOn_congr {r : SymPlGH.Record.Direct.Expr} (h : WordsAgree ws ws' r)
    (hA : AnchoredOn ws listOne tsrc rail tl r) : AnchoredOn ws' listOne tsrc rail tl r := by
  intro e he hoff e' he' hl hne
  have he₀ : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r := by
    rcases he with he | he
    · exact Or.inl ((occIn_congr h).mp he)
    · exact Or.inr (by rw [← tgtEnds_congr h]; exact he)
  have hoff₀ : ∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false := by
    intro e'' hl''
    have hp := mem_positions_of_endLinked hl'' (positions_of_needy he₀)
    rw [← letterOf_congr h hp]
    exact hoff e'' ((endLinked_congr h).mpr hl'')
  rcases hA e he₀ hoff₀ e' (by rw [← joinPartner_congr r h]; exact he') ((endLinked_congr h).mp hl) hne with
    h₁ | h₁ | ⟨h₁, h₂⟩
  · exact Or.inl ((anchorEnd_congr h).mpr h₁)
  · exact Or.inr (Or.inl (by rw [srcEnds_congr h]; exact h₁))
  · exact Or.inr (Or.inr ⟨by rw [tgtEnds_congr h]; exact h₁, by rw [tgtEnds_congr h]; exact h₂⟩)

/-- The source and target depend only on the words at the addresses. -/
theorem src_tgt_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r →
    r.src ws' = r.src ws ∧ r.tgt ws' = r.tgt ws
  | .coupon _ s t, h => ⟨h s (by simp [addresses]), h t (by simp [addresses])⟩
  | .identity w, h => ⟨h w (by simp [addresses]), h w (by simp [addresses])⟩
  | .cup w, h => ⟨rfl, by simp only [Expr.tgt, h w (by simp [addresses])]⟩
  | .cap w, h => ⟨by simp only [Expr.src, h w (by simp [addresses])], rfl⟩
  | .comp f g, h => ⟨(src_tgt_congr f h.left).1, (src_tgt_congr g h.right).2⟩
  | .tensor f g, h => ⟨by simp only [Expr.src, (src_tgt_congr f h.left').1, (src_tgt_congr g h.right').1],
      by simp only [Expr.tgt, (src_tgt_congr f h.left').2, (src_tgt_congr g h.right').2]⟩

/-- Typing depends only on the words at the addresses. -/
theorem typed_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r → (r.Typed ws' ↔ r.Typed ws)
  | .coupon _ _ _, _ => Iff.rfl
  | .identity _, _ => Iff.rfl
  | .cup _, _ => Iff.rfl
  | .cap _, _ => Iff.rfl
  | .comp f g, h => by
      simp only [Expr.Typed, typed_congr f h.left, typed_congr g h.right, (src_tgt_congr f h.left).2,
        (src_tgt_congr g h.right).1]
  | .tensor f g, h => by simp only [Expr.Typed, typed_congr f h.left', typed_congr g h.right']

/-- Using each table once depends only on the words at the addresses. -/
theorem tablesOnce_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r →
    (r.TablesOnce ws' listOne tsrc ↔ r.TablesOnce ws listOne tsrc)
  | .coupon _ s t, h => by
      simp only [TablesOnce, h s (by simp [addresses]), h t (by simp [addresses])]
  | .identity _, _ => Iff.rfl
  | .cup _, _ => Iff.rfl
  | .cap _, _ => Iff.rfl
  | .comp f g, h => by simp only [TablesOnce, tablesOnce_congr f h.left, tablesOnce_congr g h.right]
  | .tensor f g, h => by simp only [TablesOnce, tablesOnce_congr f h.left', tablesOnce_congr g h.right']

/-- The continuation of tables depends only on the words at the addresses. -/
theorem tablesContinue_congr : ∀ r : SymPlGH.Record.Direct.Expr, WordsAgree ws ws' r →
    (TablesContinue ws' listOne tsrc r ↔ TablesContinue ws listOne tsrc r)
  | .coupon _ s t, h => by
      simp only [TablesContinue, letterOf, h s (by simp [addresses]), h t (by simp [addresses])]
  | .identity _, _ => Iff.rfl
  | .cup _, _ => Iff.rfl
  | .cap _, _ => Iff.rfl
  | .comp f g, h => by simp only [TablesContinue, tablesContinue_congr f h.left, tablesContinue_congr g h.right]
  | .tensor f g, h => by
      simp only [TablesContinue, tablesContinue_congr f h.left', tablesContinue_congr g h.right']

/-! ## A word at a fresh address -/

/-- Empty words appended to a program read the empty word. -/
theorem word_pad (ws : WordProgram) : ∀ (p a : ℕ), ws.length ≤ a →
    (ws ++ List.replicate p WordNode.empty).word a = []
  | 0, a, ha => by simpa using WordProgram.word_of_le ws ha
  | p + 1, a, ha => by
      rw [List.replicate_succ', ← List.append_assoc]
      rcases Nat.lt_or_ge a (ws.length + p) with h | h
      · rw [WordProgram.word_append _ _ (by simpa using h)]
        exact word_pad ws p a ha
      · rcases Nat.eq_or_lt_of_le h with h | h
        · rw [← h, show ws.length + p = (ws ++ List.replicate p WordNode.empty).length by simp]
          exact WordProgram.word_snoc_empty _
        · exact WordProgram.word_of_le _ (by simp; omega)

/-- The padded program agrees with the program everywhere. -/
theorem word_pad_eq (ws : WordProgram) (p a : ℕ) : (ws ++ List.replicate p WordNode.empty).word a = ws.word a := by
  rcases Nat.lt_or_ge a ws.length with h | h
  · exact WordProgram.word_append ws _ h
  · rw [word_pad ws p a h, WordProgram.word_of_le ws h]

/-- **A program extended by empty words and one node at a fresh address** agrees with the program off that address,
and reads the node there on the words of the program. -/
theorem word_extend (ws : WordProgram) (p : ℕ) (n : WordNode ℕ ℕ) :
    (ws ++ List.replicate p WordNode.empty ++ [n]).word (ws.length + p) = n.read ws.word ∧
      ∀ a, a ≠ ws.length + p → (ws ++ List.replicate p WordNode.empty ++ [n]).word a = ws.word a := by
  have hlen : (ws ++ List.replicate p WordNode.empty).length = ws.length + p := by simp
  refine ⟨?_, fun a ha => ?_⟩
  · rw [← hlen, WordProgram.word_snoc']
    congr 1
    funext i
    exact word_pad_eq ws p i
  · rcases Nat.lt_or_ge a (ws.length + p) with h | h
    · rw [WordProgram.word_append _ _ (by rw [hlen]; exact h)]
      exact word_pad_eq ws p a
    · rw [WordProgram.word_of_le _ (by simp; omega), WordProgram.word_of_le ws (by omega)]

end Expr

end SymPlGH.Record.Direct
