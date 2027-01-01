module

public import SymPlGH.Even.Direct.Route.RouteWordRep
public import SymPlGH.Even.Direct.Route.RouteReadRep
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups

/-!
# The typed images of the word nodes have line letters

Lemma 14.37, at the lifts of the letters (Section 14).

An untyped expression whose letters are lines at every lift (`LineL`) has a typed image of line letters at every right
lift (`lineExpr_typedImage_of_lineL`): its coupons, identities and readers are typed at lifts of its letters. The read
cups and caps of a word and the identities have only the letters of their input and output words, so their letters are
lines at every lift when those of their port words are (`lineL_readCup`, `lineL_readCap`, `lineL_id`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lines

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} (M : MoritaLines RT laws) {n : ℕ}
  {S : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters RT n H)

/-- **The letters of an untyped expression are lines at every lift.** -/
def LineL : ∀ {u v : List (Fin n)}, SymPlGH.Evaluation.Odd.Record.Expr S u v → Prop
  | _, _, .coupon k => ∀ a ∈ S.input k ++ S.output k, ∀ l : H, M.isLine (T.lo l a)
  | _, _, .id w => ∀ a ∈ w, ∀ l : H, M.isLine (T.lo l a)
  | _, _, .read a => ∀ l : H, M.isLine (T.lo l a)
  | _, _, .comp f g => LineL f ∧ LineL g
  | _, _, .tensor f g => LineL f ∧ LineL g

variable {M T}

/-- A letter of a typed word is the typed letter of a letter of the word at some lift. -/
theorem exists_of_mem_word : ∀ (w : List (Fin n)) (l : H) (x : Fin RT.letters), x ∈ T.word w l →
    ∃ (l' : H) (a : Fin n), a ∈ w ∧ x = T.lo l' a
  | [], _, _, hx => absurd hx List.not_mem_nil
  | a :: w, l, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨l, a, List.mem_cons_self, rfl⟩
      · obtain ⟨l', b, hb, rfl⟩ := exists_of_mem_word w _ x hx
        exact ⟨l', b, List.mem_cons_of_mem a hb, rfl⟩

/-- An expression rewritten along equalities of its words has the same line letters. -/
theorem lineExpr_castExpr {u v u' v' : List (Fin RT.letters)} (hu : u = u') (hv : v = v')
    (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v) :
    LineExpr M (Bend.castExpr hu hv e) ↔ LineExpr M e := by
  subst hu hv
  rfl

variable {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- **An untyped expression whose letters are lines at every lift has a typed image of line letters.** -/
theorem lineExpr_typedImage_of_lineL : ∀ (ρ : H) {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ e), LineL M T e →
      LineExpr M (LiftedLetters.typedImage I ρ e hU)
  | ρ, _, _, .coupon k, _, h => by
      show LineExpr M (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))
      rw [lineExpr_castExpr]
      intro b hb
      rw [I.input ρ k, I.output ρ k] at hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨l', a, ha, rfl⟩ := exists_of_mem_word _ _ b hb
        exact h a (List.mem_append_left _ ha) l'
      · obtain ⟨l', a, ha, rfl⟩ := exists_of_mem_word _ _ b hb
        exact h a (List.mem_append_right _ ha) l'
  | ρ, _, _, .id w, _, h => by
      intro b hb
      obtain ⟨l', a, ha, rfl⟩ := exists_of_mem_word _ _ b hb
      exact h a ha l'
  | ρ, _, _, .read a, _, h => h _
  | ρ, _, _, .comp f g, hU, h =>
      ⟨lineExpr_typedImage_of_lineL ρ f hU.1 h.1, lineExpr_typedImage_of_lineL ρ g hU.2 h.2⟩
  | ρ, _, _, .tensor (v' := v') f g, hU, h => by
      show LineExpr M (Bend.castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f hU.1) (LiftedLetters.typedImage I ρ g hU.2)))
      rw [lineExpr_castExpr]
      exact ⟨lineExpr_typedImage_of_lineL _ f hU.1 h.1, lineExpr_typedImage_of_lineL ρ g hU.2 h.2⟩

end Lines

section Words

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}

/-- An expression retyped at its source has the line letters of the expression. -/
theorem lineL_castSource {u u' v : List (Fin R₀.letters)} (h : u = u') (e : OExpr R₀.signature u v) :
    LineL M T (castSource h e) ↔ LineL M T e := by
  subst h
  rfl

/-- An expression retyped at its target has the line letters of the expression. -/
theorem lineL_castTarget {u v v' : List (Fin R₀.letters)} (h : v = v') (e : OExpr R₀.signature u v) :
    LineL M T (castTarget h e) ↔ LineL M T e := by
  subst h
  rfl

/-- **A layer of readers has line letters at every lift when its word does.** -/
theorem lineL_readsOn : ∀ ls : List (Fin R₀.letters), (∀ a ∈ ls, ∀ l : H, M.isLine (T.lo l a)) →
    LineL M T (readsOn (S := R₀.signature) ls)
  | [], _ => fun _ ha => absurd ha List.not_mem_nil
  | a :: w, h => ⟨h a List.mem_cons_self, lineL_readsOn w fun b hb => h b (List.mem_cons_of_mem a hb)⟩

variable (lo : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a))

/-- The genuine cup of a letter has line letters at every lift when the letter and its dual do. -/
theorem lineL_letterCupOf (a : Letter) (h₁ : ∀ l : H, M.isLine (T.lo l (lo a)))
    (h₂ : ∀ l : H, M.isLine (T.lo l (lo (dualLetter a)))) : LineL M T (letterCupOf lo hd₀ a) := by
  unfold letterCupOf
  rw [lineL_castTarget, lineL_castSource]
  intro b hb l
  rw [datumCup_input, datumCup_output, List.nil_append] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h₁ l
  · rw [List.mem_singleton.mp hb, ← hd₀]
    exact h₂ l

/-- The genuine cap of a letter has line letters at every lift when the letter and its dual do. -/
theorem lineL_letterCapOf (a : Letter) (h₁ : ∀ l : H, M.isLine (T.lo l (lo a)))
    (h₂ : ∀ l : H, M.isLine (T.lo l (lo (dualLetter a)))) : LineL M T (letterCapOf lo hd₀ a) := by
  unfold letterCapOf
  rw [lineL_castTarget, lineL_castSource]
  intro b hb l
  rw [datumCap_input, datumCap_output, List.append_nil] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · rw [← hd₀]
    exact h₂ l
  · rw [List.mem_singleton.mp hb]
    exact h₁ l

/-- **The genuine cup of a word has line letters at every lift when its letters and their duals do.** -/
theorem lineL_wordCup : ∀ w : Word,
    (∀ x ∈ w, ∀ l : H, M.isLine (T.lo l (lo x)) ∧ M.isLine (T.lo l (lo (dualLetter x)))) →
    LineL M T (wordCup lo (letterCupOf lo hd₀) w)
  | [], _ => fun _ ha => absurd ha List.not_mem_nil
  | a :: w, h => by
      rw [wordCup, lineL_castTarget]
      have ha := h a List.mem_cons_self
      refine ⟨lineL_letterCupOf lo hd₀ a (fun l => (ha l).1) (fun l => (ha l).2), ⟨⟨?_, ?_⟩, ?_⟩⟩
      · intro b hb l
        rw [List.mem_singleton.mp hb]
        exact (ha l).1
      · exact lineL_wordCup w fun x hx => h x (List.mem_cons_of_mem a hx)
      · intro b hb l
        rw [List.mem_singleton.mp hb]
        exact (ha l).2

/-- **The genuine cap of a word has line letters at every lift when its letters and their duals do.** -/
theorem lineL_wordCap : ∀ w : Word,
    (∀ x ∈ w, ∀ l : H, M.isLine (T.lo l (lo x)) ∧ M.isLine (T.lo l (lo (dualLetter x)))) →
    LineL M T (wordCap lo (letterCapOf lo hd₀) w)
  | [], _ => fun _ ha => absurd ha List.not_mem_nil
  | a :: w, h => by
      rw [wordCap, lineL_castSource]
      have ha := h a List.mem_cons_self
      have hw : ∀ x ∈ w, ∀ l : H, M.isLine (T.lo l (lo x)) ∧ M.isLine (T.lo l (lo (dualLetter x))) :=
        fun x hx => h x (List.mem_cons_of_mem a hx)
      refine ⟨⟨⟨?_, lineL_letterCapOf lo hd₀ a (fun l => (ha l).1) (fun l => (ha l).2)⟩, ?_⟩, ?_⟩
      · intro b hb l
        simp only [WordNode.dualWord, List.map_reverse, List.mem_reverse, List.map_map, List.mem_map,
          Function.comp] at hb
        obtain ⟨x, hx, rfl⟩ := hb
        exact (hw x hx l).2
      · intro b hb l
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact (hw x hx l).1
      · rw [lineL_castSource]
        exact lineL_wordCap w hw

/-- **The read cup of a word has line letters at every lift when its letters and their duals do.** -/
theorem lineL_readCup (w : Word)
    (h : ∀ x ∈ w, ∀ l : H, M.isLine (T.lo l (lo x)) ∧ M.isLine (T.lo l (lo (dualLetter x)))) :
    LineL M T (readCup lo (letterCupOf lo hd₀) w) := by
  refine ⟨lineL_wordCup lo hd₀ w h, lineL_readsOn _ fun b hb l => ?_⟩
  simp only [List.map_append, List.mem_append, WordNode.dualWord, List.map_reverse, List.mem_reverse, List.map_map,
    List.mem_map, Function.comp] at hb
  rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (h x hx l).1
  · exact (h x hx l).2

/-- **The read cap of a word has line letters at every lift when its letters and their duals do.** -/
theorem lineL_readCap (w : Word)
    (h : ∀ x ∈ w, ∀ l : H, M.isLine (T.lo l (lo x)) ∧ M.isLine (T.lo l (lo (dualLetter x)))) :
    LineL M T (readCap lo (letterCapOf lo hd₀) w) := by
  refine ⟨lineL_readsOn _ fun b hb l => ?_, lineL_wordCap lo hd₀ w h⟩
  simp only [List.map_append, List.mem_append, WordNode.dualWord, List.map_reverse, List.mem_reverse, List.map_map,
    List.mem_map, Function.comp] at hb
  rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (h x hx l).2
  · exact (h x hx l).1

end Words

section WordNodes

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)

/-- **The typed image of an identity, a read cup or a read cap has line letters** at every right lift when the letters
of its input and output words are lines at every lift. -/
theorem lineExpr_typedImage_portNode {c : CExpr R₀.signature}
    (hc : (∃ w, c = .identity w) ∨ (∃ w, c = .cup w) ∨ (∃ w, c = .cap w)) {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c = some (E, ps)) (ρ : H)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2)
    (hlu : ∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) (hlv : ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a)) :
    LineExpr M (LiftedLetters.typedImage I ρ E.2.2 hU) := by
  refine lineExpr_typedImage_of_lineL I ρ _ hU ?_
  rcases hc with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · simp only [CExpr.expandVars, datumExpansion, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact fun a ha l => hlu l a ha
  · simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    refine lineL_readCup lo₀ hd₀ _ fun x hx l => ⟨hlv l _ ?_, hlv l _ ?_⟩
    · exact List.mem_map_of_mem (List.mem_append_left _ hx)
    · refine List.mem_map.mpr ⟨dualLetter x, List.mem_append_right _ ?_, rfl⟩
      simp only [WordNode.dualWord, List.mem_reverse, List.mem_map]
      exact ⟨x, hx, rfl⟩
  · simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    refine lineL_readCap lo₀ hd₀ _ fun x hx l => ⟨hlu l _ ?_, hlu l _ ?_⟩
    · exact List.mem_map_of_mem (List.mem_append_right _ hx)
    · refine List.mem_map.mpr ⟨dualLetter x, List.mem_append_left _ ?_, rfl⟩
      simp only [WordNode.dualWord, List.mem_reverse, List.mem_map]
      exact ⟨x, hx, rfl⟩

end WordNodes

end SymPlGH.Record.Direct
