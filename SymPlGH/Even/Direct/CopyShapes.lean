module

public import SymPlGH.Even.Direct.Replay.ReplayDecoCopy
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafKey

/-!
# The expressions of the nodes at copies of their words

Lemma 14.23 (every stored word has an immutable address; the
expression of a node reads the words at its addresses).

Two compressed expressions over two word programs are of one shape (`SameShape`) when they agree with their addresses
erased and their word nodes read the same port words; they then have one expansion (`SameShape.expandVars`). At copies
of words (`CopyRel`) the pieces of the spines are copies (`spinePieces_copyRel`) and so are the legs of the decoders
(`decoderLeg_copyRel`); so the readers of the fresh outputs and of the read inputs of a table, the table, the coupon of
a recipe (`sameShape_couponExpr`), the translation of a recipe and the expression of a node (`sameShape_nodeExpr`) are
of one shape at copies of the recipe words with the same row words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A node is a copy of itself in a program with the same nodes up to it.** -/
theorem copyRel_of_getD {ws ws' : WordProgram} :
    ∀ a, (∀ i, i ≤ a → ws'.getD i .empty = ws.getD i .empty) → CopyRel ws ws' a a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro h
  have hg := h a le_rfl
  cases hn : ws.getD a .empty with
  | empty => exact .empty hn (by rw [hg, hn])
  | letter x d => exact .letter hn (by rw [hg, hn])
  | cat l r =>
      exact .cat hn (by rw [hg, hn]) Iff.rfl Iff.rfl (fun hl => ih l hl fun i hi => h i (by omega))
        (fun hr => ih r hr fun i hi => h i (by omega))
  | dual x => exact .dual hn (by rw [hg, hn]) Iff.rfl (fun hx => ih x hx fun i hi => h i (by omega))

section Shape

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram}

/-- **Two expressions of one shape** over two word programs: they agree with their addresses erased, and their word
nodes read the same port words. -/
def SameShape (ws ws' : WordProgram) (c c' : CExpr S) : Prop :=
  CExpr.eraseAddr c = CExpr.eraseAddr c' ∧ CExpr.portWords ws c = CExpr.portWords ws' c'

/-- **Expressions of one shape have one expansion.** -/
theorem SameShape.expandVars (X : CompressedExpansion S) {c c' : CExpr S} (h : SameShape ws ws' c c') :
    CExpr.expandVars X ws c = CExpr.expandVars X ws' c' :=
  expandVars_eq_of_shape X c c' h.1 h.2

/-- Expressions of the same shape compose to expressions of the same shape. -/
theorem SameShape.comp {f f' g g' : CExpr S} (hf : SameShape ws ws' f f') (hg : SameShape ws ws' g g') :
    SameShape ws ws' (.comp f g) (.comp f' g') :=
  ⟨by simp only [CExpr.eraseAddr, hf.1, hg.1], by simp only [CExpr.portWords, hf.2, hg.2]⟩

/-- Expressions of the same shape tensor to expressions of the same shape. -/
theorem SameShape.tensor {f f' g g' : CExpr S} (hf : SameShape ws ws' f f') (hg : SameShape ws ws' g g') :
    SameShape ws ws' (.tensor f g) (.tensor f' g') :=
  ⟨by simp only [CExpr.eraseAddr, hf.1, hg.1], by simp only [CExpr.portWords, hf.2, hg.2]⟩

/-- Identities on ports with equal port words have the same shape. -/
theorem sameShape_identity {q q' : ℕ × Bool} (h : portWordAt ws q = portWordAt ws' q') :
    SameShape (S := S) ws ws' (.identity q) (.identity q') :=
  ⟨rfl, by simp only [CExpr.portWords, h]⟩

/-- Cups on ports with equal port words have the same shape. -/
theorem sameShape_cup {q q' : ℕ × Bool} (h : portWordAt ws q = portWordAt ws' q') :
    SameShape (S := S) ws ws' (.cup q) (.cup q') :=
  ⟨rfl, by simp only [CExpr.portWords, h]⟩

/-- Caps on ports with equal port words have the same shape. -/
theorem sameShape_cap {q q' : ℕ × Bool} (h : portWordAt ws q = portWordAt ws' q') :
    SameShape (S := S) ws ws' (.cap q) (.cap q') :=
  ⟨rfl, by simp only [CExpr.portWords, h]⟩

/-- Ports at equal words read equal port words. -/
theorem portWordAt_eq_of_word {a a' : ℕ} (h : ws.word a = ws'.word a') (b : Bool) :
    portWordAt ws (a, b) = portWordAt ws' (a', b) := by
  simp only [portWordAt, h]

/-- An identity at a word and at its copy. -/
theorem sameShape_identity_word {a a' : ℕ} (h : ws'.word a' = ws.word a) :
    SameShape (S := S) ws ws' (.identity (a, false)) (.identity (a', false)) :=
  sameShape_identity (by simp [portWordAt, h])

/-- **A piece of a target and its copy are of one shape**: the identity, or the identity followed by the reader of its
letter. -/
theorem sameShape_freshPiece (rl : Letter → Fin n) (b : Bool) {c c' : ℕ} (h : ws'.word c' = ws.word c) :
    SameShape (S := S) ws ws' (freshPiece rl ws b c) (freshPiece rl ws' b c') := by
  cases b
  · exact sameShape_identity_word h
  · refine SameShape.comp (sameShape_identity_word h) ⟨?_, rfl⟩
    simp only [CExpr.eraseAddr, h]

/-- Fresh pieces at copied addresses have the same shape. -/
theorem forall₂_sameShape_freshPieces (rl : Letter → Fin n) :
    ∀ (flags : List Bool) {cs cs' : List ℕ}, List.Forall₂ (CopyRel ws ws') cs cs' →
      List.Forall₂ (SameShape (S := S) ws ws') (List.zipWith (freshPiece rl ws) flags cs)
        (List.zipWith (freshPiece rl ws') flags cs')
  | [], _, _, _ => by simp
  | _ :: _, _, _, .nil => by simp
  | b :: bs, _, _, .cons h t => by
      simp only [List.zipWith_cons_cons]
      exact .cons (sameShape_freshPiece rl b h.word) (forall₂_sameShape_freshPieces rl bs t)

/-- **Expressions of one shape side by side are of one shape.** -/
theorem sameShape_tensorList {cs cs' : List (CExpr S)} (h : List.Forall₂ (SameShape ws ws') cs cs') :
    Option.Rel (SameShape ws ws') (tensorList cs) (tensorList cs') := by
  induction h with
  | nil => exact .none
  | @cons c c' cs cs' hc t ih =>
      cases t with
      | nil => exact .some hc
      | @cons d d' ds ds' hd t' =>
          simp only [tensorList]
          generalize tensorList (d :: ds) = o at ih ⊢
          generalize tensorList (d' :: ds') = o' at ih ⊢
          cases ih with
          | none => exact .none
          | some hr => exact .some (SameShape.tensor hc hr)

variable (NT : NodeTables S) {l s t s' t' : ℕ} (hs : CopyRel ws ws' s s') (ht : CopyRel ws ws' t t')
  (hsl : s < ws.length) (hsl' : s' < ws'.length) (htl : t < ws.length) (htl' : t' < ws'.length)

include hs ht hsl hsl' htl htl'

/-- **The readers of the fresh outputs of a table at copies of its words are of one shape.** -/
theorem sameShape_freshReadOf :
    Option.Rel (SameShape ws ws') (freshReadOf NT ws l s t) (freshReadOf NT ws' l s' t') := by
  have hPs := spinePieces_copyRel hs hsl hsl'
  have hPt := spinePieces_copyRel ht htl htl'
  have hflags : pieceFlags NT ws l s t = pieceFlags NT ws' l s' t' := by
    simp only [pieceFlags, hPs.length_eq, hPt.length_eq]
  unfold freshReadOf
  rw [hflags]
  by_cases hany : (pieceFlags NT ws' l s' t').any id = true
  · rw [ite_eq_left hany, ite_eq_left hany]
    exact sameShape_tensorList (forall₂_sameShape_freshPieces NT.readLetter _ hPt)
  · rw [ite_eq_right hany, ite_eq_right hany]
    exact .none

/-- **The readers of the read inputs of a table at copies of its words are of one shape.** -/
theorem sameShape_inReadOf :
    Option.Rel (SameShape ws ws') (inReadOf NT ws l s t) (inReadOf NT ws' l s' t') := by
  have hPs := spinePieces_copyRel hs hsl hsl'
  have hPt := spinePieces_copyRel ht htl htl'
  have hflags : pieceInFlags NT ws l s t = pieceInFlags NT ws' l s' t' := by
    simp only [pieceInFlags, hPs.length_eq, hPt.length_eq]
  have hf := sameShape_freshReadOf NT hs ht hsl hsl' htl htl' (l := l)
  unfold inReadOf
  rw [hflags]
  generalize freshReadOf NT ws l s t = o at hf ⊢
  generalize freshReadOf NT ws' l s' t' = o' at hf ⊢
  cases hf with
  | none => exact .none
  | some _ =>
      simp only
      by_cases hany : (pieceInFlags NT ws' l s' t').any id = true
      · rw [ite_eq_left hany, ite_eq_left hany]
        exact sameShape_tensorList (forall₂_sameShape_freshPieces NT.readLetter _ hPs)
      · rw [ite_eq_right hany, ite_eq_right hany]
        exact .none

/-- **A table of list `1` with the readers of its fresh outputs at copies of its words is of one shape.** -/
theorem sameShape_tableExpr : SameShape ws ws' (tableExpr NT ws l s t) (tableExpr NT ws' l s' t') := by
  have htab : SameShape (S := S) ws ws' (.table l (s, false) (t, false)) (.table l (s', false) (t', false)) :=
    ⟨rfl, by simp [CExpr.portWords, portWordAt, hs.word, ht.word]⟩
  have hf := sameShape_freshReadOf NT hs ht hsl hsl' htl htl' (l := l)
  unfold tableExpr
  generalize freshReadOf NT ws l s t = o at hf ⊢
  generalize freshReadOf NT ws' l s' t' = o' at hf ⊢
  cases hf with
  | none => exact htab
  | some hr => exact SameShape.comp htab hr

/-- **The coupon of a recipe at copies of its words is of one shape**: a table of list `1` after the readers of its
read inputs, or an occurrence, read at a decoder or not. -/
theorem sameShape_couponExpr : SameShape ws ws' (couponExpr NT ws l s t) (couponExpr NT ws' l s' t') := by
  unfold couponExpr
  cases hL : NT.listOne l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs.word, ht.word]
    cases NT.occOf l (ws.word s) (ws.word t) with
    | none => exact sameShape_identity_word hs.word
    | some k =>
        simp only
        have hd := decoderLeg_copyRel NT ht l k
        generalize decoderLeg NT ws l t k = d at hd ⊢
        generalize decoderLeg NT ws' l t' k = d' at hd ⊢
        cases hd with
        | none => exact ⟨rfl, rfl⟩
        | some hr =>
            exact SameShape.comp ⟨rfl, rfl⟩ (SameShape.comp ⟨rfl, rfl⟩
              (SameShape.tensor ⟨rfl, rfl⟩ (sameShape_identity_word hr.word)))
  · simp only [↓reduceIte]
    have hi := sameShape_inReadOf NT hs ht hsl hsl' htl htl' (l := l)
    generalize inReadOf NT ws l s t = o at hi ⊢
    generalize inReadOf NT ws' l s' t' = o' at hi ⊢
    cases hi with
    | none => exact sameShape_tableExpr NT hs ht hsl hsl' htl htl'
    | some hr => exact SameShape.comp hr (sameShape_tableExpr NT hs ht hsl hsl' htl htl')

omit hs ht hsl hsl' htl htl'

/-- **The translations of a recipe at two address maps are of one shape** when its coupons are, and its words at the
two maps are equal. -/
theorem sameShape_translateRecipeAt {ra ra' : ℕ → ℕ} {cp cp' : ℕ → ℕ → ℕ → CExpr S} :
    ∀ r : SymPlGH.Record.Direct.Expr,
      (∀ c ∈ recipeTriples r, SameShape ws ws' (cp c.1 (ra c.2.1) (ra c.2.2)) (cp' c.1 (ra' c.2.1) (ra' c.2.2))) →
      (∀ w ∈ r.addresses, ws'.word (ra' w) = ws.word (ra w)) →
        SameShape ws ws' (translateRecipeAt ra cp r) (translateRecipeAt ra' cp' r)
  | .coupon l s t, hc, _ => hc (l, s, t) (by simp [recipeTriples])
  | .identity w, _, hw => sameShape_identity_word (hw w (by simp [Expr.addresses]))
  | .cup w, _, hw => sameShape_cup (portWordAt_eq_of_word (hw w (by simp [Expr.addresses])).symm false)
  | .cap w, _, hw => sameShape_cap (portWordAt_eq_of_word (hw w (by simp [Expr.addresses])).symm false)
  | .comp f g, hc, hw => SameShape.comp
      (sameShape_translateRecipeAt f (fun c h => hc c (by simp [recipeTriples, h]))
        fun w h => hw w (by simp [Expr.addresses, h]))
      (sameShape_translateRecipeAt g (fun c h => hc c (by simp [recipeTriples, h]))
        fun w h => hw w (by simp [Expr.addresses, h]))
  | .tensor f g, hc, hw => SameShape.tensor
      (sameShape_translateRecipeAt f (fun c h => hc c (by simp [recipeTriples, h]))
        fun w h => hw w (by simp [Expr.addresses, h]))
      (sameShape_translateRecipeAt g (fun c h => hc c (by simp [recipeTriples, h]))
        fun w h => hw w (by simp [Expr.addresses, h]))

/-- **The expression of a node over two programs is of one shape** when its ports read the same row words, a coupon
node of list other than `1` without an occurrence reads the same word at the empty address, and the recipe words of an
owner are copies within the two programs. -/
theorem sameShape_nodeExpr {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ws₀ : WordProgram)
    {addr addr' ra ra' : ℕ → ℕ} (v : MacroVertex) (hrow : rowWord ws addr v.2 = rowWord ws' addr' v.2)
    (hcoupon : ∀ l, v.1 = .inl l → NT.listOne l = false ∧
      (NT.occNode l (rowWord ws addr v.2) = none → ws'.word 0 = ws.word 0))
    (hrec : ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      CopyRel ws ws' (ra w) (ra' w) ∧ ra w < ws.length ∧ ra' w < ws'.length) :
    SameShape ws ws' (nodeExpr NT T ws₀ ws addr ra v) (nodeExpr NT T ws₀ ws' addr' ra' v) := by
  obtain ⟨vk, row⟩ := v
  cases vk with
  | inl l =>
      obtain ⟨hL, h0⟩ := hcoupon l rfl
      simp only [nodeExpr, hL, Bool.false_eq_true, ↓reduceIte]
      rw [← hrow]
      cases ho : NT.occNode l (rowWord ws addr row) with
      | none => exact sameShape_identity_word (h0 ho)
      | some k => exact ⟨rfl, rfl⟩
  | inr r =>
      simp only [nodeExpr]
      refine sameShape_translateRecipeAt r (fun c hc => ?_) fun w hw => (hrec r rfl w hw).1.word
      obtain ⟨hcs, hct⟩ := recipeTriples_addresses r c hc
      obtain ⟨hs, hsl, hsl'⟩ := hrec r rfl _ hcs
      obtain ⟨ht, htl, htl'⟩ := hrec r rfl _ hct
      exact sameShape_couponExpr NT hs ht hsl hsl' htl htl'

end Shape

end SymPlGH.Record.Direct
