module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Even.Direct.IslandEnlarged
public import SymPlGH.Even.Direct.RecipeAnchors
public import SymPlGH.Even.Direct.CapsOutCores
public import SymPlGH.Even.Direct.CompletedRecipe
public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.White.WhitePetalUnglueEval
public import SymPlGH.Even.Direct.IslandCapRails

/-!
# The outer words of the word subdivisions of the owner recipes

Lemma 14.37 (at a word subdivision the enlarged disk is that of the subdivision with the child replaced by its
enlargement: the strip coupon on the word `Y'` around the rest of the chain,
`[Aᵛ, Aᵛ, A] → Y' [Aᵛ, Aᵛ, A] Y'ᵛ`, beside
the identities of `Y'` and `Y'ᵛ`), Lemmas 14.22 and 14.23.

A recipe has the outer words of its word subdivisions (`Expr.StripWordsR`) when every strip coupon followed by the
identities of two outer words around a node has its target the left outer word, its source and the right outer word,
the outer words of one length. Appending words keeps it (`Expr.StripWordsR.append`), and so does a spelling of the
recipe with the same words at its occurrences (`Expr.StripWordsR.of_wordsRel`); a recipe with the property has it at its
islands (`Expr.islandsR_of_stripWordsR`). The owners of the moves of the route have it at their islands:

* the enlarged recipe of a retired island, from the words of its enlarged ports and of its chains
  (`stripWordsR_islandJE`, `islandsR_stripWords_islandOwner`);
* a completed owner and a junction, which hold no closure coupon of list `1`;
* an owner with a factor unglued through a current cup, whose islands are those of the owner it unglues
  (`Expr.IslandsR.unglueLast`, `Expr.IslandsR.unglueFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The strip labels of a table**: the labels of the strip shapes. -/
def ReplayTable.CoreStrip {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (l : ℕ) : Prop :=
  ∃ A Y, T.islandLabel (.sl A Y) = l

/-- **The closure test of the islands of the owners**: the closure labels of the table of list `1`. -/
def ReplayTable.ownerClose {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (l : ℕ) :
    Bool :=
  T.coreClose l && listOne l

namespace Expr

variable (stripL : ℕ → Prop) (ws : WordProgram)

/-- **The outer words at a composite**: when it is a strip coupon followed by the identities of two outer words around
a node, the target of the coupon is the left outer word, its source and the right outer word, the outer words of one
length. -/
def StripAtR (f g : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ l s t w₁ C w₂, f = .coupon l s t → g = .tensor (.identity w₁) (.tensor C (.identity w₂)) → stripL l →
    ws.word t = ws.word w₁ ++ (ws.word s ++ ws.word w₂) ∧ (ws.word w₁).length = (ws.word w₂).length

/-- **A recipe with the outer words of its word subdivisions** (Lemma 14.37): the outer words at every composite. -/
def StripWordsR : SymPlGH.Record.Direct.Expr → Prop
  | .comp f g => StripAtR stripL ws f g ∧ StripWordsR f ∧ StripWordsR g
  | .tensor f g => StripWordsR f ∧ StripWordsR g
  | _ => True

variable {stripL ws}

/-- A composite not headed by a coupon is a strip at the right. -/
theorem StripAtR.of_head {f g : SymPlGH.Record.Direct.Expr} (h : ∀ l s t, f ≠ .coupon l s t) :
    StripAtR stripL ws f g :=
  fun l s t _ _ _ hf => absurd hf (h l s t)

/-- A composite whose tail is not a framed tensor is a strip at the right. -/
theorem StripAtR.of_tail {f g : SymPlGH.Record.Direct.Expr}
    (h : ∀ w₁ C w₂, g ≠ .tensor (.identity w₁) (.tensor C (.identity w₂))) : StripAtR stripL ws f g :=
  fun _ _ _ w₁ C w₂ _ hg => absurd hg (h w₁ C w₂)

/-- **Appending words keeps the outer words at a composite** within the program. -/
theorem StripAtR.append {f g : SymPlGH.Record.Direct.Expr} (h : StripAtR stripL ws f g) (hf : f.Within ws.length)
    (hg : g.Within ws.length) (more : WordProgram) : StripAtR stripL (ws ++ more) f g := by
  intro l s t w₁ C w₂ ef eg hl
  subst ef eg
  obtain ⟨h1, h2⟩ := h l s t w₁ C w₂ rfl rfl hl
  rw [WordProgram.word_append ws more hf.1, WordProgram.word_append ws more hf.2,
    WordProgram.word_append ws more hg.1, WordProgram.word_append ws more hg.2.2]
  exact ⟨h1, h2⟩

/-- **Appending words keeps the outer words of the word subdivisions** of a recipe within the program. -/
theorem StripWordsR.append (more : WordProgram) :
    ∀ {e : SymPlGH.Record.Direct.Expr}, e.StripWordsR stripL ws → e.Within ws.length →
      e.StripWordsR stripL (ws ++ more)
  | .comp _ _, h, hin => ⟨h.1.append hin.1 hin.2 more, StripWordsR.append more h.2.1 hin.1,
      StripWordsR.append more h.2.2 hin.2⟩
  | .tensor _ _, h, hin => ⟨StripWordsR.append more h.1 hin.1, StripWordsR.append more h.2 hin.2⟩
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial

/-- **A spelling with the same words at its occurrences keeps the outer words at a composite.** -/
theorem StripAtR.of_wordsRel {ws' : WordProgram} {f g f' g' : SymPlGH.Record.Direct.Expr}
    (h : StripAtR stripL ws f g) (hf : WordsRel ws ws' f f') (hg : WordsRel ws ws' g g') :
    StripAtR stripL ws' f' g' := by
  intro l s t w₁ C w₂ ef eg hl
  subst ef eg
  cases f with
  | coupon l₀ s₀ t₀ =>
    obtain ⟨rfl, hs, ht⟩ := hf
    cases g with
    | tensor a b =>
      cases a with
      | identity v₁ =>
        cases b with
        | tensor c d =>
          cases d with
          | identity v₂ =>
            obtain ⟨h1, -, h2⟩ := hg
            obtain ⟨k1, k2⟩ := h l₀ s₀ t₀ v₁ c v₂ rfl rfl hl
            have e1 : ws'.word w₁ = ws.word v₁ := h1
            have e2 : ws'.word w₂ = ws.word v₂ := h2
            rw [ht, hs, e1, e2]
            exact ⟨k1, k2⟩
          | _ => simp [WordsRel] at hg
        | _ => simp [WordsRel] at hg
      | _ => simp [WordsRel] at hg
    | _ => simp [WordsRel] at hg
  | _ => simp [WordsRel] at hf

/-- **A spelling with the same words at its occurrences keeps the outer words of the word subdivisions.** -/
theorem StripWordsR.of_wordsRel {ws' : WordProgram} :
    ∀ {e e' : SymPlGH.Record.Direct.Expr}, WordsRel ws ws' e e' → e.StripWordsR stripL ws →
      e'.StripWordsR stripL ws'
  | .comp _ _, .comp _ _, hr, h =>
      ⟨h.1.of_wordsRel hr.1 hr.2, StripWordsR.of_wordsRel hr.1 h.2.1, StripWordsR.of_wordsRel hr.2 h.2.2⟩
  | .tensor _ _, .tensor _ _, hr, h => ⟨StripWordsR.of_wordsRel hr.1 h.1, StripWordsR.of_wordsRel hr.2 h.2⟩
  | .coupon _ _ _, .coupon _ _ _, _, _ => trivial
  | .identity _, .identity _, _, _ => trivial
  | .cup _, .cup _, _, _ => trivial
  | .cap _, .cap _, _, _ => trivial
  | .comp _ _, .coupon _ _ _, hr, _ => hr.elim
  | .comp _ _, .identity _, hr, _ => hr.elim
  | .comp _ _, .cup _, hr, _ => hr.elim
  | .comp _ _, .cap _, hr, _ => hr.elim
  | .comp _ _, .tensor _ _, hr, _ => hr.elim
  | .tensor _ _, .coupon _ _ _, hr, _ => hr.elim
  | .tensor _ _, .identity _, hr, _ => hr.elim
  | .tensor _ _, .cup _, hr, _ => hr.elim
  | .tensor _ _, .cap _, hr, _ => hr.elim
  | .tensor _ _, .comp _ _, hr, _ => hr.elim
  | .coupon _ _ _, .comp _ _, hr, _ => hr.elim
  | .coupon _ _ _, .tensor _ _, hr, _ => hr.elim
  | .identity _, .comp _ _, hr, _ => hr.elim
  | .identity _, .tensor _ _, hr, _ => hr.elim
  | .cup _, .comp _ _, hr, _ => hr.elim
  | .cup _, .tensor _ _, hr, _ => hr.elim
  | .cap _, .comp _ _, hr, _ => hr.elim
  | .cap _, .tensor _ _, hr, _ => hr.elim
  | .coupon _ _ _, .identity _, _, _ => trivial
  | .coupon _ _ _, .cup _, _, _ => trivial
  | .coupon _ _ _, .cap _, _, _ => trivial
  | .identity _, .coupon _ _ _, _, _ => trivial
  | .identity _, .cup _, _, _ => trivial
  | .identity _, .cap _, _, _ => trivial
  | .cup _, .coupon _ _ _, _, _ => trivial
  | .cup _, .identity _, _, _ => trivial
  | .cup _, .cap _, _, _ => trivial
  | .cap _, .coupon _ _ _, _, _ => trivial
  | .cap _, .identity _, _, _ => trivial
  | .cap _, .cup _, _, _ => trivial

variable (closeL : ℕ → Bool)

/-- **A recipe with the outer words of its word subdivisions has them at its islands.** -/
theorem islandsR_of_stripWordsR :
    ∀ {e : SymPlGH.Record.Direct.Expr}, e.StripWordsR stripL ws →
      Expr.IslandsR closeL (fun e' => e'.StripWordsR stripL ws) e
  | .comp _ _, h => ⟨fun _ => h, islandsR_of_stripWordsR h.2.1, islandsR_of_stripWordsR h.2.2⟩
  | .tensor _ _, h => ⟨islandsR_of_stripWordsR h.1, islandsR_of_stripWordsR h.2⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

variable {closeL}

/-- **Appending words keeps the outer words at the islands** of a recipe within the program. -/
theorem IslandsR.stripWords_append (more : WordProgram) :
    ∀ {e : SymPlGH.Record.Direct.Expr}, Expr.IslandsR closeL (fun e' => e'.StripWordsR stripL ws) e →
      e.Within ws.length → Expr.IslandsR closeL (fun e' => e'.StripWordsR stripL (ws ++ more)) e
  | .comp _ _, h, hin => ⟨fun hi => (h.1 hi).append more hin, IslandsR.stripWords_append more h.2.1 hin.1,
      IslandsR.stripWords_append more h.2.2 hin.2⟩
  | .tensor _ _, h, hin => ⟨IslandsR.stripWords_append more h.1 hin.1, IslandsR.stripWords_append more h.2 hin.2⟩
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial

/-- **A spelling with the same words at its occurrences keeps the outer words at the islands**: its islands are the
spellings of the islands. -/
theorem IslandsR.stripWords_of_wordsRel {ws' : WordProgram} :
    ∀ {e e' : SymPlGH.Record.Direct.Expr}, WordsRel ws ws' e e' →
      Expr.IslandsR closeL (fun e₀ => e₀.StripWordsR stripL ws) e →
      Expr.IslandsR closeL (fun e₀ => e₀.StripWordsR stripL ws') e'
  | .comp f g, .comp f' g', hr, h => by
      refine ⟨fun hi => ?_, IslandsR.stripWords_of_wordsRel hr.1 h.2.1, IslandsR.stripWords_of_wordsRel hr.2 h.2.2⟩
      have hi' : isIslandR closeL (.comp f g) = true := by
        cases f with
        | coupon l s t =>
            cases f' with
            | coupon l' s' t' =>
                obtain ⟨rfl, -, -⟩ := hr.1
                exact hi
            | _ => simp [WordsRel] at hr
        | _ => cases f' <;> simp_all [WordsRel, isIslandR]
      exact StripWordsR.of_wordsRel hr (h.1 hi')
  | .tensor _ _, .tensor _ _, hr, h =>
      ⟨IslandsR.stripWords_of_wordsRel hr.1 h.1, IslandsR.stripWords_of_wordsRel hr.2 h.2⟩
  | .coupon _ _ _, .coupon _ _ _, _, _ => trivial
  | .identity _, .identity _, _, _ => trivial
  | .cup _, .cup _, _, _ => trivial
  | .cap _, .cap _, _, _ => trivial
  | .comp _ _, .coupon _ _ _, hr, _ => hr.elim
  | .comp _ _, .identity _, hr, _ => hr.elim
  | .comp _ _, .cup _, hr, _ => hr.elim
  | .comp _ _, .cap _, hr, _ => hr.elim
  | .comp _ _, .tensor _ _, hr, _ => hr.elim
  | .tensor _ _, .coupon _ _ _, hr, _ => hr.elim
  | .tensor _ _, .identity _, hr, _ => hr.elim
  | .tensor _ _, .cup _, hr, _ => hr.elim
  | .tensor _ _, .cap _, hr, _ => hr.elim
  | .tensor _ _, .comp _ _, hr, _ => hr.elim
  | .coupon _ _ _, .comp _ _, hr, _ => hr.elim
  | .coupon _ _ _, .tensor _ _, hr, _ => hr.elim
  | .identity _, .comp _ _, hr, _ => hr.elim
  | .identity _, .tensor _ _, hr, _ => hr.elim
  | .cup _, .comp _ _, hr, _ => hr.elim
  | .cup _, .tensor _ _, hr, _ => hr.elim
  | .cap _, .comp _ _, hr, _ => hr.elim
  | .cap _, .tensor _ _, hr, _ => hr.elim
  | .coupon _ _ _, .identity _, _, _ => trivial
  | .coupon _ _ _, .cup _, _, _ => trivial
  | .coupon _ _ _, .cap _, _, _ => trivial
  | .identity _, .coupon _ _ _, _, _ => trivial
  | .identity _, .cup _, _, _ => trivial
  | .identity _, .cap _, _, _ => trivial
  | .cup _, .coupon _ _ _, _, _ => trivial
  | .cup _, .identity _, _, _ => trivial
  | .cup _, .cap _, _, _ => trivial
  | .cap _, .coupon _ _ _, _, _ => trivial
  | .cap _, .identity _, _, _ => trivial
  | .cap _, .cup _, _, _ => trivial

end Expr

/-! ## The enlarged recipe of an island owner -/

section Island

variable {stripL : ℕ → Prop} {ta : TreeAddrs} {ea : EnlargedAddrs} {ws : WordProgram} {lab : IslandShape → ℕ}
  {A : ℕ}

/-- An enlarged leaf has its strip words. -/
theorem stripWordsR_enlargedLeaf (dec j : ℕ) : (ta.enlargedLeaf ea ws lab A dec j).StripWordsR stripL ws := by
  simp only [TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, Expr.StripWordsR, and_true, true_and]
  refine ⟨?_, ?_⟩ <;> exact Expr.StripAtR.of_head fun _ _ _ h => nomatch h

/-- An enlarged branch is a composite. -/
theorem enlargedBranch_comp (dec j k : ℕ) (links : List StripLink) :
    ∃ f g, ta.enlargedBranch ea ws lab A dec j k links = .comp f g := by
  cases links with
  | nil => exact ⟨_, _, rfl⟩
  | cons _ _ => exact ⟨_, _, rfl⟩

/-- **The outer words of the strips of an enlarged branch** (Lemma 14.37): every strip coupon of the branch has its
target between its outer words, from the words of the chain and of the enlarged ports. -/
theorem stripWordsR_enlargedBranch (hleg : ws.word ea.leg = enlargedLegWord A) {word : ℕ → Word} {dec j input : ℕ} :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (ta.enlargedBranch ea ws lab A dec j k links).StripWordsR stripL ws
  | _, [], _, _ => stripWordsR_enlargedLeaf dec j
  | k, l :: rest, fits, efits => by
      obtain ⟨-, -, hf, hl, frest⟩ := fits
      obtain ⟨hout, erest⟩ := efits
      have ih := stripWordsR_enlargedBranch (dec := dec) hleg (k + 1) rest frest erest
      refine ⟨fun l' s t w₁ C w₂ ef eg _ => ?_, trivial, trivial, ih, trivial⟩
      simp only [Expr.coupon.injEq, Expr.tensor.injEq, Expr.identity.injEq] at ef eg
      obtain ⟨-, rfl, rfl⟩ := ef
      obtain ⟨rfl, -, rfl⟩ := eg
      refine ⟨by rw [hout, hleg], ?_⟩
      rw [hf, hl]
      simp [WordNode.dualWord]

/-- **The outer words of the strips of the enlarged COPY of the legs.** -/
theorem stripWordsR_enlargedComb (hleg : ws.word ea.leg = enlargedLegWord A) {word : ℕ → Word} :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (ta.enlargedComb ea ws lab A j gs).StripWordsR stripL ws
  | _, [], _, _ => trivial
  | j, [g], fits, efits => stripWordsR_enlargedBranch hleg 0 g.links fits.1 efits.1
  | j, g :: g' :: gs, fits, efits => by
      obtain ⟨f₀, g₀, hb⟩ := enlargedBranch_comp (ta := ta) (ea := ea) (ws := ws) (lab := lab) (A := A) g.decoder j 0
        g.links
      refine ⟨Expr.StripAtR.of_tail fun w₁ C w₂ h => ?_, trivial,
        stripWordsR_enlargedBranch hleg 0 g.links fits.1 efits.1,
        stripWordsR_enlargedComb hleg (j + 1) (g' :: gs) fits.2 efits.2⟩
      simp only [Expr.tensor.injEq] at h
      rw [hb] at h
      cases h.1

/-- An enlarged comb is not a tensor. -/
theorem enlargedComb_not_tensor (j : ℕ) (gs : List GraftedDecoder) (f g : SymPlGH.Record.Direct.Expr) :
    ta.enlargedComb ea ws lab A j gs ≠ .tensor f g := by
  intro h
  match gs, h with
  | [], h => cases h
  | [g₀], h =>
      obtain ⟨_, _, hb⟩ := enlargedBranch_comp (ta := ta) (ea := ea) (ws := ws) (lab := lab) (A := A) g₀.decoder j 0
        g₀.links
      simp only [TreeAddrs.enlargedComb, hb] at h
      cases h
  | _ :: _ :: _, h => cases h

/-- **The enlarged recipe of an island owner has the outer words of its word subdivisions** (Lemma 14.37), from the
words of its enlarged ports and of the chains of its grafts. -/
theorem stripWordsR_islandJE {word : ℕ → Word} {gs : List GraftedDecoder} (ef : ea.Fits ta ws A gs)
    (fits : ta.GraftsFit ws A word 0 gs) (ad : IslandAddrs) (N chartL : ℕ) :
    (islandJE ta ea ws lab A ad N chartL gs).StripWordsR stripL ws := by
  simp only [islandJE, TreeAddrs.enlargedTree, Expr.StripWordsR, true_and]
  exact ⟨Expr.StripAtR.of_tail (fun w₁ C w₂ h => nomatch h),
    Expr.StripAtR.of_tail fun w₁ C w₂ h => enlargedComb_not_tensor 0 gs _ _ h,
    stripWordsR_enlargedComb ef.leg 0 gs fits ef.grafts⟩

/-- **The owner of a retired island has the outer words of its word subdivisions at its islands**
(Lemmas 14.22 and 14.37): its vacuum holds no word subdivision. -/
theorem islandsR_stripWords_islandOwner (closeL : ℕ → Bool) (s : Bool) {e ω src tgt : ℕ} {word : ℕ → Word}
    {gs : List GraftedDecoder} (ef : ea.Fits ta ws A gs) (fits : ta.GraftsFit ws A word 0 gs) (ad : IslandAddrs)
    (N chartL : ℕ) :
    Expr.IslandsR closeL (fun e' => e'.StripWordsR stripL ws)
      (.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws lab A ad N chartL gs)) := by
  refine Expr.islandsR_of_stripWordsR closeL ⟨?_, ?_, stripWordsR_islandJE ef fits ad N chartL⟩
  · exact Expr.StripAtR.of_head fun _ _ _ h => by cases s <;> simp [islandVacua] at h
  · cases s <;> simp [islandVacua, Expr.StripWordsR]

end Island

/-! ## The other owners of the moves -/

section Owners

variable {stripL : ℕ → Prop} {ws : WordProgram} {closeL : ℕ → Bool}

/-- **A completed owner whose coupons pass no closure test has no island.** -/
theorem islandsR_stripWords_completedOwner {lb la lc e₀ xB xA xc xIn xV w : ℕ} (hb : closeL lb = false)
    (ha : closeL la = false) (hc : closeL lc = false) :
    Expr.IslandsR closeL (fun e' => e'.StripWordsR stripL ws) (completedOwner lb la lc e₀ xB xA xc xIn xV w) :=
  Expr.islandsR_of_noCloseCoupon ⟨⟨hb, ha⟩, ⟨hc, trivial⟩, ⟨trivial, trivial⟩⟩

/-- **A junction has no island.** -/
theorem islandsR_stripWords_junction (e₀ w : ℕ) :
    Expr.IslandsR closeL (fun e' => e'.StripWordsR stripL ws) (junctionRecipe e₀ w) :=
  Expr.islandsR_of_noCloseCoupon ⟨⟨trivial, trivial⟩, trivial⟩

end Owners

end SymPlGH.Record.Direct
