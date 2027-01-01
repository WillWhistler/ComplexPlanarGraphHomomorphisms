module

public import SymPlGH.Even.Direct.IslandTransparent
public import SymPlGH.Even.Direct.TreeRetire
public import SymPlGH.Even.Direct.IslandCompletes

/-!
# The owner of a retired root tree

Lemmas 14.20 and 14.22 (the owner normal form),
Lemmas 14.34, 14.36 and 14.37 (the nodes of the record, the island probes and the enlarged
recipe). The owner of a pure closed root tree (`RootTree.owner`) is an island owner (`IslandOwner`, Lemma 14.22): its
map part, the enlarged recipe of the island owner, reads the island labels of its shore and the decoders of the grafts,
on words of old letters and of the strand of its shore (`RootTree.owner_islandOwner`). It is in the owner normal form
(`RootTree.owner_normalForm`, Lemma 14.20): the plain recipe of the island owner on the same words is natural for the
passages of both strands, by the completion law of the island (`ReplayTable.IslandCompletion.completes`), the island
state being natural for the opposite strand (`RootTree.state_natural`) and the contour word carrying the source cube;
the enlarged recipe has its values on valid colourings (`islandJE_eval`).

* `TreeAddrs.treeExpr_labels`, `TreeAddrs.treeExpr_letters`, `islandJ_labels`, `islandJ_letters`: the coupons and the
  words read by the recipes of the island state and of the plain owner.
* `islandJE_labels`, `islandJE_letters`: the coupons and the words read by the enlarged recipe.
* `IslandGrammar.islandRecipe`, `IslandOwner.recordNode`: the map part of an island owner is an island probe, and the
  owner is a node of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ## The coupons and the words of the recipes -/

/-- The words read by a strip of a chain carry the letters of the word of the strip. -/
theorem stripPart_letters {P : ℕ → Prop} (word : ℕ → Word) (l : StripLink) (h : ∀ a ∈ word l.1, P a.1) :
    ∀ a ∈ TreeAddrs.stripPart word l, P a.1 := by
  unfold TreeAddrs.stripPart
  split
  · exact h
  · exact forall_dualWord_fst h

/-- The letters of a branch satisfy `P` when its words do. -/
theorem TreeAddrs.branch_letters (ta : TreeAddrs) (ws : WordProgram) {A : ℕ} (word : ℕ → Word) {P : ℕ → Prop}
    (sf : ta.StrandFits ws A) (hA : P A) (stripL dec j input : ℕ) (hin : ∀ a ∈ word input, P a.1) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input →
      (∀ l ∈ links, ∀ a ∈ word l.1, P a.1) →
      ∀ w ∈ (ta.branch stripL dec j k links).addresses, ∀ a ∈ ws.word w, P a.1
  | _, [], fits, _ => by
      obtain ⟨hdec,hinp⟩ := fits
      have key : ∀ w ∈ [ta.empty,ta.decWord j,ta.dualStrand,ta.input j], ∀ a ∈ ws.word w, P a.1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        refine ⟨?_,?_,?_,?_⟩ <;> intro a ha
        · rw [sf.empty] at ha
          exact absurd ha List.not_mem_nil
        · rw [hdec] at ha
          rcases List.mem_append.mp ha with h | h
          · exact hin a h
          · rw [List.mem_singleton.mp h]
            exact hA
        · rw [sf.dualStrand] at ha
          rw [List.mem_singleton.mp ha]
          exact hA
        · rw [hinp] at ha
          exact hin a ha
      intro w hw
      apply key
      simp only [TreeAddrs.branch,TreeAddrs.decoderStep,Expr.addresses,List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false] at hw ⊢
      tauto
  | k, l :: rest, fits, hl => by
      obtain ⟨hw₁,hw₂,hw₃,hw₄,fitsRest⟩ := fits
      have part := stripPart_letters word l (hl l List.mem_cons_self)
      have dpart := forall_dualWord_fst part
      have key : ∀ w ∈ [ta.dualStrand,ta.empty,ta.stripWord j k,ta.strand,ta.stripRest j k,ta.yFirst j k,
          ta.yLast j k], ∀ a ∈ ws.word w, P a.1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro a ha
        · rw [sf.dualStrand] at ha
          rw [List.mem_singleton.mp ha]
          exact hA
        · rw [sf.empty] at ha
          exact absurd ha List.not_mem_nil
        · rw [hw₁] at ha
          simp only [List.mem_append,List.mem_singleton] at ha
          rcases ha with rfl | h | rfl | h
          · exact hA
          · exact part a h
          · exact hA
          · exact dpart a h
        · rw [sf.strand] at ha
          rw [List.mem_singleton.mp ha]
          exact hA
        · rw [hw₂] at ha
          simp only [List.mem_append,List.mem_singleton] at ha
          rcases ha with h | rfl | h
          · exact part a h
          · exact hA
          · exact dpart a h
        · rw [hw₃] at ha
          exact part a ha
        · rw [hw₄] at ha
          exact dpart a ha
      have ih := TreeAddrs.branch_letters ta ws word sf hA stripL dec j input hin (k + 1) rest fitsRest
        fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')
      intro w hw
      by_cases hb : w ∈ (ta.branch stripL dec j (k + 1) rest).addresses
      · exact ih w hb
      · apply key
        simp only [TreeAddrs.branch,TreeAddrs.stripStep,Expr.addresses,List.mem_append,List.mem_cons,
          List.not_mem_nil,or_false] at hw ⊢
        tauto

/-- The letters of the branches satisfy `P` when their words do. -/
theorem TreeAddrs.branches_letters (ta : TreeAddrs) (ws : WordProgram) {A : ℕ} (word : ℕ → Word) {P : ℕ → Prop}
    (sf : ta.StrandFits ws A) (hA : P A) (stripL : ℕ) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs →
      (∀ g ∈ gs, ∀ a ∈ word g.input, P a.1) → (∀ g ∈ gs, ∀ l ∈ g.links, ∀ a ∈ word l.1, P a.1) →
      ∀ w ∈ (ta.branches stripL j gs).addresses, ∀ a ∈ ws.word w, P a.1
  | _, [], _, _, _ => by
      intro w hw a ha
      simp only [TreeAddrs.branches,Expr.addresses,List.mem_singleton] at hw
      subst hw
      rw [sf.empty] at ha
      exact absurd ha List.not_mem_nil
  | j, g :: gs, fits, hin, hl => by
      intro w hw
      simp only [TreeAddrs.branches,Expr.addresses,List.mem_append] at hw
      rcases hw with h | h
      · exact TreeAddrs.branch_letters ta ws word sf hA stripL g.decoder j g.input (hin g List.mem_cons_self) 0
          g.links fits.1 (hl g List.mem_cons_self) w h
      · exact TreeAddrs.branches_letters ta ws word sf hA stripL (j + 1) gs fits.2
          (fun g' hg' => hin g' (List.mem_cons_of_mem _ hg')) (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) w h

/-- **The words read by the recipe of the island state** (Lemma 14.22): the strand, its dual, the legs of the COPY node,
the words of the strips and the decoder words of the grafts; a predicate holding on the strand letter and on the
letters of the inputs and of the strip words holds on all their letters. -/
theorem TreeAddrs.treeExpr_letters (ta : TreeAddrs) (ws : WordProgram) {A : ℕ} (word : ℕ → Word) {P : ℕ → Prop}
    (sf : ta.StrandFits ws A) (hA : P A) (copyL stripL : ℕ) (gs : List GraftedDecoder)
    (hlegs : ws.word ta.legs = List.replicate gs.length (A,true)) (fits : ta.GraftsFit ws A word 0 gs)
    (hin : ∀ g ∈ gs, ∀ a ∈ word g.input, P a.1) (hl : ∀ g ∈ gs, ∀ l ∈ g.links, ∀ a ∈ word l.1, P a.1) :
    ∀ w ∈ (ta.treeExpr copyL stripL gs).addresses, ∀ a ∈ ws.word w, P a.1 := by
  intro w hw
  by_cases hb : w ∈ (ta.branches stripL 0 gs).addresses
  · exact TreeAddrs.branches_letters ta ws word sf hA stripL 0 gs fits hin hl w hb
  · have h : w = ta.empty ∨ w = ta.legs := by
      simp only [TreeAddrs.treeExpr,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false] at hw
      tauto
    intro a ha
    rcases h with rfl | rfl
    · rw [sf.empty] at ha
      exact absurd ha List.not_mem_nil
    · rw [hlegs] at ha
      rw [List.eq_of_mem_replicate ha]
      exact hA

/-! ## The coupons and the words of the enlarged recipe -/

/-- The labels of an enlarged branch are its strip, leg and decoder labels. -/
theorem TreeAddrs.enlargedBranch_labels (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) (A dec j : ℕ) :
    ∀ (k : ℕ) (links : List StripLink), ∀ l ∈ (ta.enlargedBranch ea ws lab A dec j k links).labels,
      (∃ Y, l = lab (.sl A Y)) ∨ (∃ Z, l = lab (.dl A Z)) ∨ l = dec
  | _, [] => by
      intro l hl
      simp only [TreeAddrs.enlargedBranch,TreeAddrs.enlargedLeaf,TreeAddrs.decoderStep,Expr.labels,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or,List.nil_append,List.append_nil] at hl
      rcases hl with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl ⟨_,h⟩)
  | k, _ :: rest => by
      intro l hl
      simp only [TreeAddrs.enlargedBranch,Expr.labels,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
        false_or,List.nil_append,List.append_nil] at hl
      rcases hl with h | h
      · exact Or.inl ⟨_,h⟩
      · exact TreeAddrs.enlargedBranch_labels ta ea ws lab A dec j (k + 1) rest l h

/-- The labels of an enlarged comb are its strip, leg and decoder labels. -/
theorem TreeAddrs.enlargedComb_labels (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) (A : ℕ) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ∀ l ∈ (ta.enlargedComb ea ws lab A j gs).labels,
      l = lab (.dp A) ∨ (∃ Y, l = lab (.sl A Y)) ∨ (∃ Z, l = lab (.dl A Z)) ∨ ∃ g ∈ gs, l = g.decoder
  | _, [] => by
      intro l hl
      simp [TreeAddrs.enlargedComb,Expr.labels] at hl
  | j, [g] => by
      intro l hl
      simp only [TreeAddrs.enlargedComb] at hl
      rcases TreeAddrs.enlargedBranch_labels ta ea ws lab A g.decoder j 0 g.links l hl with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨g,List.mem_cons_self,h⟩))
  | j, g :: g' :: gs => by
      intro l hl
      simp only [TreeAddrs.enlargedComb,Expr.labels,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false] at hl
      rcases hl with h | h | h
      · exact Or.inl h
      · rcases TreeAddrs.enlargedBranch_labels ta ea ws lab A g.decoder j 0 g.links l h with h' | h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr ⟨g,List.mem_cons_self,h'⟩))
      · rcases TreeAddrs.enlargedComb_labels ta ea ws lab A (j + 1) (g' :: gs) l h with
          h' | h' | h' | ⟨g'',hg'',h'⟩
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr ⟨g'',List.mem_cons_of_mem _ hg'',h'⟩))

/-- **The coupons of the enlarged recipe of an island owner** (Lemma 14.37): the closure of the chart, the unit and
the splits of the enlarged COPY, the enlarged strips and leaves, and the decoders of the grafts. -/
theorem islandJE_labels (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)
    (ad : IslandAddrs) (N chartL : ℕ) (gs : List GraftedDecoder) :
    ∀ l ∈ (islandJE ta ea ws lab A ad N chartL gs).labels, l = lab (.cl A N chartL) ∨ l = lab (.cu A) ∨
      l = lab (.dp A) ∨ (∃ Y, l = lab (.sl A Y)) ∨ (∃ Z, l = lab (.dl A Z)) ∨ ∃ g ∈ gs, l = g.decoder := by
  intro l hl
  simp only [islandJE,TreeAddrs.enlargedTree,Expr.labels,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at hl
  rcases hl with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (TreeAddrs.enlargedComb_labels ta ea ws lab A 0 gs l h))

/-- The letters of an enlarged branch satisfy `P` when its words do. -/
theorem TreeAddrs.enlargedBranch_letters (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) {A : ℕ} (word : ℕ → Word) {P : ℕ → Prop} (sf : ta.StrandFits ws A) (hA : P A)
    (hleg : ws.word ea.leg = enlargedLegWord A) (dec j input : ℕ) (hin : ∀ a ∈ word input, P a.1) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (∀ l ∈ links, ∀ a ∈ word l.1, P a.1) →
      ∀ w ∈ (ta.enlargedBranch ea ws lab A dec j k links).addresses, ∀ a ∈ ws.word w, P a.1
  | _, [], fits, efits, _ => by
      obtain ⟨hdec,hinp⟩ := fits
      have hleaf : ws.word (ea.leafIn j) = [(A, true)] ++ (ws.word (ta.input j) ++ [(A, false)]) := efits
      have key : ∀ w ∈ [ta.dualStrand,ta.empty,ta.decWord j,ta.input j,ta.strand,ea.leafIn j],
          ∀ a ∈ ws.word w, P a.1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro a ha
        · rw [sf.dualStrand] at ha
          rw [List.mem_singleton.mp ha]
          exact hA
        · rw [sf.empty] at ha
          exact absurd ha List.not_mem_nil
        · rw [hdec] at ha
          rcases List.mem_append.mp ha with h | h
          · exact hin a h
          · rw [List.mem_singleton.mp h]
            exact hA
        · rw [hinp] at ha
          exact hin a ha
        · rw [sf.strand] at ha
          rw [List.mem_singleton.mp ha]
          exact hA
        · rw [hleaf,hinp] at ha
          simp only [List.mem_append,List.mem_singleton] at ha
          rcases ha with rfl | h | rfl
          · exact hA
          · exact hin a h
          · exact hA
      intro w hw
      apply key
      simp only [TreeAddrs.enlargedBranch,TreeAddrs.enlargedLeaf,TreeAddrs.decoderStep,Expr.addresses,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw ⊢
      tauto
  | k, l :: rest, fits, efits, hl => by
      obtain ⟨-,-,hw₃,hw₄,fitsRest⟩ := fits
      obtain ⟨he₁,efRest⟩ := efits
      have part := stripPart_letters word l (hl l List.mem_cons_self)
      have dpart := forall_dualWord_fst part
      have key : ∀ w ∈ [ea.leg,ea.stripOut j k,ta.yFirst j k,ta.yLast j k], ∀ a ∈ ws.word w, P a.1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        refine ⟨?_,?_,?_,?_⟩ <;> intro a ha
        · rw [hleg] at ha
          simp only [enlargedLegWord,List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hA
        · rw [he₁,hw₃,hw₄] at ha
          simp only [enlargedLegWord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with h | (rfl | rfl | rfl) | h
          · exact part a h
          · exact hA
          · exact hA
          · exact hA
          · exact dpart a h
        · rw [hw₃] at ha
          exact part a ha
        · rw [hw₄] at ha
          exact dpart a ha
      have ih := TreeAddrs.enlargedBranch_letters ta ea ws lab word sf hA hleg dec j input hin (k + 1) rest fitsRest
        efRest fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')
      intro w hw
      by_cases hb : w ∈ (ta.enlargedBranch ea ws lab A dec j (k + 1) rest).addresses
      · exact ih w hb
      · apply key
        simp only [TreeAddrs.enlargedBranch,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
          or_false] at hw ⊢
        tauto

/-- The letters of an enlarged comb satisfy `P` when its words do. -/
theorem TreeAddrs.enlargedComb_letters (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) {A : ℕ} (word : ℕ → Word) {P : ℕ → Prop} (sf : ta.StrandFits ws A) (hA : P A)
    (hleg : ws.word ea.leg = enlargedLegWord A) (hleg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (∀ g ∈ gs, ∀ a ∈ word g.input, P a.1) → (∀ g ∈ gs, ∀ l ∈ g.links, ∀ a ∈ word l.1, P a.1) →
      ∀ w ∈ (ta.enlargedComb ea ws lab A j gs).addresses, ∀ a ∈ ws.word w, P a.1
  | _, [], _, _, _, _ => by
      intro w hw a ha
      simp only [TreeAddrs.enlargedComb,Expr.addresses,List.mem_singleton] at hw
      subst hw
      rw [sf.empty] at ha
      exact absurd ha List.not_mem_nil
  | j, [g], fits, efits, hin, hl => by
      intro w hw
      simp only [TreeAddrs.enlargedComb] at hw
      exact TreeAddrs.enlargedBranch_letters ta ea ws lab word sf hA hleg g.decoder j g.input
        (hin g List.mem_cons_self) 0 g.links fits.1 efits.1 (hl g List.mem_cons_self) w hw
  | j, g :: g' :: gs, fits, efits, hin, hl => by
      intro w hw
      simp only [TreeAddrs.enlargedComb,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false] at hw
      rcases hw with (rfl | rfl) | h | h
      · intro a ha
        rw [hleg] at ha
        simp only [enlargedLegWord,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact hA
      · intro a ha
        rw [hleg2] at ha
        simp only [enlargedLegWord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact hA
      · exact TreeAddrs.enlargedBranch_letters ta ea ws lab word sf hA hleg g.decoder j g.input
          (hin g List.mem_cons_self) 0 g.links fits.1 efits.1 (hl g List.mem_cons_self) w h
      · exact TreeAddrs.enlargedComb_letters ta ea ws lab word sf hA hleg hleg2 (j + 1) (g' :: gs) fits.2 efits.2
          (fun g'' hg'' => hin g'' (List.mem_cons_of_mem _ hg''))
          (fun g'' hg'' => hl g'' (List.mem_cons_of_mem _ hg'')) w h

/-- **The words read by the enlarged recipe of an island owner** (Lemma 14.37): the letter of the current, the strand
and the words of the strips and of the inputs of the grafts; a predicate holding on the current, on the strand letter
and on the letters of the inputs and of the strip words holds on all their letters. -/
theorem islandJE_letters {ta : TreeAddrs} {ea : EnlargedAddrs} {ws : WordProgram} {ad : IslandAddrs} {N A : ℕ}
    {W : Word} {word : ℕ → Word} {gs : List GraftedDecoder} {P : ℕ → Prop} (fits : ad.Fits ws N A W)
    (sf : ta.StrandFits ws A) (ef : ea.Fits ta ws A gs) (gfits : ta.GraftsFit ws A word 0 gs) (hN : P N) (hA : P A)
    (hin : ∀ g ∈ gs, ∀ a ∈ word g.input, P a.1) (hl : ∀ g ∈ gs, ∀ l ∈ g.links, ∀ a ∈ word l.1, P a.1)
    (lab : IslandShape → ℕ) (chartL : ℕ) :
    ∀ w ∈ (islandJE ta ea ws lab A ad N chartL gs).addresses, ∀ a ∈ ws.word w, P a.1 := by
  have root : ∀ a ∈ ws.word ea.root, P a.1 := by
    intro a ha
    rw [ef.root] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> exact hA
  intro w hw
  simp only [islandJE,TreeAddrs.enlargedTree,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at hw
  rcases hw with (rfl | rfl) | (rfl | rfl) | h
  · intro a ha
    rw [fits.input] at ha
    rw [List.mem_singleton.mp ha]
    exact hN
  · exact root
  · exact root
  · intro a ha
    rw [ef.leg] at ha
    simp only [enlargedLegWord,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact hA
  · exact TreeAddrs.enlargedComb_letters ta ea ws lab word sf hA ef.leg ef.leg2 0 gs gfits ef.grafts hin hl w h

section Owner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The vacuum factors of an island owner (Lemma 14.20): the vacuum of the bank of its shore in its place, the empty
identity in the other. -/
theorem ReplayTable.islandVacua_factors (s : Bool) (e : ℕ) (vac : Expr) (ws : WordProgram) (he : ws.word e = [])
    (hvac : ∃ l ∈ T.vacua s, ∃ x y, vac = .coupon l x y) :
    ∃ vb va, islandVacua s e vac = .tensor vb va ∧ T.VacuumFactor ws true vb ∧ T.VacuumFactor ws false va := by
  cases s
  · exact ⟨.identity e,vac,rfl,Or.inl ⟨e,rfl,he⟩,Or.inr hvac⟩
  · exact ⟨vac,.identity e,rfl,Or.inr hvac,Or.inl ⟨e,rfl,he⟩⟩

variable {T} {X : T.FoldedExtraction}

/-- **The coupons of an island owner are labels of the record** (Lemmas 14.22 and 14.34). -/
theorem IslandGrammar.mem_recordLabels {s : Bool} {I : T.IslandCompletion X s} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {ws : WordProgram} {J : Expr} (g : IslandGrammar I ω ws J) : ∀ l ∈ J.labels, l ∈ T.recordLabels := by
  intro l hl
  have chart := I.chartMem ω hω
  have raw := I.chartRawMem ω hω
  rcases g.1 l hl with rfl | rfl | rfl | h | rfl | h | h
  · cases s <;> simp [ReplayTable.recordLabels,chart]
  · cases s <;> simp [ReplayTable.recordLabels,raw]
  · cases s <;> simp [ReplayTable.recordLabels]
  · cases s <;> simp [ReplayTable.recordLabels,h]
  · simp [ReplayTable.recordLabels]
  · simp [ReplayTable.recordLabels,h]
  · unfold ReplayTable.recordLabels
    cases s
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h

/-- **The map part of an island owner is an island probe** (Lemmas 14.36 and 14.37): its coupons are labels of the
record and it reads words of old letters and of the strand of its shore. -/
theorem IslandGrammar.islandRecipe {s : Bool} {I : T.IslandCompletion X s} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {ws : WordProgram} {J : Expr} (g : IslandGrammar I ω ws J) : T.IslandRecipe ws J := by
  refine ⟨g.mem_recordLabels hω,fun w hw a ha => ?_⟩
  rcases g.2 w hw a ha with h | h
  · exact Or.inl h
  · cases s
    · exact Or.inr (Or.inl (by simpa [PhysicalLabels.strand] using h))
    · exact Or.inr (Or.inr (Or.inl (by simpa [PhysicalLabels.strand] using h)))

/-- **An island owner is a node of the record** (Lemmas 14.22 and 14.34): the vacuum is an old coupon on the dual letter
of its current, and the map part is an island probe, on words of old letters and of the strand of its shore. -/
theorem IslandOwner.recordNode {s : Bool} {I : T.IslandCompletion X s} {m : Macro} {v : MacroVertex}
    {recipe : Expr} (hv : v.1 = .inr recipe) (h : IslandOwner I m.1 recipe) : T.RecordNode m v := by
  obtain ⟨e,ω,src,tgt,J,rfl,he,hω,hs,ht,g⟩ := h
  have probe := g.islandRecipe hω
  refine Or.inr ⟨_,hv,fun l hl => ?_,fun w hw a ha => ?_⟩
  · have hl' : l = ω ∨ l ∈ J.labels := by
      cases s <;> simpa [islandVacua,Expr.labels] using hl
    rcases hl' with rfl | h'
    · simp [ReplayTable.recordLabels,T.vacuaOld s _ hω]
    · exact probe.1 l h'
  · have hw' : w = e ∨ w = src ∨ w = tgt ∨ w ∈ J.addresses := by
      cases s <;> simp [islandVacua,Expr.addresses] at hw <;> tauto
    rcases hw' with rfl | rfl | rfl | h'
    · rw [he] at ha
      exact absurd ha List.not_mem_nil
    · rw [hs] at ha
      exact absurd ha List.not_mem_nil
    · rw [ht,List.mem_singleton] at ha
      rw [ha]
      exact Or.inl (X.letterOld s _ hω)
    · rcases g.2 w h' a ha with h | h
      · exact Or.inl h
      · cases s
        · exact Or.inr (Or.inl (by simpa [PhysicalLabels.strand] using h))
        · exact Or.inr (Or.inr (by simpa [PhysicalLabels.strand] using h))

variable (T) (lab : IslandShape → ℕ)

/-- **The owner of a root tree is an island owner** (Lemmas 14.22 and 14.37): the vacuum of the bank of its shore on
the dual letter of its current, and the enlarged recipe of an island owner, whose coupons are island labels of the
shore and the decoders of the grafts, on words of old letters and of the strand of the shore, when the labels `lab` of
the shapes on the strand of the shore are its island labels (as `T.islandLabel`, `islandLabel_mem_islandLabels`). -/
theorem RootTree.owner_islandOwner (t : RootTree) (I : T.IslandCompletion X t.shore)
    (hlab : ∀ sh, (sh = .cu (T.L.strand t.shore) ∨ sh = .dp (T.L.strand t.shore) ∨
      (∃ Y, sh = .sl (T.L.strand t.shore) Y) ∨ (∃ Z, sh = .dl (T.L.strand t.shore) Z) ∨
      ∃ N, ∃ ch ∈ T.charts t.shore, sh = .cl (T.L.strand t.shore) N ch) → lab sh ∈ T.islandLabels t.shore)
    (m : Macro) (wf : m.WellFormed)
    (good : t.Good T (macroWord m)) (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) {ω : ℕ}
    (hω : ω ∈ T.vacua t.shore) :
    ∀ recipe, (t.owner T lab m (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1 = .inr recipe →
      IslandOwner I (t.retire T lab m (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1 recipe := by
  intro recipe hr
  simp only [RootTree.owner,Sum.inr.injEq] at hr
  subst hr
  obtain ⟨fits,sf,-,gfits,ef⟩ := t.ownerFits T m wf good sub hℓ (X.vacLetter ω)
  refine ⟨_,ω,_,_,_,rfl,fits.empty,hω,fits.empty,fits.input,?_,?_⟩
  · intro l hl
    rcases islandJE_labels _ _ _ _ _ _ _ _ _ l hl with rfl | rfl | rfl | ⟨Y,rfl⟩ | ⟨Z,rfl⟩ | ⟨g,hg,rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlab _
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,I.chartRawMem ω hω,rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlab _ (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlab _ (Or.inr (Or.inl rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlab _ (Or.inr (Or.inr (Or.inl ⟨Y,rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlab _
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨Z,rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (good.decoders g hg))))
  · exact islandJE_letters (P := fun x => x ∈ T.oldLetters ∨ x = T.L.strand t.shore) fits sf ef gfits
      (Or.inl (X.letterOld t.shore ω hω)) (Or.inr rfl) (fun g hg a ha => Or.inl (good.inputsOld g hg a ha))
      (fun g hg l hl a ha => Or.inl (((good.chains g hg).2 l hl).2.1 a ha)) _ _

/-- **The owner of a root tree is in the owner normal form** (Lemmas 14.20 and 14.22): its map part is natural for the
passages of both strands. The plain recipe of the island owner on the same words is natural for both: for the own
strand by the column law of the chart; for the opposite strand since the island state is natural for it
(`RootTree.state_natural`) and the contour word, based at the source one, carries the source cube
(`ReplayTable.IslandCompletion.completes`). The enlarged recipe has the values of the plain one on valid colourings
(`islandJE_eval`), and naturality reads only these values (`IsNaturalMap.congr_valid`). -/
theorem RootTree.owner_normalForm (t : RootTree) (I : T.IslandCompletion X t.shore) (cubes : T.OldWordCubes)
    (hcl : T.EnlargedClosureLaw lab t.shore) (hcu : T.EnlargedUnitLaw lab t.shore)
    (hdp : T.EnlargedSplitLaw lab t.shore) (hsl : T.EnlargedStripLaw lab t.shore) (hdl : T.EnlargedLeafLaw lab t.shore)
    (m : Macro) (wf : m.WellFormed) (good : t.Good T (macroWord m)) (sub : (t.nodes T).Subperm m.2.2)
    (inputsBased : ∀ g ∈ t.grafts, PathChain T.letterPath 1 (macroWord m g.input)) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs)
    {ω : ℕ} (hω : ω ∈ T.vacua t.shore)
    (range : IslandRangeConj T X t.shore I.chart ω (t.portWord (macroWord m)) (t.state T (macroWord m))) :
    ∀ recipe, (t.owner T lab m (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1 = .inr recipe →
      T.OwnerNormalForm (t.retire T lab m (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1 recipe := by
  intro recipe hr
  simp only [RootTree.owner,Sum.inr.injEq] at hr
  subst hr
  obtain ⟨fits,sf,hlegs,gfits,ef⟩ := t.ownerFits T m wf good sub hℓ (X.vacLetter ω)
  set word := macroWord m with hword
  set ws := m.1 ++ islandProgramE m.address m.1.length (X.vacLetter ω) ℓ t with hws
  set ta := treeAddrs m.address m.1.length ℓ t with hta
  set ea := enlargedAddrs m.address m.1.length (X.vacLetter ω) ℓ t with hea
  set ad := islandAddrs m.address m.1.length ℓ t with had
  set Ψ := ta.treeExpr T.L.copy (T.strip t.shore) t.grafts with hΨdef
  have oldW : ∀ a ∈ t.portWord word, a.1 ∈ T.oldLetters := good.portWord_old T
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, word l.2.1 = word l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  have hsrc : Ψ.src ws = [] := sf.empty
  have htgt : Ψ.tgt ws = t.portWord word := by
    show (ta.branches (T.strip t.shore) 0 t.grafts).tgt ws = _
    rw [ta.branches_tgt ws (T.strip t.shore) word sf 0 t.grafts gfits same,graftsWord_eq_portWord]
  have goodG : ∀ g ∈ t.grafts, g.decoder ∈ T.decoders t.shore ∧
      ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters :=
    fun g hg => ⟨good.decoders g hg,fun l hl => ⟨((good.chains g hg).2 l hl).1,((good.chains g hg).2 l hl).2.1⟩⟩
  have hΨ : ∀ u, Valid T.alphabet.dim (t.portWord word) u → Ψ.eval T.alphabet ws u [] = t.state T word u := by
    intro u vu
    rw [← graftsWord_eq_portWord] at vu
    exact ta.treeExpr_eval T ws t sf hlegs gfits goodG good.nonempty u vu
  -- the completion law of the island
  have comp := I.completes ω hω (t.portWord word) oldW (cubes _ oldW (RootTree.portWord_based good inputsBased))
    (t.state T word) (RootTree.state_natural cubes good) range
  have dimN : T.alphabet.dim (X.vacLetter ω) = T.old.dim (X.vacLetter ω) := T.dim_old (X.letterOld t.shore ω hω)
  have oldN : ∀ a ∈ [(X.vacLetter ω,true)], a.1 ∈ T.oldLetters := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact X.letterOld t.shore ω hω
  have cand := fun r (vr : Valid T.alphabet.dim (t.portWord word) r) t' (ht' : t' < T.old.dim (X.vacLetter ω)) =>
    islandJ_candidate I ω hω (t.portWord word) oldW Ψ (t.state T word) ws ad fits hsrc htgt hΨ r vr t' ht'
  -- the plain recipe is natural for both passages
  have natJ : ∀ s', IsNaturalMap T.alphabet.dim T.q (T.pass s')
      ((islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).src ws) ((islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).tgt ws)
      ((islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).eval T.alphabet ws) := by
    intro s'
    rw [islandJ_src ws (I.chartRaw ω) (T.strip t.shore) Ψ fits,islandJ_tgt ws (I.chartRaw ω) (T.strip t.shore) Ψ fits]
    intro i j hi hj y' x vy' vx
    obtain ⟨t',ht',rfl⟩ := singleton_valid_iff.mp vx
    have ht'' : t' < T.old.dim (X.vacLetter ω) := dimN ▸ ht'
    have e := comp.2 s' i j hi hj y' [t'] (T.valid_old_dim oldW vy') (valid_singleton_lt ht'')
    have lhs : sumOver T.alphabet.dim (t.portWord word) (fun y => wordBlock T.q (T.pass s') (t.portWord word) j i y' y *
          (islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).eval T.alphabet ws y [t']) =
        sumOver T.old.dim (t.portWord word) (fun y => wordBlock T.q (T.pass s') (t.portWord word) j i y' y *
          islandCandidate T X t.shore I.chart (I.candidateScale ω : K) ω (t.portWord word) (t.state T word) t' y) := by
      rw [← T.sumOver_old_dim _ oldW]
      exact sumOver_congr T.alphabet.dim _ fun y vy => by rw [cand y vy t' ht'']
    have rhs : sumOver T.alphabet.dim [(X.vacLetter ω,true)] (fun x' =>
          (islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).eval T.alphabet ws y' x' *
            wordBlock T.q (T.pass s') [(X.vacLetter ω,true)] j i x' [t']) =
        sumOver T.old.dim [(X.vacLetter ω,true)] (fun x' =>
          islandCandidate T X t.shore I.chart (I.candidateScale ω : K) ω (t.portWord word) (t.state T word)
              (x'.headD 0) y' * wordBlock T.q (T.pass s') [(X.vacLetter ω,true)] j i x' [t']) := by
      rw [← T.sumOver_old_dim _ oldN]
      refine sumOver_congr T.alphabet.dim _ fun x' vx' => ?_
      obtain ⟨t'',ht''',rfl⟩ := singleton_valid_iff.mp vx'
      rw [cand y' vy' t'' (dimN ▸ ht''')]
      rfl
    rw [lhs,rhs]
    exact e
  -- the enlarged recipe has the values of the plain one on valid colourings
  have typedE := typed_islandJE ta ea ws lab ad (I.chartRaw ω) fits.input sf ef gfits same good.nonempty
  have valE : ∀ y x, Valid T.alphabet.dim ((islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).tgt ws) y →
      Valid T.alphabet.dim ((islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).src ws) x →
      (islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).eval T.alphabet ws y x =
        (t.ownerMap T lab m (X.vacLetter ω) (I.chartRaw ω) ℓ).eval T.alphabet ws y x := by
    intro y x vy vx
    rw [islandJ_tgt ws (I.chartRaw ω) (T.strip t.shore) Ψ fits] at vy
    rw [islandJ_src ws (I.chartRaw ω) (T.strip t.shore) Ψ fits] at vx
    obtain ⟨tt,htt,rfl⟩ := singleton_valid_iff.mp vx
    exact (islandJE_eval T ws ta ea lab ad (X.vacLetter ω) (I.chartRaw ω)
      (by rw [graftsWord_eq_portWord]; exact fits) sf ef gfits same good.nonempty hlegs hcl
      (I.chartRawMem ω hω) hcu hdp hsl hdl y (by rw [graftsWord_eq_portWord]; exact vy) tt htt).symm
  have eS : (t.ownerMap T lab m (X.vacLetter ω) (I.chartRaw ω) ℓ).src ws =
      (islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).src ws :=
    typedE.2.1.trans (islandJ_src ws (I.chartRaw ω) (T.strip t.shore) Ψ fits).symm
  have eT : (t.ownerMap T lab m (X.vacLetter ω) (I.chartRaw ω) ℓ).tgt ws =
      (islandJ (I.chartRaw ω) (T.strip t.shore) Ψ ad).tgt ws :=
    typedE.2.2.trans ((graftsWord_eq_portWord word t).trans
      (islandJ_tgt ws (I.chartRaw ω) (T.strip t.shore) Ψ fits).symm)
  have natJE : ∀ s', IsNaturalMap T.alphabet.dim T.q (T.pass s')
      ((t.ownerMap T lab m (X.vacLetter ω) (I.chartRaw ω) ℓ).src ws)
      ((t.ownerMap T lab m (X.vacLetter ω) (I.chartRaw ω) ℓ).tgt ws)
      ((t.ownerMap T lab m (X.vacLetter ω) (I.chartRaw ω) ℓ).eval T.alphabet ws) := by
    intro s'
    rw [eS,eT]
    exact (natJ s').congr_valid valE
  obtain ⟨vb,va,hv,fb,fa⟩ := T.islandVacua_factors t.shore (islandAt m.address m.1.length ℓ t 0)
    (.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1)) ws fits.empty ⟨ω,hω,_,_,rfl⟩
  exact ⟨vb,va,_,by rw [hv],fb,fa,natJE⟩

end Owner

end SymPlGH.Record.Direct
