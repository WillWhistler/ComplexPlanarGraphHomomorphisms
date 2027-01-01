module

public import SymPlGH.Paper.Section14PlusRunLetterClass
public import SymPlGH.Paper.Section14RecordPlusRunsTaggedTransfer
public import SymPlGH.Paper.Section14DecorationsRecordNames

/-!
# The letters of the runs off the colour wires carry no colour letter (Section 14.10, Lemma 14.47)

The expansion with readers `D⁺` (`Record.plusD`) and the tagged expansion (`Record.plusTagged`) agree except at the
legs, where the first has a reader, a selection or an identity of one letter and the second a marker of the same
letter (`legRel_plusD`). A join of `D⁺` is a join of the tagged expansion at letters at the same places, or a join
inside a leg of `D⁺` (`joins_legRelL`); the colour bits at letters at the same places agree
(`colAt_letterRelL_plusD`). Hence the colour bit is constant along the runs of `D⁺` (`Record.colAt_runLinked_plusD`).
The letter at a place off the colour wires of an occurrence of a node carries no colour letter (`colAt_occ_labD`), and
the occurrences on the paths of the ribbon diagram are occurrences of `D⁺` (`Record.colAt_block_plusD`). So no letter
of the runs of the letters off the colour wires is a colour letter (`labRun_colAt_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section GenericL

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- The letters of a leaf whose number is `o`: those of its source and of its target. -/
def leafRunLetters (c : CExpr R₀.signature) (o : ℕ) : List (ℕ × ℕ) := (runSrc ws c o ++ runTgt ws c o).map Prod.fst

/-- **Two letters at one place of two expressions agreeing except at the legs**: equal, at a leaf common to both that
is not a leg; or letters of two leaves related at the legs, at the same number. -/
def LetterRelL (R : CExpr R₀.signature → CExpr R₀.signature → Prop) (c d : CExpr R₀.signature) (o : ℕ)
    (x' x : ℕ × ℕ) : Prop :=
  (x' = x ∧ ∃ c₀, (x.1, c₀) ∈ leavesFrom c o ∧ (x.1, c₀) ∈ leavesFrom d o ∧ PlainLeaf c₀) ∨
  ∃ c₀ d₀, x'.1 = x.1 ∧ R c₀ d₀ ∧ (x.1, c₀) ∈ leavesFrom c o ∧ (x.1, d₀) ∈ leavesFrom d o ∧
    x' ∈ leafRunLetters ws c₀ x.1 ∧ x ∈ leafRunLetters ws d₀ x.1

theorem LetterRelL.mono {R : CExpr R₀.signature → CExpr R₀.signature → Prop} {c d c' d' : CExpr R₀.signature}
    {o o' : ℕ} (hc : ∀ e ∈ leavesFrom c o, e ∈ leavesFrom c' o') (hd : ∀ e ∈ leavesFrom d o, e ∈ leavesFrom d' o')
    {x' x : ℕ × ℕ} (h : LetterRelL ws R c d o x' x) : LetterRelL ws R c' d' o' x' x := by
  rcases h with ⟨h1, c₀, h2, h3, h4⟩ | ⟨c₀, d₀, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h1, c₀, hc _ h2, hd _ h3, h4⟩
  · exact Or.inr ⟨c₀, d₀, h1, h2, hc _ h3, hd _ h4, h5, h6⟩

theorem forall₂_getElem?_rev {α β : Type} {Rel : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rel l l' → ∀ {k : ℕ} {x' : β}, l'[k]? = some x' →
      ∃ x, l[k]? = some x ∧ Rel x x'
  | [], [], .nil, k, x', h => by simp at h
  | a :: l, b :: l', .cons hab hrest, k, x', h => by
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨a, rfl, hab⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact forall₂_getElem?_rev hrest h

theorem isLeaf_of_plain {c : CExpr R₀.signature} (h : PlainLeaf c) : IsLeaf c := by
  cases c <;> simp_all [PlainLeaf, IsLeaf]

theorem mem_leavesFrom_leaf {c : CExpr R₀.signature} (hc : IsLeaf c) {o : ℕ} {z : ℕ × ℕ} (hz : z.1 = o) :
    (z.1, c) ∈ leavesFrom c o := by
  rw [hz, (leavesFrom_leaf hc o).1]; exact List.mem_singleton_self _

theorem leafRunLetters_fst {c : CExpr R₀.signature} (hc : IsLeaf c) {o : ℕ} {z : ℕ × ℕ} (hz : z ∈ leafRunLetters ws c o) :
    z.1 = o := by
  simp only [leafRunLetters, List.mem_map, List.mem_append] at hz
  obtain ⟨p, hp | hp, rfl⟩ := hz
  · exact (leaf_letters_fst ws hc o).1 p hp
  · exact (leaf_letters_fst ws hc o).2 p hp

/-- The two letters of a join inside a leaf lie at that leaf. -/
theorem runJoins_leaf_fst {c : CExpr R₀.signature} (hc : IsLeaf c) {o : ℕ} {x y : ℕ × ℕ} {φ : Bool}
    (h : RunJoins ws c o x y φ) : x.1 = o ∧ y.1 = o := by
  cases c <;> simp only [RunJoins, IsLeaf] at h hc
  all_goals first
    | (obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨j, -, rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩)

variable {R : CExpr R₀.signature → CExpr R₀.signature → Prop}
  (hR : ∀ c d, R c d → IsLeaf c ∧ IsLeaf d ∧ ¬ PlainLeaf c ∧ ∀ o,
    (runSrc ws c o).length = (runSrc ws d o).length ∧ (runTgt ws c o).length = (runTgt ws d o).length)

include hR in
/-- **The letters of the sources of two expressions agreeing except at the legs** stand at the same places. -/
theorem runSrc_legRelL : ∀ {c d : CExpr R₀.signature}, LegRel R c d → ∀ o,
    List.Forall₂ (fun p p' => LetterRelL ws R c d o p.1 p'.1) (runSrc ws c o) (runSrc ws d o)
  | _, _, .plain (c := c) hp, o => by
      have hl := isLeaf_of_plain hp
      have hf := (leaf_letters_fst ws hl o).1
      rw [List.forall₂_same]
      intro p hp'
      exact Or.inl ⟨rfl, c, mem_leavesFrom_leaf hl (hf p hp'), mem_leavesFrom_leaf hl (hf p hp'), hp⟩
  | _, _, .leg (c := c) (d := d) h, o => by
      obtain ⟨hc, hd, -, hlen⟩ := hR c d h
      have hfc := (leaf_letters_fst ws hc o).1
      have hfd := (leaf_letters_fst ws hd o).1
      rw [List.forall₂_iff_get]
      refine ⟨(hlen o).1, fun i h1 h2 => Or.inr ⟨c, d, ?_, h, ?_, ?_, ?_, ?_⟩⟩
      · rw [hfc _ (List.get_mem _ _), hfd _ (List.get_mem _ _)]
      · exact mem_leavesFrom_leaf hc (hfd _ (List.get_mem _ _))
      · exact mem_leavesFrom_leaf hd (hfd _ (List.get_mem _ _))
      · rw [hfd _ (List.get_mem _ _)]
        exact List.mem_map.2 ⟨_, List.mem_append_left _ (List.get_mem _ _), rfl⟩
      · rw [hfd _ (List.get_mem _ _)]
        exact List.mem_map.2 ⟨_, List.mem_append_left _ (List.get_mem _ _), rfl⟩
  | _, _, .comp (f := f) (f' := f') (g := g) (g' := g') hf hg, o => by
      have := runSrc_legRelL hf o
      simp only [runSrc]
      exact this.imp fun p p' hp => LetterRelL.mono ws
        (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he)
        (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he) hp
  | _, _, .tensor (f := f) (f' := f') (g := g) (g' := g') hf hg, o => by
      have h1 := runSrc_legRelL hf o
      have h2 := runSrc_legRelL hg (o + leafCount f)
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      simp only [runSrc]
      rw [← hlc]
      exact List.rel_append
        (h1.imp fun p p' hp => LetterRelL.mono ws
          (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he)
          (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he) hp)
        (h2.imp fun p p' hp => LetterRelL.mono ws
          (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inr he)
          (fun e he => by simp only [leavesFrom, List.mem_append]; rw [← hlc]; exact Or.inr he) hp)

include hR in
/-- **The letters of the targets of two expressions agreeing except at the legs** stand at the same places. -/
theorem runTgt_legRelL : ∀ {c d : CExpr R₀.signature}, LegRel R c d → ∀ o,
    List.Forall₂ (fun p p' => LetterRelL ws R c d o p.1 p'.1) (runTgt ws c o) (runTgt ws d o)
  | _, _, .plain (c := c) hp, o => by
      have hl := isLeaf_of_plain hp
      have hf := (leaf_letters_fst ws hl o).2
      rw [List.forall₂_same]
      intro p hp'
      exact Or.inl ⟨rfl, c, mem_leavesFrom_leaf hl (hf p hp'), mem_leavesFrom_leaf hl (hf p hp'), hp⟩
  | _, _, .leg (c := c) (d := d) h, o => by
      obtain ⟨hc, hd, -, hlen⟩ := hR c d h
      have hfc := (leaf_letters_fst ws hc o).2
      have hfd := (leaf_letters_fst ws hd o).2
      rw [List.forall₂_iff_get]
      refine ⟨(hlen o).2, fun i h1 h2 => Or.inr ⟨c, d, ?_, h, ?_, ?_, ?_, ?_⟩⟩
      · rw [hfc _ (List.get_mem _ _), hfd _ (List.get_mem _ _)]
      · exact mem_leavesFrom_leaf hc (hfd _ (List.get_mem _ _))
      · exact mem_leavesFrom_leaf hd (hfd _ (List.get_mem _ _))
      · rw [hfd _ (List.get_mem _ _)]
        exact List.mem_map.2 ⟨_, List.mem_append_right _ (List.get_mem _ _), rfl⟩
      · rw [hfd _ (List.get_mem _ _)]
        exact List.mem_map.2 ⟨_, List.mem_append_right _ (List.get_mem _ _), rfl⟩
  | _, _, .comp (f := f) (f' := f') (g := g) (g' := g') hf hg, o => by
      have h2 := runTgt_legRelL hg (o + leafCount f)
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      simp only [runTgt]
      rw [← hlc]
      exact h2.imp fun p p' hp => LetterRelL.mono ws
        (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inr he)
        (fun e he => by simp only [leavesFrom, List.mem_append]; rw [← hlc]; exact Or.inr he) hp
  | _, _, .tensor (f := f) (f' := f') (g := g) (g' := g') hf hg, o => by
      have h1 := runTgt_legRelL hf o
      have h2 := runTgt_legRelL hg (o + leafCount f)
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      simp only [runTgt]
      rw [← hlc]
      exact List.rel_append
        (h1.imp fun p p' hp => LetterRelL.mono ws
          (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he)
          (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he) hp)
        (h2.imp fun p p' hp => LetterRelL.mono ws
          (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inr he)
          (fun e he => by simp only [leavesFrom, List.mem_append]; rw [← hlc]; exact Or.inr he) hp)

include hR in
/-- **A join of the second of two expressions agreeing except at the legs** is a join of the first at letters at the
same places, or a join inside a leg of the second. -/
theorem joins_legRelL : ∀ {c d : CExpr R₀.signature}, LegRel R c d → ∀ o {x y : ℕ × ℕ} {φ : Bool},
    RunJoins ws d o x y φ →
    (∃ x' y' φ', LetterRelL ws R c d o x' x ∧ LetterRelL ws R c d o y' y ∧ RunJoins ws c o x' y' φ') ∨
    (∃ o₀ c₀ d₀, R c₀ d₀ ∧ (o₀, c₀) ∈ leavesFrom c o ∧ (o₀, d₀) ∈ leavesFrom d o ∧ RunJoins ws d₀ o₀ x y φ)
  | _, _, .plain (c := c) hp, o, x, y, φ, h => by
      have hl := isLeaf_of_plain hp
      obtain ⟨hx, hy⟩ := runJoins_leaf_fst ws hl h
      exact Or.inl ⟨x, y, φ, Or.inl ⟨rfl, c, mem_leavesFrom_leaf hl hx, mem_leavesFrom_leaf hl hx, hp⟩,
        Or.inl ⟨rfl, c, mem_leavesFrom_leaf hl hy, mem_leavesFrom_leaf hl hy, hp⟩, h⟩
  | _, _, .leg (c := c) (d := d) hcd, o, x, y, φ, h => by
      obtain ⟨hc, hd, -⟩ := hR c d hcd
      exact Or.inr ⟨o, c, d, hcd, by rw [(leavesFrom_leaf hc o).1]; exact List.mem_singleton_self _,
        by rw [(leavesFrom_leaf hd o).1]; exact List.mem_singleton_self _, h⟩
  | _, _, .comp (f := f) (f' := f') (g := g) (g' := g') hf hg, o, x, y, φ, h => by
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      have hl : ∀ e ∈ leavesFrom f o, e ∈ leavesFrom (.comp f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he
      have hr : ∀ e ∈ leavesFrom g (o + leafCount f), e ∈ leavesFrom (.comp f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inr he
      have hl' : ∀ e ∈ leavesFrom f' o, e ∈ leavesFrom (.comp f' g') o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he
      have hr' : ∀ e ∈ leavesFrom g' (o + leafCount f), e ∈ leavesFrom (.comp f' g') o := fun e he => by
        simp only [leavesFrom, List.mem_append]; rw [← hlc]; exact Or.inr he
      simp only [RunJoins] at h
      rw [← hlc] at h
      rcases h with h | h | ⟨k, a, b, h1, h2, rfl⟩
      · rcases joins_legRelL hf o h with ⟨x', y', φ', h1, h2, h3⟩ | ⟨o₀, c₀, d₀, h1, h2, h3, h4⟩
        · exact Or.inl ⟨x', y', φ', LetterRelL.mono ws hl hl' h1, LetterRelL.mono ws hl hl' h2, Or.inl h3⟩
        · exact Or.inr ⟨o₀, c₀, d₀, h1, hl _ h2, hl' _ h3, h4⟩
      · rcases joins_legRelL hg (o + leafCount f) h with ⟨x', y', φ', h1, h2, h3⟩ | ⟨o₀, c₀, d₀, h1, h2, h3, h4⟩
        · exact Or.inl ⟨x', y', φ', LetterRelL.mono ws hr hr' h1, LetterRelL.mono ws hr hr' h2, Or.inr (Or.inl h3)⟩
        · exact Or.inr ⟨o₀, c₀, d₀, h1, hr _ h2, hr' _ h3, h4⟩
      · obtain ⟨⟨px, pa⟩, hp, hpr⟩ := forall₂_getElem?_rev (runTgt_legRelL ws hR hf o) h1
        obtain ⟨⟨qy, qb⟩, hq, hqr⟩ := forall₂_getElem?_rev (runSrc_legRelL ws hR hg (o + leafCount f)) h2
        exact Or.inl ⟨px, qy, pa != qb, LetterRelL.mono ws hl hl' hpr, LetterRelL.mono ws hr hr' hqr,
          Or.inr (Or.inr ⟨k, pa, qb, hp, hq, rfl⟩)⟩
  | _, _, .tensor (f := f) (f' := f') (g := g) (g' := g') hf hg, o, x, y, φ, h => by
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      have hl : ∀ e ∈ leavesFrom f o, e ∈ leavesFrom (.tensor f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he
      have hr : ∀ e ∈ leavesFrom g (o + leafCount f), e ∈ leavesFrom (.tensor f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inr he
      have hl' : ∀ e ∈ leavesFrom f' o, e ∈ leavesFrom (.tensor f' g') o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he
      have hr' : ∀ e ∈ leavesFrom g' (o + leafCount f), e ∈ leavesFrom (.tensor f' g') o := fun e he => by
        simp only [leavesFrom, List.mem_append]; rw [← hlc]; exact Or.inr he
      simp only [RunJoins] at h
      rw [← hlc] at h
      rcases h with h | h
      · rcases joins_legRelL hf o h with ⟨x', y', φ', h1, h2, h3⟩ | ⟨o₀, c₀, d₀, h1, h2, h3, h4⟩
        · exact Or.inl ⟨x', y', φ', LetterRelL.mono ws hl hl' h1, LetterRelL.mono ws hl hl' h2, Or.inl h3⟩
        · exact Or.inr ⟨o₀, c₀, d₀, h1, hl _ h2, hl' _ h3, h4⟩
      · rcases joins_legRelL hg (o + leafCount f) h with ⟨x', y', φ', h1, h2, h3⟩ | ⟨o₀, c₀, d₀, h1, h2, h3, h4⟩
        · exact Or.inl ⟨x', y', φ', LetterRelL.mono ws hr hr' h1, LetterRelL.mono ws hr hr' h2, Or.inr h3⟩
        · exact Or.inr ⟨o₀, c₀, d₀, h1, hr _ h2, hr' _ h3, h4⟩

end GenericL

section PlusColour

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The colour bit at a letter of a marker** is the colour bit of its letter. -/
theorem colour_legTag (hinj : Cat.LettersApart) {i j o : ℕ} {a : Letter} (ha : a ∈ Cat.letters) {o₀ : ℕ}
    {x : ℕ × ℕ} (hx : x ∈ leafRunLetters (Record.tws Cat K r) (Cat.legTag r.program i j o a) o₀) :
    ((leafLetterF Cat r.program (Cat.legTag r.program i j o a) x.2).map (colF Cat)).getD false =
      colF Cat (P.X.letterOf a) := by
  have hw : portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true) = [(a.1, !a.2)] := by
    simp [portWordAt, Cat.word_leafAddr r.program a ha, WordNode.dualWord]
  have hw' : portWordAt (Record.tws Cat K r) (Cat.leafAddr r.program a, true) = [(a.1, !a.2)] := hw
  simp [leafRunLetters, PlusCatalogue.legTag, runSrc, runTgt, lettersAt, hw'] at hx
  rcases hx with rfl | rfl <;> simp [leafLetterF, PlusCatalogue.legTag, hw, colF_flip hinj ha]

/-- **The colour bit at a letter of a leg of `D⁺`** is the colour bit of its letter. -/
theorem colour_legD {starts : ℕ → ℕ → ℕ → Bool} {i j o : ℕ} {a : Letter} (ha : a ∈ Cat.letters) {o₀ : ℕ}
    {x : ℕ × ℕ} (hx : x ∈ leafRunLetters (Record.tws Cat K r) (Record.legD Cat K r starts i j o a) o₀) :
    ((leafLetterF Cat r.program (Record.legD Cat K r starts i j o a) x.2).map (colF Cat)).getD false =
      colF Cat (P.X.letterOf a) := by
  have hw : portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, false) = [a] := by
    simp [portWordAt, Cat.word_leafAddr r.program a ha]
  have hw' : portWordAt (Record.tws Cat K r) (Cat.leafAddr r.program a, false) = [a] := hw
  simp only [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg] at hx ⊢
  split_ifs at hx ⊢ <;> simp [leafRunLetters, runSrc, runTgt, lettersAt, hw'] at hx <;>
    rcases hx with rfl | rfl <;> simp [leafLetterF, hw]

/-- The letters of a join inside a leg of `D⁺` are letters of the leg. -/
theorem leafRunLetters_of_joins_legD {starts : ℕ → ℕ → ℕ → Bool} {i j o : ℕ} {a : Letter} {o₀ : ℕ} {x y : ℕ × ℕ}
    {φ : Bool} (h : RunJoins (Record.tws Cat K r) (Record.legD Cat K r starts i j o a) o₀ x y φ) :
    x ∈ leafRunLetters (Record.tws Cat K r) (Record.legD Cat K r starts i j o a) o₀ ∧
      y ∈ leafRunLetters (Record.tws Cat K r) (Record.legD Cat K r starts i j o a) o₀ := by
  simp only [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg] at h ⊢
  split_ifs at h ⊢ <;> simp [RunJoins] at h <;> simp [leafRunLetters, runSrc, runTgt, lettersAt, h]

/-- **The colour bits at letters at one place** of the tagged expansion and of `D⁺` agree. -/
theorem colAt_letterRelL_plusD (hinj : Cat.LettersApart) {x' x : ℕ × ℕ}
    (h : LetterRelL (Record.tws Cat K r) (LegPairD Cat K r) (Record.plusTagged Cat K r).2 (Record.plusD Cat K r) 0
      x' x) :
    colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x' =
      colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x := by
  rcases h with ⟨rfl, c₀, hT, hD, -⟩ | ⟨c₀, d₀, h1, hpair, hT, hD, hx', hx⟩
  · obtain ⟨x1, x2⟩ := x'
    rw [colAt_of_leaf (leavesFrom_nodup _ 0) hT x2, colAt_of_leaf (leavesFrom_nodup _ 0) hD x2]
  · obtain ⟨⟨i, j, o, a, ha, rfl, rfl⟩, -⟩ := hpair
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := x'
    simp only at h1
    subst h1
    rw [colAt_of_leaf (leavesFrom_nodup _ 0) hT y2, colAt_of_leaf (leavesFrom_nodup _ 0) hD x2,
      colour_legTag hinj ha hx', colour_legD ha hx]

/-- **The colour bit is constant along every run of `D⁺`**, at a well-typed covered record whose content is a box on
the empty string. -/
theorem Record.colAt_runLinked_plusD (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) {x y : ℕ × ℕ}
    (h : RunLinked (Record.tws Cat K r) (Record.plusD Cat K r) x y) :
    colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x =
      colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) y := by
  have hLR := legRel_plusD Cat K r htr hcov
  have hR : ∀ c d, LegPairD Cat K r c d → _ := fun c d h => legPairD_props Cat K r h
  induction h with
  | rel u v huv =>
      obtain ⟨φ, hj⟩ := huv
      rcases joins_legRelL (Record.tws Cat K r) hR hLR 0 hj with ⟨x', y', φ', h1, h2, h3⟩ |
        ⟨o₀, c₀, d₀, hp, -, hD, hj'⟩
      · rw [← colAt_letterRelL_plusD hinj h1, ← colAt_letterRelL_plusD hinj h2]
        exact Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords (Relation.EqvGen.rel _ _ ⟨φ', h3⟩)
      · obtain ⟨⟨i, j, o, a, ha, rfl, rfl⟩, -, hd, -⟩ := hp
        obtain ⟨hxa, hyb⟩ := leafRunLetters_of_joins_legD hj'
        obtain ⟨a1, a2⟩ := u
        obtain ⟨b1, b2⟩ := v
        have e1 : a1 = o₀ := leafRunLetters_fst _ hd hxa
        have e2 : b1 = o₀ := leafRunLetters_fst _ hd hyb
        subst e1 e2
        rw [colAt_of_leaf (leavesFrom_nodup _ 0) hD a2, colAt_of_leaf (leavesFrom_nodup _ 0) hD b2,
          colour_legD ha hxa, colour_legD ha hyb]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end PlusColour

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Blocks

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The letter at a place off the colour wires of an occurrence of a node carries no colour letter.** -/
theorem colAt_occ_labD (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program) {c : CExpr P.R.signature}
    {Y : ℕ} {B : OccBlock} (hB : OccAt (Record.tws Cat K r) c Y B) {p : ℕ}
    (hp : p < ((Record.tws Cat K r).word Y).length) (hlab : Record.labD Cat K r Y p) :
    colAt Cat r.program (leavesFrom c 0) (blockLetter (Record.tws Cat K r) Y B p) = false := by
  obtain ⟨e, he, he1, bp, hbp, hbp1, hkd⟩ := hB
  have hnd := leavesFrom_nodup c 0
  have hfst := portOccs_fst (Record.tws Cat K r) Y bp.2 (B.off, B.rev) hkd p hp
  obtain ⟨a, ha⟩ : ∃ a, ((Record.tws Cat K r).word Y)[p]? = some a := ⟨_, List.getElem?_eq_getElem hp⟩
  have hacol := hlab a ha
  rw [ha] at hfst
  simp only at hfst
  generalize hk : B.off + (if B.rev then ((Record.tws Cat K r).word Y).length - 1 - p else p) = k at hfst
  have hx : blockLetter (Record.tws Cat K r) Y B p = (e.1, bp.1 + k) := by
    rw [← hk]
    simp only [blockLetter, he1, hbp1, Prod.mk.injEq, true_and]
    split <;> omega
  rw [hx]
  have he' : (e.1, e.2) ∈ leavesFrom c 0 := he
  rw [colAt_of_leaf hnd he' (bp.1 + k)]
  have hcolF : ∀ a', (portWordAt (Cat.plusProgram r.program) bp.2)[k]? = some a' →
      colF Cat (P.X.letterOf a') = false := by
    intro a' ha'
    have ha'l : a' ∈ Cat.letters := port_listed hinj hl hnd bp.2 a' (List.mem_of_getElem? ha')
    have h1 : a'.1 = a.1 := by
      have := hfst; rw [show (Record.tws Cat K r) = Cat.plusProgram r.program from rfl, ha'] at this
      simpa using this
    rw [colF_letter hinj ha'l, isColour_fst h1, hacol]
  obtain ⟨a', ha'⟩ : ∃ a', (portWordAt (Cat.plusProgram r.program) bp.2)[k]? = some a' := by
    rw [show (Record.tws Cat K r) = Cat.plusProgram r.program from rfl] at hfst
    cases h' : (portWordAt (Cat.plusProgram r.program) bp.2)[k]? with
    | none => rw [h'] at hfst; cases hfst
    | some a' => exact ⟨a', rfl⟩
  cases hc : e.2 with
  | identity w =>
    rw [hc] at hbp; simp [leafPorts] at hbp; subst hbp
    simp [leafLetterF, ha', hcolF a' ha']
  | cup w =>
    rw [hc] at hbp; simp [leafPorts] at hbp; subst hbp
    simp [leafLetterF, ha', hcolF a' ha']
  | cap w =>
    rw [hc] at hbp; simp [leafPorts] at hbp; subst hbp
    simp [leafLetterF, ha', hcolF a' ha']
  | table l s t =>
    rw [hc] at hbp
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · dsimp only at ha' hcolF
      have hlt : k < (portWordAt (Cat.plusProgram r.program) s).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at ha'; cases ha'
      have hget : (portWordAt (Cat.plusProgram r.program) s)[k] = a' := by
        rw [List.getElem?_eq_getElem hlt] at ha'; exact Option.some.inj ha'
      simp [leafLetterF, hlt, hget, hcolF a' ha']
    · dsimp only at ha' hcolF
      have hlt : k < (portWordAt (Cat.plusProgram r.program) t).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at ha'; cases ha'
      have hget : (portWordAt (Cat.plusProgram r.program) t)[k] = a' := by
        rw [List.getElem?_eq_getElem hlt] at ha'; exact Option.some.inj ha'
      rw [show (Record.tws Cat K r) = Cat.plusProgram r.program from rfl]
      simp [leafLetterF, hlt, hget, hcolF a' ha']
  | occ k => rw [hc] at hbp; simp [leafPorts] at hbp
  | read a => rw [hc] at hbp; simp [leafPorts] at hbp
  | select ls => rw [hc] at hbp; simp [leafPorts] at hbp
  | comp f g => rw [hc] at hbp; simp [leafPorts] at hbp
  | tensor f g => rw [hc] at hbp; simp [leafPorts] at hbp

/-- **The letters off the colour wires of the occurrences on the paths carry no colour letter in `D⁺`.** -/
theorem Record.colAt_block_plusD (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r)
    (hflat : Cat.FlatTops r.program) :
    ∀ Y x', x' ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p →
        colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0)
          (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x') p) = false := by
  intro Y x' hx' p hp hlab
  obtain ⟨hY, hL, C, hC, hmem⟩ := occOf_mem_pathOf hx'
  have hB := (((Record.chainOfF_spec htr hcov hc hinv hflat hY hL).1 C hC).cover _).mpr hmem
  exact colAt_occ_labD hinj hl ((occAt_plusD_iff Cat K r htr hcov hY _).mp hB) hp hlab

end Blocks

section Runs

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **No letter of the runs of the letters off the colour wires is a colour letter** (Lemma 14.47), at a well-typed
covered closed record whose content is a box on the empty string. -/
theorem labRun_colAt_false (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) :
    ∀ x, Record.labRun Cat K r x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false :=
  fun _ hx => colAt_of_labRun Cat K r
    (fun _ _ h => Section14Record.Record.colAt_runLinked_plusD hinj htr hl hold hwt hcov hroot hwords h)
    (Record.colAt_block_plusD hinj htr hl hcov hc hinv hflat) hx

end Runs

end SymPlGH.Paper.Decorations
