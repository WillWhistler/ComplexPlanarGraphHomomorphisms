module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts
public import SymPlGH.Paper.Section14RecordPlusRunsR1
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusEntryDecoProgram
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns

/-!
# From the tagged expansion to the expansion with readers (Lemma 14.40, (R3); Lemma 14.47)

The tagged expansion (`Record.plusTagged`, a marker table at every leg) and the expansion with readers
(`Record.plusD`, a reader, a selection or an identity at every leg) agree except at the legs (`LegRel`). The letters of
the sources and targets of their leaves agree place by place, except at the legs (`runSrc_legRel`, `runTgt_legRel`),
and so do the boundaries of their composites (`compPairs_legRel`). Hence an occurrence of a node in a port of a leaf
that is not a leg, and a band or a crossing between such occurrences, is the same in both expansions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
  {R : CExpr R₀.signature → CExpr R₀.signature → Prop}
  (hR : ∀ c d, R c d → IsLeaf c ∧ IsLeaf d ∧ ¬ PlainLeaf c ∧ ∀ o,
    (runSrc ws c o).length = (runSrc ws d o).length ∧ (runTgt ws c o).length = (runTgt ws d o).length)

/-- **Two letters at one place of the two expansions**: equal, or at a leg of the first. -/
def LetterRel (c : CExpr R₀.signature) (o : ℕ) (x x' : ℕ × ℕ) : Prop :=
  x = x' ∨ (x.1 = x'.1 ∧ ∃ e ∈ leavesFrom c o, e.1 = x.1 ∧ ¬ PlainLeaf e.2)

theorem LetterRel.mono {c c' : CExpr R₀.signature} {o o' : ℕ} (h : ∀ e ∈ leavesFrom c o, e ∈ leavesFrom c' o') {x x' : ℕ × ℕ}
    (hx : LetterRel c o x x') : LetterRel c' o' x x' := by
  rcases hx with hx | ⟨h1, e, he, h2, h3⟩
  · exact Or.inl hx
  · exact Or.inr ⟨h1, e, h e he, h2, h3⟩


theorem compPairs_leaf {c : CExpr R₀.signature} (hc : IsLeaf c) (o : ℕ) : compPairs ws c o = [] := by
  cases c <;> first | rfl | exact absurd hc id

theorem leaf_letters_fst {c : CExpr R₀.signature} (hc : IsLeaf c) (o : ℕ) :
    (∀ p ∈ runSrc ws c o, p.1.1 = o) ∧ (∀ p ∈ runTgt ws c o, p.1.1 = o) := by
  constructor
  · intro p hp
    have := runSrc_range ws c o p hp
    have hl := (leavesFrom_leaf hc o).2
    omega
  · intro p hp
    have := runTgt_range ws c o p hp
    have hl := (leavesFrom_leaf hc o).2
    omega

include hR in
/-- **The letters of the sources of the leaves of two expressions agreeing except at the legs.** -/
theorem runSrc_legRel : ∀ {c d : CExpr R₀.signature}, LegRel R c d → ∀ o,
    List.Forall₂ (fun p p' => LetterRel c o p.1 p'.1) (runSrc ws c o) (runSrc ws d o)
  | _, _, .plain (c := c) _, o => by
      induction runSrc ws c o with
      | nil => exact .nil
      | cons p l ih => exact .cons (Or.inl rfl) ih
  | _, _, .leg (c := c) (d := d) h, o => by
      obtain ⟨hc, hd, hnp, hlen⟩ := hR c d h
      have hfc := (leaf_letters_fst ws hc o).1
      have hfd := (leaf_letters_fst ws hd o).1
      have hl := (hlen o).1
      rw [List.forall₂_iff_get]
      refine ⟨hl, fun i h1 h2 => Or.inr ⟨?_, ?_⟩⟩
      · rw [hfc _ (List.get_mem _ _), hfd _ (List.get_mem _ _)]
      · refine ⟨(o, c), by rw [(leavesFrom_leaf hc o).1]; exact List.mem_singleton_self _, ?_, hnp⟩
        exact (hfc _ (List.get_mem _ _)).symm
  | _, _, .comp hf hg, o => by
      have := runSrc_legRel hf o
      simp only [runSrc]
      exact this.imp fun p p' hp => hp.mono (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he)
  | _, _, .tensor (f := f) (f' := f') hf hg, o => by
      have h1 := runSrc_legRel hf o
      have h2 := runSrc_legRel hg (o + leafCount f)
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      simp only [runSrc]
      rw [← hlc]
      exact List.rel_append
        (h1.imp fun p p' hp => hp.mono (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he))
        (h2.imp fun p p' hp => hp.mono (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inr he))

include hR in
/-- **The letters of the targets of the leaves of two expressions agreeing except at the legs.** -/
theorem runTgt_legRel : ∀ {c d : CExpr R₀.signature}, LegRel R c d → ∀ o,
    List.Forall₂ (fun p p' => LetterRel c o p.1 p'.1) (runTgt ws c o) (runTgt ws d o)
  | _, _, .plain (c := c) _, o => by
      induction runTgt ws c o with
      | nil => exact .nil
      | cons p l ih => exact .cons (Or.inl rfl) ih
  | _, _, .leg (c := c) (d := d) h, o => by
      obtain ⟨hc, hd, hnp, hlen⟩ := hR c d h
      have hfc := (leaf_letters_fst ws hc o).2
      have hfd := (leaf_letters_fst ws hd o).2
      have hl := (hlen o).2
      rw [List.forall₂_iff_get]
      refine ⟨hl, fun i h1 h2 => Or.inr ⟨?_, ?_⟩⟩
      · rw [hfc _ (List.get_mem _ _), hfd _ (List.get_mem _ _)]
      · refine ⟨(o, c), by rw [(leavesFrom_leaf hc o).1]; exact List.mem_singleton_self _, ?_, hnp⟩
        exact (hfc _ (List.get_mem _ _)).symm
  | _, _, .comp (f := f) (f' := f') hf hg, o => by
      have h2 := runTgt_legRel hg (o + leafCount f)
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      simp only [runTgt]
      rw [← hlc]
      exact h2.imp fun p p' hp => hp.mono (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inr he)
  | _, _, .tensor (f := f) (f' := f') hf hg, o => by
      have h1 := runTgt_legRel hf o
      have h2 := runTgt_legRel hg (o + leafCount f)
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      simp only [runTgt]
      rw [← hlc]
      exact List.rel_append
        (h1.imp fun p p' hp => hp.mono (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inl he))
        (h2.imp fun p p' hp => hp.mono (fun e he => by simp only [leavesFrom, List.mem_append]; exact Or.inr he))

include hR in
/-- **The boundaries of the composites of two expressions agreeing except at the legs** agree place by place, except
at the legs. -/
theorem compPairs_legRel : ∀ {c d : CExpr R₀.signature}, LegRel R c d → ∀ o,
    List.Forall₂ (fun P P' => List.Forall₂ (LetterRel c o) P.1 P'.1 ∧ List.Forall₂ (LetterRel c o) P.2 P'.2)
      (compPairs ws c o) (compPairs ws d o)
  | _, _, .plain (c := c) h, o => by
      have hl : IsLeaf c := by cases c <;> first | trivial | exact absurd h id
      rw [compPairs_leaf ws hl]
      exact .nil
  | _, _, .leg (c := c) (d := d) h, o => by
      obtain ⟨hc, hd, -, -⟩ := hR c d h
      rw [compPairs_leaf ws hc, compPairs_leaf ws hd]
      exact .nil
  | _, _, .comp (f := f) (f' := f') (g := g) hf hg, o => by
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      have hl : ∀ e ∈ leavesFrom f o, e ∈ leavesFrom (.comp f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he
      have hr : ∀ e ∈ leavesFrom g (o + leafCount f), e ∈ leavesFrom (.comp f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inr he
      have liftP : ∀ {c' : CExpr R₀.signature} {o' : ℕ}, (∀ e ∈ leavesFrom c' o', e ∈ leavesFrom (.comp f g) o) →
          ∀ (L L' : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
          List.Forall₂ (fun P P' => List.Forall₂ (LetterRel c' o') P.1 P'.1 ∧ List.Forall₂ (LetterRel c' o') P.2 P'.2)
            L L' →
          List.Forall₂ (fun P P' => List.Forall₂ (LetterRel (.comp f g) o) P.1 P'.1 ∧
            List.Forall₂ (LetterRel (.comp f g) o) P.2 P'.2) L L' := fun h L L' hL =>
        hL.imp fun P P' hP => ⟨hP.1.imp fun x x' hx => hx.mono h, hP.2.imp fun x x' hx => hx.mono h⟩
      simp only [compPairs]
      rw [← hlc]
      refine List.Forall₂.cons ⟨?_, ?_⟩ (List.rel_append (liftP hl _ _ (compPairs_legRel hf o))
        (liftP hr _ _ (compPairs_legRel hg _)))
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact (runTgt_legRel ws hR hf o).imp fun p p' hp => hp.mono hl
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact (runSrc_legRel ws hR hg _).imp fun p p' hp => hp.mono hr
  | _, _, .tensor (f := f) (f' := f') (g := g) hf hg, o => by
      have hlc := (LegRel.leaves (fun c d h => ⟨(hR c d h).1, (hR c d h).2.1⟩) hf o).1
      have hl : ∀ e ∈ leavesFrom f o, e ∈ leavesFrom (.tensor f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he
      have hr : ∀ e ∈ leavesFrom g (o + leafCount f), e ∈ leavesFrom (.tensor f g) o := fun e he => by
        simp only [leavesFrom, List.mem_append]; exact Or.inr he
      have liftP : ∀ {c' : CExpr R₀.signature} {o' : ℕ}, (∀ e ∈ leavesFrom c' o', e ∈ leavesFrom (.tensor f g) o) →
          ∀ (L L' : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
          List.Forall₂ (fun P P' => List.Forall₂ (LetterRel c' o') P.1 P'.1 ∧ List.Forall₂ (LetterRel c' o') P.2 P'.2)
            L L' →
          List.Forall₂ (fun P P' => List.Forall₂ (LetterRel (.tensor f g) o) P.1 P'.1 ∧
            List.Forall₂ (LetterRel (.tensor f g) o) P.2 P'.2) L L' := fun h L L' hL =>
        hL.imp fun P P' hP => ⟨hP.1.imp fun x x' hx => hx.mono h, hP.2.imp fun x x' hx => hx.mono h⟩
      simp only [compPairs]
      rw [← hlc]
      exact List.rel_append (liftP hl _ _ (compPairs_legRel hf o)) (liftP hr _ _ (compPairs_legRel hg _))

/-- **Restricting the relation at the legs** to the legs that occur among the leaves. -/
theorem LegRel.restrict {R R' : CExpr R₀.signature → CExpr R₀.signature → Prop}
    (hleaf : ∀ c d, R c d → IsLeaf c) :
    ∀ {c d : CExpr R₀.signature} (o : ℕ), LegRel R c d →
      (∀ c' d', R c' d' → (∃ o', (o', c') ∈ leavesFrom c o) → R' c' d') → LegRel R' c d
  | _, _, _, .plain h, _ => .plain h
  | _, _, o, .leg (c := c) (d := d) h, hR' => by
      refine .leg (hR' c d h ⟨o, ?_⟩)
      rw [(leavesFrom_leaf (hleaf c d h) o).1]
      exact List.mem_singleton_self _
  | _, _, o, .comp (f := f) hf hg, hR' => .comp (LegRel.restrict hleaf o hf fun c' d' h ⟨o', ho'⟩ => hR' c' d' h ⟨o', by
        simp only [leavesFrom, List.mem_append]; exact Or.inl ho'⟩)
      (LegRel.restrict hleaf (o + leafCount f) hg fun c' d' h ⟨o', ho'⟩ => hR' c' d' h ⟨o', by
        simp only [leavesFrom, List.mem_append]; exact Or.inr ho'⟩)
  | _, _, o, .tensor (f := f) hf hg, hR' => .tensor (LegRel.restrict hleaf o hf fun c' d' h ⟨o', ho'⟩ => hR' c' d' h ⟨o', by
        simp only [leavesFrom, List.mem_append]; exact Or.inl ho'⟩)
      (LegRel.restrict hleaf (o + leafCount f) hg fun c' d' h ⟨o', ho'⟩ => hR' c' d' h ⟨o', by
        simp only [leavesFrom, List.mem_append]; exact Or.inr ho'⟩)

end Generic

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The relation of the legs of the tagged expansion and of the expansion with readers, with their shapes. -/
def LegPairD (c d : CExpr P.R.signature) : Prop :=
  (∃ i j o a, a ∈ Cat.letters ∧ c = Cat.legTag r.program i j o a ∧
    d = Record.legD Cat K r (Record.runStarts Cat K r) i j o a) ∧ IsLeaf c ∧ IsLeaf d ∧
    ¬ PlainLeaf c ∧ ∀ o, (runSrc (Record.tws Cat K r) c o).length = (runSrc (Record.tws Cat K r) d o).length ∧
      (runTgt (Record.tws Cat K r) c o).length = (runTgt (Record.tws Cat K r) d o).length

/-- **The tagged expansion and the expansion with readers agree except at the legs**, which are leaves of one letter
in both. -/
theorem legRel_plusD (htr : Cat.TransColour) (hcov : r.Covered Cat K) :
    LegRel (LegPairD Cat K r) (Record.plusTagged Cat K r).2 (Record.plusD Cat K r) := by
  have h := plusWithG_legRel Cat K r (leg₁ := Cat.legTag r.program)
    (leg₂ := Record.legD Cat K r (Record.runStarts Cat K r))
  refine LegRel.restrict (fun c d h => (legPair_leaf Cat K r _ c d h).1) 0 h ?_
  intro c d hcd ⟨o', ho'⟩
  obtain ⟨hc, hd⟩ := legPair_leaf Cat K r _ c d hcd
  obtain ⟨i, j, o, a, rfl, rfl⟩ := hcd
  have hb := blk_table (Record.plusTagged_blk htr r hcov) 0 ho'
  obtain ⟨a', ha', hla'⟩ : ∃ a' ∈ Cat.letters, Cat.leafAddr r.program a = Cat.leafAddr r.program a' := by
    rcases hb with hg | ⟨a', ha', hs, -⟩
    · exact absurd hg.1 (by simp)
    · simp only [Prod.mk.injEq, and_true] at hs
      exact ⟨a', ha', hs⟩
  have hla : ((Record.tws Cat K r).word (Cat.leafAddr r.program a)).length = 1 := by
    rw [hla']
    exact length_word_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr r.program a' ha')⟩
  have ha : a ∈ Cat.letters := by
    by_contra hne
    have h1 := List.idxOf_eq_length hne
    have h2 : Cat.letters.idxOf a' < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha'
    unfold PlusCatalogue.leafAddr at hla'
    omega
  refine ⟨⟨i, j, o, a, ha, rfl, rfl⟩, hc, hd, by simp [PlainLeaf, PlusCatalogue.legTag], fun o'' => ?_⟩
  simp only [PlusCatalogue.legTag, Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
  split
  · simp [runSrc, runTgt, lettersAt, portWordAt, length_dualWord, hla]
  · split <;> simp [runSrc, runTgt, lettersAt, portWordAt, length_dualWord, hla]

theorem legPairD_props {c d : CExpr P.R.signature} (h : LegPairD Cat K r c d) :
    IsLeaf c ∧ IsLeaf d ∧ ¬ PlainLeaf c ∧ ∀ o,
      (runSrc (Record.tws Cat K r) c o).length = (runSrc (Record.tws Cat K r) d o).length ∧
      (runTgt (Record.tws Cat K r) c o).length = (runTgt (Record.tws Cat K r) d o).length := h.2

/-- The leaves of the two expansions side by side. -/
theorem leaves_plusD (htr : Cat.TransColour) (hcov : r.Covered Cat K) :
    List.Forall₂ (fun e e' => e.1 = e'.1 ∧ ((e.2 = e'.2 ∧ PlainLeaf e.2) ∨ LegPairD Cat K r e.2 e'.2))
      (leavesFrom (Record.plusTagged Cat K r).2 0) (leavesFrom (Record.plusD Cat K r) 0) :=
  ((legRel_plusD Cat K r htr hcov).leaves (fun c d h => ⟨(legPairD_props Cat K r h).1, (legPairD_props Cat K r h).2.1⟩)
    0).2

/-- **A leaf of the tagged expansion carrying an occurrence of a flattened node is not a leg.** -/
theorem plain_of_occAt (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X : ℕ} (hX : X < Cat.n0 r.program)
    {B : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) :
    ∀ e ∈ leavesFrom (Record.plusTagged Cat K r).2 0, e.1 = B.leaf → PlainLeaf e.2 := by
  intro e he hel
  obtain ⟨e₀, he₀, he₀l, bp, hbp, -, hkd⟩ := hB
  have hee : e = e₀ := leavesFrom_eq_of_fst he he₀ (by rw [hel, he₀l])
  subst hee
  obtain ⟨o, c⟩ := e
  cases c with
  | table l s t =>
      rcases blk_table (Record.plusTagged_blk htr r hcov) 0 he with hg | ⟨a, ha, rfl, rfl⟩
      · exact hg.1
      · exfalso
        simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
        have hnil := portOccs_marker (Cat := Cat) (ws := r.program) ha hX
        rcases hbp with rfl | rfl <;>
          · change (B.off, B.rev) ∈ portOccs (Cat.plusProgram r.program) X _ at hkd
            rw [hnil] at hkd; simp at hkd
  | read _ => simp [leafPorts] at hbp
  | comp _ _ => simp [leafPorts] at hbp
  | tensor _ _ => simp [leafPorts] at hbp
  | occ _ => trivial
  | select _ => trivial
  | identity _ => trivial
  | cup _ => trivial
  | cap _ => trivial

/-- A plain leaf of the tagged expansion is a leaf of the expansion with readers. -/
theorem mem_plusD_of_plain (htr : Cat.TransColour) (hcov : r.Covered Cat K) {e : ℕ × CExpr P.R.signature}
    (he : e ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (hp : PlainLeaf e.2) :
    e ∈ leavesFrom (Record.plusD Cat K r) 0 := by
  obtain ⟨e', he', h1, h2⟩ := forall₂_mem_left_r1 (leaves_plusD Cat K r htr hcov) he
  rcases h2 with ⟨h3, -⟩ | h3
  · obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
    simp only at h1 h3; subst h1 h3; exact he'
  · exact absurd hp (legPairD_props Cat K r h3).2.2.1

/-- **The occurrences of a flattened node are the same in the two expansions.** -/
theorem occAt_plusD_iff (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X : ℕ} (hX : X < Cat.n0 r.program)
    (B : OccBlock) : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B ↔
      OccAt (Record.tws Cat K r) (Record.plusD Cat K r) X B := by
  constructor
  · intro hB
    have hp := plain_of_occAt Cat K r htr hcov hX hB
    obtain ⟨e, he, h1, rest⟩ := hB
    exact ⟨e, mem_plusD_of_plain Cat K r htr hcov he (hp e he h1), h1, rest⟩
  · intro hB
    obtain ⟨e', he', h1, bp, hbp, h2, hkd⟩ := hB
    obtain ⟨e, he, h3, h4⟩ := forall₂_mem_right_r1 (leaves_plusD Cat K r htr hcov) he'
    rcases h4 with ⟨h5, -⟩ | h5
    · obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
      simp only at h3 h5; subst h3 h5
      exact ⟨_, he, h1, bp, hbp, h2, hkd⟩
    · exfalso
      obtain ⟨⟨i, j, o, a, ha, -, hd⟩, -⟩ := h5
      rw [hd] at hbp
      simp only [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg] at hbp
      split at hbp
      · simp [leafPorts] at hbp
      · split at hbp
        · simp [leafPorts] at hbp
        · simp only [leafPorts, List.mem_singleton] at hbp
          subst hbp
          have hlg := leaf_gt_n0 (Cat := Cat) (ws := r.program) a
          change (B.off, B.rev) ∈ portOccs (Cat.plusProgram r.program) X (Cat.leafAddr r.program a, false) at hkd
          simp only [portOccs, Bool.false_eq_true, ite_false, List.map_id'] at hkd
          rw [subOcc_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr r.program a ha)⟩
            (by omega)] at hkd
          simp at hkd

theorem forall₂_getElem? {α β : Type} {Rel : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rel l l' → ∀ {k : ℕ} {x : α}, l[k]? = some x →
      ∃ x', l'[k]? = some x' ∧ Rel x x'
  | [], [], .nil, k, x, h => by simp at h
  | a :: l, b :: l', .cons hab hrest, k, x, h => by
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨b, rfl, hab⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact forall₂_getElem? hrest h

/-- A letter of a leaf that is not a leg stands at the same place of the two expansions. -/
theorem letterRel_plain {c : CExpr P.R.signature} {x x' : ℕ × ℕ}
    (hplain : ∀ e ∈ leavesFrom c 0, e.1 = x.1 → PlainLeaf e.2) (h : LetterRel c 0 x x') : x = x' := by
  rcases h with h | ⟨-, e, he, h1, h2⟩
  · exact h
  · exact absurd (hplain e he h1) h2

/-- **A band between occurrences of a flattened node is a band of the expansion with readers.** -/
theorem bandStep_plusD (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X : ℕ} (hX : X < Cat.n0 r.program)
    {B B' : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') {i k : ℕ}
    (h : BandStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X i k B B') :
    BandStep (Record.tws Cat K r) (Record.plusD Cat K r) X i k B B' := by
  obtain ⟨Tl, Sr, hi, h0, h0', hall⟩ := h
  have hrel := compPairs_legRel (Record.tws Cat K r) (fun c d h => legPairD_props Cat K r h)
    (legRel_plusD Cat K r htr hcov) 0
  obtain ⟨⟨Tl', Sr'⟩, hi', hT, hS⟩ := forall₂_getElem? hrel hi
  have hpB := plain_of_occAt Cat K r htr hcov hX hB
  have hpB' := plain_of_occAt Cat K r htr hcov hX hB'
  have tr : ∀ (Bk : OccBlock), (∀ e ∈ leavesFrom (Record.plusTagged Cat K r).2 0, e.1 = Bk.leaf → PlainLeaf e.2) →
      ∀ (L L' : List (ℕ × ℕ)), List.Forall₂ (LetterRel (Record.plusTagged Cat K r).2 0) L L' → ∀ (j p : ℕ),
      L[j]? = some (blockLetter (Record.tws Cat K r) X Bk p) →
      L'[j]? = some (blockLetter (Record.tws Cat K r) X Bk p) := by
    intro Bk hp L L' hL j p hj
    obtain ⟨x', hx', hrx⟩ := forall₂_getElem? hL hj
    rw [hx', ← letterRel_plain (fun e he h1 => hp e he h1) hrx]
  exact ⟨Tl', Sr', hi', tr B hpB _ _ hT k 0 h0, tr B' hpB' _ _ hS k 0 h0', fun p hp =>
    let ⟨kp, h1, h2⟩ := hall p hp
    ⟨kp, tr B hpB _ _ hT kp p h1, tr B' hpB' _ _ hS kp p h2⟩⟩

/-- **A crossing between occurrences of a flattened node is a crossing of the expansion with readers.** -/
theorem crossStep_plusD (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X : ℕ} (hX : X < Cat.n0 r.program)
    {B B' : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B') :
    CrossStep (Record.tws Cat K r) (Record.plusD Cat K r) X o B B' := by
  obtain ⟨l, s, t, hl, h1, h2, h3, h4, hall⟩ := h
  have hp := plain_of_occAt Cat K r htr hcov hX hB _ hl h1.symm
  exact ⟨l, s, t, mem_plusD_of_plain Cat K r htr hcov hl hp, h1, h2, h3, h4, hall⟩

/-- **The table leaves of the tagged expansion met by a crossing of occurrences are leaves of the expansion with
readers.** -/
theorem table_plusD (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X : ℕ} (hX : X < Cat.n0 r.program)
    {B : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) {l : ℕ} {s t : ℕ × Bool}
    (hl : (B.leaf, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) :
    (B.leaf, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 :=
  mem_plusD_of_plain Cat K r htr hcov hl (plain_of_occAt Cat K r htr hcov hX hB _ hl rfl)

end Plus

end SymPlGH.Paper.Section14Record
