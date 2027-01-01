module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRunEnds

/-!
# The runs of new letters through a gathering map

The map of the form of a juxtaposition (proof of Lemma 14.23, `Boxes`, juxtaposition) is the gathering map `G` of
the kit composed before the juxtaposed maps `M`. All letters of `G` are new. `GatherShape` records the runs of `G`
that this needs: its source letters are read forwards, one at each leaf; every letter of `G` lies on the run of a
source letter (an input run) or of a target letter (an output run), these runs being pairwise distinct; each input
run carries the marker at the leaf of its source letter, each output run one marker, at the leaf `oO j`, with the code
`cO j`.

Then the new letters of `G ; M` keep two end points and one start on each run (`RunsShape.gather`): an input run of
`G` ends at its marker and at its source place; an output run continues along the run of `M` from the place of its
target letter in the source of `M`, to a marker of `M` or to another output run. Its start is the marker of `G` when
the run of `M` starts at its source letter (read forwards, with no starting marker of `M`), and the start of `M`
otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {W : WordProgram}

/-! ## Markers of a composite -/

/-- **The markers of a composite** are those of the first arm and those of the second, moved. -/
theorem markers_comp (f g : CExpr P.R.signature) :
    markers (.comp f g) = markers f ++ (markers g).map fun e => (e.1 + leafCount f, e.2) := by
  rw [markers_eq_markF, markers_eq_markF, markers_eq_markF]
  simp only [leavesFrom, List.filterMap_append, Nat.zero_add]
  rw [leavesFrom_offset g (leafCount f), List.filterMap_map, List.map_filterMap]
  congr 1
  apply List.filterMap_congr rfl
  intro e _
  simp only [Function.comp_def, markF]
  split
  · split <;> simp
  · simp

theorem mem_markers_comp {f g : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)} :
    e ∈ markers (.comp f g) ↔ e ∈ markers f ∨ ∃ e' ∈ markers g, e = (e'.1 + leafCount f, e'.2) := by
  rw [markers_comp, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨e', he', rfl⟩)
    · exact .inl h
    · exact .inr ⟨e', he', rfl⟩
  · rintro (h | ⟨e', he', rfl⟩)
    · exact .inl h
    · exact .inr ⟨e', he', rfl⟩

/-! ## The letters of the source and of the target -/

/-- The letter at the place `j` of the source. -/
def srcLetter (W : WordProgram) (E : CExpr P.R.signature) (j : ℕ) : ℕ × ℕ :=
  ((runSrc W E 0).getD j ((0, 0), false)).1

/-- The letter at the place `j` of the target. -/
def tgtLetter (W : WordProgram) (E : CExpr P.R.signature) (j : ℕ) : ℕ × ℕ :=
  ((runTgt W E 0).getD j ((0, 0), false)).1

theorem runEndPt_letter_src (E : CExpr P.R.signature) (j : ℕ) : RunEndPt.letter W E (.src j) = srcLetter W E j :=
  rfl

theorem getElem?_src {E : CExpr P.R.signature} {k : ℕ} (hk : k < (runSrc W E 0).length) :
    (runSrc W E 0)[k]? = some (srcLetter W E k, ((runSrc W E 0).getD k ((0, 0), false)).2) := by
  rw [List.getElem?_eq_getElem hk, srcLetter, List.getD_eq_getElem _ _ hk]

theorem getElem?_tgt {E : CExpr P.R.signature} {k : ℕ} (hk : k < (runTgt W E 0).length) :
    (runTgt W E 0)[k]? = some (tgtLetter W E k, ((runTgt W E 0).getD k ((0, 0), false)).2) := by
  rw [List.getElem?_eq_getElem hk, tgtLetter, List.getD_eq_getElem _ _ hk]

theorem src_of_getElem? {E : CExpr P.R.signature} {k : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (runSrc W E 0)[k]? = some (y, b)) :
    k < (runSrc W E 0).length ∧ y = srcLetter W E k ∧ ((runSrc W E 0).getD k ((0, 0), false)).2 = b := by
  have hk : k < (runSrc W E 0).length := by
    by_contra hk; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [getElem?_src hk] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨hk, h.1.symm, h.2⟩

theorem tgt_of_getElem? {E : CExpr P.R.signature} {k : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (runTgt W E 0)[k]? = some (y, b)) : k < (runTgt W E 0).length ∧ y = tgtLetter W E k := by
  have hk : k < (runTgt W E 0).length := by
    by_contra hk; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [getElem?_tgt hk] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨hk, h.1.symm⟩

theorem srcLetter_letter {E : CExpr P.R.signature} {k : ℕ} (hk : k < (runSrc W E 0).length) :
    LetterAt W E 0 (srcLetter W E k) :=
  runSrc_letter E 0 _ (List.mem_of_getElem? (getElem?_src hk))

theorem tgtLetter_letter {E : CExpr P.R.signature} {k : ℕ} (hk : k < (runTgt W E 0).length) :
    LetterAt W E 0 (tgtLetter W E k) :=
  runTgt_letter E 0 _ (List.mem_of_getElem? (getElem?_tgt hk))

theorem tgtLetter_lt {E : CExpr P.R.signature} {k : ℕ} (hk : k < (runTgt W E 0).length) :
    (tgtLetter W E k).1 < leafCount E := by
  have := letterAt_range (tgtLetter_letter (W := W) hk); simpa using this.2

theorem mem_src_index {E : CExpr P.R.signature} {a : ℕ × ℕ} {b : Bool} (h : (a, b) ∈ runSrc W E 0) :
    ∃ k < (runSrc W E 0).length, a = srcLetter W E k ∧ ((runSrc W E 0).getD k ((0, 0), false)).2 = b := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
  obtain ⟨h1, h2, h3⟩ := src_of_getElem? (W := W) (E := E) (k := k) (by rw [List.getElem?_eq_getElem hk, he])
  exact ⟨k, h1, h2, h3⟩

/-! ## The shape of a gathering map -/

/-- **The runs of a gathering map** (see the head of the file): `nI` source letters `(j, 0)` read forwards, `nO`
target letters, the markers at the leaves `j < nI` and `oO j` (`j < nO`, with the code `cO j`), every letter on an
input or an output run, the runs pairwise distinct, the output marker `j` on the run of the target letter `j`. -/
structure GatherShape (W : WordProgram) (G : CExpr P.R.signature) (nI nO : ℕ) (oO cO : ℕ → ℕ) : Prop where
  srcLen : (runSrc W G 0).length = nI
  src : ∀ j < nI, (runSrc W G 0)[j]? = some ((j, 0), false)
  tgtLen : (runTgt W G 0).length = nO
  marks : ∀ e ∈ markers G, (∃ j < nI, e.1 = j) ∨ (∃ j < nO, e.1 = oO j ∧ e.2.1 = cO j)
  mkI : ∀ j < nI, ∃ e ∈ markers G, e.1 = j
  mkO : ∀ j < nO, ∃ e ∈ markers G, e.1 = oO j ∧ e.2.1 = cO j
  linkO : ∀ j < nO, LinkedAt W G 0 (tgtLetter W G j) (oO j, 0)
  cover : ∀ x, LetterAt W G 0 x → (∃ j < nI, LinkedAt W G 0 x (j, 0)) ∨ (∃ j < nO, LinkedAt W G 0 x (tgtLetter W G j))
  sepI : ∀ j < nI, ∀ j' < nI, LinkedAt W G 0 (j, 0) (j', 0) → j = j'
  sepO : ∀ j < nO, ∀ j' < nO, LinkedAt W G 0 (tgtLetter W G j) (tgtLetter W G j') → j = j'
  sepIO : ∀ j < nI, ∀ j' < nO, ¬ LinkedAt W G 0 (j, 0) (tgtLetter W G j')

section Gather

variable {G M : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ} (hG : GatherShape W G nI nO oO cO)
include hG

theorem GatherShape.src_lt {j : ℕ} (hj : j < nI) : j < leafCount G := by
  have := letterAt_range (runSrc_letter (ws := W) G 0 _ (List.mem_of_getElem? (hG.src j hj))); simpa using this.2

theorem GatherShape.srcLetter_eq {j : ℕ} (hj : j < nI) : srcLetter W G j = (j, 0) := by
  have := src_of_getElem? (hG.src j hj); exact this.2.1.symm

theorem GatherShape.oO_lt {j : ℕ} (hj : j < nO) : oO j < leafCount G := by
  obtain ⟨e, he, h1, -⟩ := hG.mkO j hj; rw [← h1]; exact markers_lt he

theorem GatherShape.tgt_lt {j : ℕ} (hj : j < nO) : (tgtLetter W G j).1 < leafCount G :=
  tgtLetter_lt (by rw [hG.tgtLen]; exact hj)

/-- The run of the composite through an input letter of `G` is its run in `G`. -/
theorem GatherShape.linkedI {j : ℕ} (hj : j < nI) {w : ℕ × ℕ} :
    LinkedAt W (.comp G M) 0 (j, 0) w ↔ w.1 < leafCount G ∧ LinkedAt W G 0 (j, 0) w := by
  refine ⟨fun h => ?_, fun h => h.2.comp_left⟩
  have key := eqvGen_closed (fun z => z.1 < leafCount G ∧ LinkedAt W G 0 (j, 0) z)
    (R := JoinsAt W (.comp G M) 0) ?_ ?_ h
  · exact key.mp ⟨hG.src_lt hj, Relation.EqvGen.refl _⟩
  · rintro a b hab ⟨ha, hja⟩
    rcases joinsAt_comp0 G M hab with ⟨-, hb, hj'⟩ | ⟨ha', -, -⟩ | ⟨k, a', b', y₀, hk, -, rfl⟩
    · exact ⟨hb, hja.trans _ _ _ (Relation.EqvGen.rel _ _ hj')⟩
    · omega
    · obtain ⟨hkl, rfl⟩ := tgt_of_getElem? hk
      exact absurd hja (hG.sepIO j hj k (by rw [← hG.tgtLen]; exact hkl))
  · rintro a b hab ⟨hb, hjb⟩
    rcases joinsAt_comp0 G M hab with ⟨ha, -, hj'⟩ | ⟨-, hb', -⟩ | ⟨k, a', b', y₀, -, -, rfl⟩
    · exact ⟨ha, hjb.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj'))⟩
    · omega
    · simp [shiftL] at hb

/-- The run of the composite through an output letter of `G`: the output runs of `G` whose places in the source of `M`
lie on the run of `M` from its place, and that run of `M`, moved. -/
theorem GatherShape.linkedO (hlen : (runSrc W M 0).length = nO) {j : ℕ} (hj : j < nO) {w : ℕ × ℕ} :
    LinkedAt W (.comp G M) 0 (tgtLetter W G j) w ↔
      (w.1 < leafCount G ∧ ∃ k < nO, LinkedAt W M 0 (srcLetter W M j) (srcLetter W M k) ∧
        LinkedAt W G 0 (tgtLetter W G k) w) ∨
      (leafCount G ≤ w.1 ∧ LinkedAt W M 0 (srcLetter W M j) (unshiftL (leafCount G) w)) := by
  have zipk : ∀ k < nO, LinkedAt W (.comp G M) 0 (tgtLetter W G k) (shiftL (leafCount G) (srcLetter W M k)) :=
    fun k hk => linkedAt_comp_zip0 (getElem?_tgt (by rw [hG.tgtLen]; exact hk)) (getElem?_src (by rw [hlen]; exact hk))
  constructor
  · intro h
    have key := eqvGen_closed (fun z => (z.1 < leafCount G ∧ ∃ k < nO,
        LinkedAt W M 0 (srcLetter W M j) (srcLetter W M k) ∧ LinkedAt W G 0 (tgtLetter W G k) z) ∨
        (leafCount G ≤ z.1 ∧ LinkedAt W M 0 (srcLetter W M j) (unshiftL (leafCount G) z)))
      (R := JoinsAt W (.comp G M) 0) ?_ ?_ h
    · exact key.mp (.inl ⟨hG.tgt_lt hj, j, hj, Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
    · rintro a b hab ha
      rcases joinsAt_comp0 G M hab with ⟨ha', hb, hj'⟩ | ⟨ha', hb, hj'⟩ | ⟨k, a', b', y₀, hk, hy, rfl⟩
      · rcases ha with ⟨-, k, hk, h1, h2⟩ | ⟨h, -⟩
        · exact .inl ⟨hb, k, hk, h1, h2.trans _ _ _ (Relation.EqvGen.rel _ _ hj')⟩
        · omega
      · rcases ha with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · exact .inr ⟨hb, h.trans _ _ _ (Relation.EqvGen.rel _ _ hj')⟩
      · obtain ⟨hkl, rfl⟩ := tgt_of_getElem? hk
        obtain ⟨-, rfl, -⟩ := src_of_getElem? hy
        rw [hG.tgtLen] at hkl
        rcases ha with ⟨-, k', hkl', h1, h2⟩ | ⟨h, -⟩
        · obtain rfl := hG.sepO k' hkl' k hkl h2
          exact .inr ⟨shiftL_fst_ge _ _, by rw [unshiftL_shiftL]; exact h1⟩
        · have := hG.tgt_lt hkl; omega
    · rintro a b hab hb
      rcases joinsAt_comp0 G M hab with ⟨ha, hb', hj'⟩ | ⟨ha, hb', hj'⟩ | ⟨k, a', b', y₀, hk, hy, rfl⟩
      · rcases hb with ⟨-, k, hk, h1, h2⟩ | ⟨h, -⟩
        · exact .inl ⟨ha, k, hk, h1, h2.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj'))⟩
        · omega
      · rcases hb with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · exact .inr ⟨ha, h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj'))⟩
      · obtain ⟨hkl, rfl⟩ := tgt_of_getElem? hk
        obtain ⟨-, rfl, -⟩ := src_of_getElem? hy
        rw [hG.tgtLen] at hkl
        rcases hb with ⟨h, -⟩ | ⟨-, h⟩
        · simp [shiftL] at h
        · rw [unshiftL_shiftL] at h
          exact .inl ⟨hG.tgt_lt hkl, k, hkl, h, Relation.EqvGen.refl _⟩
  · rintro (⟨-, k, hk, h1, h2⟩ | ⟨hw, h⟩)
    · have hm : LinkedAt W (.comp G M) 0 (shiftL (leafCount G) (srcLetter W M j))
          (shiftL (leafCount G) (srcLetter W M k)) := linkedAt_comp_right0 h1
      exact (zipk j hj).trans' (hm.trans' ((zipk k hk).symm'.trans' h2.comp_left))
    · have hm := linkedAt_comp_right0 (f := G) h
      rw [shiftL_unshiftL hw] at hm
      exact (zipk j hj).trans' hm

/-- The run of the composite through a letter of `M` whose run meets no source letter of `M` is that run, moved. -/
theorem GatherShape.linkedM (hlen : (runSrc W M 0).length = nO) {y : ℕ × ℕ}
    (hy : ∀ k < nO, ¬ LinkedAt W M 0 y (srcLetter W M k)) {w : ℕ × ℕ} :
    LinkedAt W (.comp G M) 0 (shiftL (leafCount G) y) w ↔
      leafCount G ≤ w.1 ∧ LinkedAt W M 0 y (unshiftL (leafCount G) w) := by
  constructor
  · intro h
    have key := eqvGen_closed (fun z => leafCount G ≤ z.1 ∧ LinkedAt W M 0 y (unshiftL (leafCount G) z))
      (R := JoinsAt W (.comp G M) 0) ?_ ?_ h
    · exact key.mp ⟨shiftL_fst_ge _ _, by rw [unshiftL_shiftL]; exact Relation.EqvGen.refl _⟩
    · rintro a b hab ⟨ha, h⟩
      rcases joinsAt_comp0 G M hab with ⟨ha', -, -⟩ | ⟨-, hb, hj'⟩ | ⟨k, a', b', y₀, hk, -, rfl⟩
      · omega
      · exact ⟨hb, h.trans _ _ _ (Relation.EqvGen.rel _ _ hj')⟩
      · obtain ⟨hkl, rfl⟩ := tgt_of_getElem? hk
        rw [hG.tgtLen] at hkl
        have := hG.tgt_lt hkl; omega
    · rintro a b hab ⟨hb, h⟩
      rcases joinsAt_comp0 G M hab with ⟨-, hb', -⟩ | ⟨ha, -, hj'⟩ | ⟨k, a', b', y₀, -, hy', rfl⟩
      · omega
      · exact ⟨ha, h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj'))⟩
      · obtain ⟨hk, rfl, -⟩ := src_of_getElem? hy'
        rw [unshiftL_shiftL] at h
        exact absurd h (hy k (by rw [← hlen]; exact hk))
  · rintro ⟨hw, h⟩
    have := linkedAt_comp_right0 (f := G) h
    rwa [shiftL_unshiftL hw] at this

/-- The end points of the composite: a marker of `G`, a marker of `M` moved, or a place of the source of `G`. -/
theorem GatherShape.valid_cases {c : RunEndPt} (hc : c.Valid W (.comp G M)) :
    (∃ j < nI, c = .marker j) ∨ (∃ j < nO, c = .marker (oO j)) ∨
      (∃ e ∈ markers M, c = .marker (e.1 + leafCount G)) ∨ (∃ k < nI, c = .src k) := by
  rcases c with o | k
  · obtain ⟨e, he, rfl⟩ := hc
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · rcases hG.marks e he with ⟨j, hj, h⟩ | ⟨j, hj, h, -⟩
      · exact .inl ⟨j, hj, by rw [h]⟩
      · exact .inr (.inl ⟨j, hj, by rw [h]⟩)
    · exact .inr (.inr (.inl ⟨e', he', rfl⟩))
  · have hk : k < (runSrc W G 0).length := hc
    rw [hG.srcLen] at hk
    exact .inr (.inr (.inr ⟨k, hk, rfl⟩))

theorem GatherShape.letter_src {k : ℕ} (hk : k < nI) : (RunEndPt.src k).letter W (.comp G M) = (k, 0) :=
  hG.srcLetter_eq hk

theorem GatherShape.valid_markerI {j : ℕ} (hj : j < nI) : (RunEndPt.marker j).Valid W (.comp G M) := by
  obtain ⟨e, he, h⟩ := hG.mkI j hj
  exact ⟨e, mem_markers_comp.mpr (.inl he), h⟩

theorem GatherShape.valid_markerO {j : ℕ} (hj : j < nO) : (RunEndPt.marker (oO j)).Valid W (.comp G M) := by
  obtain ⟨e, he, h, -⟩ := hG.mkO j hj
  exact ⟨e, mem_markers_comp.mpr (.inl he), h⟩

omit hG in
theorem runEndPt_valid_comp_right {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers M) :
    (RunEndPt.marker (e.1 + leafCount G)).Valid W (.comp G M) :=
  ⟨(e.1 + leafCount G, e.2), mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩), rfl⟩

/-- The starting candidates of the composite: a marker of `G` (an output marker with its code), a marker of `M`
moved, or a letter of the source of `G`. -/
theorem GatherShape.start_cases {st : ℕ → Bool} {a : ℕ × ℕ}
    (ha : (∃ e ∈ markers (.comp G M), a = (e.1, 0) ∧ st e.2.1 = true) ∨ SrcStart W (.comp G M) st a) :
    (∃ j < nI, a = (j, 0)) ∨ (∃ j < nO, a = (oO j, 0) ∧ st (cO j) = true) ∨
      (∃ e ∈ markers M, a = (e.1 + leafCount G, 0) ∧ st e.2.1 = true) := by
  rcases ha with ⟨e, he, rfl, hs⟩ | ⟨ha, -⟩
  · rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · rcases hG.marks e he with ⟨j, hj, h⟩ | ⟨j, hj, h, hc⟩
      · exact .inl ⟨j, hj, by rw [h]⟩
      · exact .inr (.inl ⟨j, hj, by rw [h], by rw [← hc]; exact hs⟩)
    · exact .inr (.inr ⟨e', he', rfl, hs⟩)
  · obtain ⟨k, hk, rfl, -⟩ := mem_src_index ha
    have hk' : k < nI := by rw [← hG.srcLen]; exact hk
    exact .inl ⟨k, hk', hG.srcLetter_eq hk'⟩

end Gather

/-! ## The ends and the starts through a gathering map -/

section Shape

variable {G M : CExpr P.R.signature} {N : ℕ × ℕ → Prop} {st : ℕ → Bool}

/-- The other end point of the run of `M` from a place of its source. -/
theorem RunsShape.ends_src (h : RunsShape W M N st) {j : ℕ} (hj : j < (runSrc W M 0).length)
    (hN : N (srcLetter W M j)) : ∃ oth : RunEndPt, oth ≠ .src j ∧ oth.Valid W M ∧
      LinkedAt W M 0 (srcLetter W M j) (oth.letter W M) ∧
      ∀ c : RunEndPt, c.Valid W M → LinkedAt W M 0 (srcLetter W M j) (c.letter W M) → c = .src j ∨ c = oth := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h.ends _ (srcLetter_letter hj) hN
  rcases hu (.src j) hj (Relation.EqvGen.refl _) with rfl | rfl
  · exact ⟨b, fun h => hab h.symm, hb, hlb, hu⟩
  · exact ⟨a, hab, ha, hla, fun c hc hl => (hu c hc hl).symm⟩

/-- Exactly two end points at the run of a letter. -/
def EndsAt (W : WordProgram) (E : CExpr P.R.signature) (x : ℕ × ℕ) : Prop :=
  ∃ a b : RunEndPt, a ≠ b ∧ a.Valid W E ∧ b.Valid W E ∧
    LinkedAt W E 0 x (a.letter W E) ∧ LinkedAt W E 0 x (b.letter W E) ∧
    ∀ c : RunEndPt, c.Valid W E → LinkedAt W E 0 x (c.letter W E) → c = a ∨ c = b

/-- Exactly one start at the run of a letter. -/
def StartAt (W : WordProgram) (E : CExpr P.R.signature) (st : ℕ → Bool) (x : ℕ × ℕ) : Prop :=
  ∃! a, ((∃ e ∈ markers E, a = (e.1, 0) ∧ st e.2.1 = true) ∨ SrcStart W E st a) ∧ LinkedAt W E 0 x a

theorem EndsAt.of_linked {E : CExpr P.R.signature} {x z : ℕ × ℕ} (hz : EndsAt W E z) (hl : LinkedAt W E 0 x z) :
    EndsAt W E x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := hz
  exact ⟨a, b, hab, ha, hb, hl.trans' hla, hl.trans' hlb, fun c hc hlc => hu c hc (hl.symm'.trans' hlc)⟩

theorem StartAt.of_linked {E : CExpr P.R.signature} {x z : ℕ × ℕ} (hz : StartAt W E st z)
    (hl : LinkedAt W E 0 x z) : StartAt W E st x := by
  obtain ⟨a, ⟨h1, h2⟩, hu⟩ := hz
  exact ⟨a, ⟨h1, hl.trans' h2⟩, fun a' ⟨h1', h2'⟩ => hu a' ⟨h1', hl.symm'.trans' h2'⟩⟩

variable {nI nO : ℕ} {oO cO : ℕ → ℕ} (hG : GatherShape W G nI nO oO cO)
include hG

/-- The ends of an input run of `G`: its marker and its source place. -/
theorem GatherShape.endsI {j : ℕ} (hj : j < nI) : EndsAt W (.comp G M) (j, 0) := by
  refine ⟨.marker j, .src j, by simp, hG.valid_markerI hj, (show j < (runSrc W G 0).length by rw [hG.srcLen]; exact hj),
    Relation.EqvGen.refl _, by rw [hG.letter_src hj]; exact Relation.EqvGen.refl _, fun c hc hl => ?_⟩
  rcases hG.valid_cases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨-, h⟩ := (hG.linkedI hj).mp hl
    exact .inl (by rw [hG.sepI j hj i hi h])
  · obtain ⟨-, h⟩ := (hG.linkedI hj).mp hl
    exact absurd (h.trans' (hG.linkO i hi).symm') (hG.sepIO j hj i hi)
  · obtain ⟨h, -⟩ := (hG.linkedI hj).mp hl
    simp [RunEndPt.letter] at h
  · rw [hG.letter_src hk] at hl
    obtain ⟨-, h⟩ := (hG.linkedI hj).mp hl
    exact .inr (by rw [hG.sepI j hj k hk h])

/-- The start of an input run of `G`: its source letter. -/
theorem GatherShape.startI {j : ℕ} (hj : j < nI) : StartAt W (.comp G M) st (j, 0) := by
  have hcand : (∃ e ∈ markers (CExpr.comp G M), (j, 0) = (e.1, 0) ∧ st e.2.1 = true) ∨
      SrcStart W (.comp G M) st (j, 0) := by
    by_cases hm : ∃ e ∈ markers (CExpr.comp G M), (j, 0) = (e.1, 0) ∧ st e.2.1 = true
    · exact .inl hm
    · refine .inr ⟨List.mem_of_getElem? (hG.src j hj), fun e he hs hle => hm ⟨e, he, ?_, hs⟩⟩
      have hl : LinkedAt W (.comp G M) 0 (j, 0) (e.1, 0) := hle
      rcases mem_markers_comp.mp he with he' | ⟨e', he', rfl⟩
      · rcases hG.marks e he' with ⟨i, hi, h⟩ | ⟨i, hi, h, -⟩
        · obtain ⟨-, h2⟩ := (hG.linkedI hj).mp hl
          rw [h] at h2 ⊢
          rw [hG.sepI j hj i hi h2]
        · obtain ⟨-, h2⟩ := (hG.linkedI hj).mp hl
          rw [h] at h2
          exact absurd (h2.trans' (hG.linkO i hi).symm') (hG.sepIO j hj i hi)
      · obtain ⟨h, -⟩ := (hG.linkedI hj).mp hl
        simp at h
  refine ⟨(j, 0), ⟨hcand, Relation.EqvGen.refl _⟩, fun a ⟨ha, hl⟩ => ?_⟩
  rcases hG.start_cases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl, -⟩ | ⟨e, he, rfl, -⟩
  · obtain ⟨-, h⟩ := (hG.linkedI hj).mp hl
    rw [hG.sepI j hj i hi h]
  · obtain ⟨-, h⟩ := (hG.linkedI hj).mp hl
    exact absurd (h.trans' (hG.linkO i hi).symm') (hG.sepIO j hj i hi)
  · obtain ⟨h, -⟩ := (hG.linkedI hj).mp hl
    simp at h

variable (hM : RunsShape W M N st) (hlen : (runSrc W M 0).length = nO)
include hM hlen

/-- The ends of an output run of `G`: its marker, and the marker of `M` or the marker of the other output run at the
other end of the run of `M` from its place. -/
theorem GatherShape.endsO (hNs : ∀ j < nO, N (srcLetter W M j)) {j : ℕ} (hj : j < nO) :
    EndsAt W (.comp G M) (tgtLetter W G j) := by
  have hjl : j < (runSrc W M 0).length := by rw [hlen]; exact hj
  obtain ⟨oth, hne, hv, hlo, hu⟩ := hM.ends_src hjl (hNs j hj)
  have hlinkO : LinkedAt W (.comp G M) 0 (tgtLetter W G j) (oO j, 0) :=
    (hG.linkedO hlen hj).mpr (.inl ⟨hG.oO_lt hj, j, hj, Relation.EqvGen.refl _, hG.linkO j hj⟩)
  -- a marker of `G` linked to the run is an output marker of a place on the run of `M`
  have hGmk : ∀ i < nO, LinkedAt W (.comp G M) 0 (tgtLetter W G j) (oO i, 0) →
      LinkedAt W M 0 (srcLetter W M j) (srcLetter W M i) := by
    intro i hi hl
    rcases (hG.linkedO hlen hj).mp hl with ⟨-, k, hk, h1, h2⟩ | ⟨h, -⟩
    · rw [hG.sepO k hk i hi (h2.trans' (hG.linkO i hi).symm')] at h1; exact h1
    · have := hG.oO_lt hi; simp at h; omega
  have hnoI : ∀ i < nI, ¬ LinkedAt W (.comp G M) 0 (tgtLetter W G j) (i, 0) := by
    intro i hi hl
    rcases (hG.linkedO hlen hj).mp hl with ⟨-, k, hk, -, h2⟩ | ⟨h, -⟩
    · exact hG.sepIO i hi k hk h2.symm'
    · have := hG.src_lt hi; simp at h; omega
  have hMmk : ∀ e ∈ markers M, LinkedAt W (.comp G M) 0 (tgtLetter W G j) (e.1 + leafCount G, 0) →
      LinkedAt W M 0 (srcLetter W M j) (e.1, 0) := by
    intro e he hl
    rcases (hG.linkedO hlen hj).mp hl with ⟨h, -⟩ | ⟨-, h⟩
    · simp at h
    · simpa [unshiftL] using h
  rcases oth with o | j'
  · obtain ⟨e₀, he₀, rfl⟩ := hv
    refine ⟨.marker (oO j), .marker (e₀.1 + leafCount G), fun h => ?_, hG.valid_markerO hj, runEndPt_valid_comp_right (G := G) he₀,
      hlinkO, (hG.linkedO hlen hj).mpr (.inr ⟨by simp [RunEndPt.letter], by simpa [RunEndPt.letter, unshiftL] using hlo⟩), fun c hc hl => ?_⟩
    · simp only [RunEndPt.marker.injEq] at h; have := hG.oO_lt hj; omega
    rcases hG.valid_cases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩
    · exact absurd hl (hnoI i hi)
    · have h := hGmk i hi hl
      by_cases hij : i = j
      · exact .inl (by rw [hij])
      · rcases hu (.src i) (show i < (runSrc W M 0).length by omega) h with h' | h'
        · simp only [RunEndPt.src.injEq] at h'; exact absurd h' hij
        · cases h'
    · rcases hu (.marker e.1) ⟨e, he, rfl⟩ (hMmk e he hl) with h' | h'
      · cases h'
      · simp only [RunEndPt.marker.injEq] at h'; exact .inr (by rw [h'])
    · rw [hG.letter_src hk] at hl; exact absurd hl (hnoI k hk)
  · have hj' : j' < nO := by have : j' < (runSrc W M 0).length := hv; omega
    have hjj : j' ≠ j := fun h => hne (by rw [h])
    refine ⟨.marker (oO j), .marker (oO j'), fun h => ?_, hG.valid_markerO hj, hG.valid_markerO hj', hlinkO,
      (hG.linkedO hlen hj).mpr (.inl ⟨hG.oO_lt hj', j', hj', hlo, hG.linkO j' hj'⟩), fun c hc hl => ?_⟩
    · simp only [RunEndPt.marker.injEq] at h
      have h1 : LinkedAt W G 0 (tgtLetter W G j) (tgtLetter W G j') :=
        (hG.linkO j hj).trans' (by rw [h]; exact (hG.linkO j' hj').symm')
      exact hjj (hG.sepO j hj j' hj' h1).symm
    rcases hG.valid_cases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩
    · exact absurd hl (hnoI i hi)
    · have h := hGmk i hi hl
      by_cases hij : i = j
      · exact .inl (by rw [hij])
      · rcases hu (.src i) (show i < (runSrc W M 0).length by omega) h with h' | h'
        · simp only [RunEndPt.src.injEq] at h'; exact absurd h' hij
        · simp only [RunEndPt.src.injEq] at h'; exact .inr (by rw [h'])
    · rcases hu (.marker e.1) ⟨e, he, rfl⟩ (hMmk e he hl) with h' | h' <;> cases h'
    · rw [hG.letter_src hk] at hl; exact absurd hl (hnoI k hk)

/-- The ends of a run of `M` that meets no place of its source: those of `M`, moved. -/
theorem GatherShape.endsM {y : ℕ × ℕ} (hy : LetterAt W M 0 y) (hNy : N y)
    (hno : ∀ k < nO, ¬ LinkedAt W M 0 y (srcLetter W M k)) : EndsAt W (.comp G M) (shiftL (leafCount G) y) := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := hM.ends y hy hNy
  have hmk : ∀ {c : RunEndPt}, c.Valid W M → LinkedAt W M 0 y (c.letter W M) → ∃ e ∈ markers M, c = .marker e.1 := by
    intro c hc hl
    rcases c with o | k
    · obtain ⟨e, he, rfl⟩ := hc; exact ⟨e, he, rfl⟩
    · exact absurd hl (hno k (by have : k < (runSrc W M 0).length := hc; omega))
  obtain ⟨ea, hea, rfl⟩ := hmk ha hla
  obtain ⟨eb, heb, rfl⟩ := hmk hb hlb
  have hL := fun {w : ℕ × ℕ} => hG.linkedM (M := M) (w := w) hlen hno
  refine ⟨.marker (ea.1 + leafCount G), .marker (eb.1 + leafCount G), fun h => hab ?_, runEndPt_valid_comp_right (G := G) hea,
    runEndPt_valid_comp_right (G := G) heb, hL.mpr ⟨by simp [RunEndPt.letter], by simpa [RunEndPt.letter, unshiftL] using hla⟩,
    hL.mpr ⟨by simp [RunEndPt.letter], by simpa [RunEndPt.letter, unshiftL] using hlb⟩, fun c hc hl => ?_⟩
  · simp only [RunEndPt.marker.injEq] at h ⊢; omega
  rcases hG.valid_cases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩
  · have := (hL.mp hl).1; have := hG.src_lt hi; simp [RunEndPt.letter] at *; omega
  · have := (hL.mp hl).1; have := hG.oO_lt hi; simp [RunEndPt.letter] at *; omega
  · have h := (hL.mp hl).2
    rcases hu (.marker e.1) ⟨e, he, rfl⟩ (by simpa [unshiftL, RunEndPt.letter] using h) with h' | h'
    · simp only [RunEndPt.marker.injEq] at h'; exact .inl (by rw [h'])
    · simp only [RunEndPt.marker.injEq] at h'; exact .inr (by rw [h'])
  · rw [hG.letter_src hk] at hl; have := (hL.mp hl).1; have := hG.src_lt hk; simp at *; omega

/-- The start of an output run of `G` (see the head of the file). -/
theorem GatherShape.startO (hnd : ∀ j < nO, ∀ k < nO, srcLetter W M j = srcLetter W M k → j = k)
    (hNs : ∀ j < nO, N (srcLetter W M j))
    (hstart : ∀ j < nO, (st (cO j) = true ↔ (((runSrc W M 0).getD j ((0, 0), false)).2 = false ∧
      ∀ e ∈ markers M, LinkedAt W M 0 (srcLetter W M j) (e.1, 0) → st e.2.1 = false))) {j : ℕ} (hj : j < nO) :
    StartAt W (.comp G M) st (tgtLetter W G j) := by
  have hjl : j < (runSrc W M 0).length := by rw [hlen]; exact hj
  have hLO := fun {w : ℕ × ℕ} => hG.linkedO (M := M) (w := w) hlen hj
  have hGmk : ∀ i < nO, LinkedAt W (.comp G M) 0 (tgtLetter W G j) (oO i, 0) →
      LinkedAt W M 0 (srcLetter W M j) (srcLetter W M i) := by
    intro i hi hl
    rcases hLO.mp hl with ⟨-, k, hk, h1, h2⟩ | ⟨h, -⟩
    · rw [hG.sepO k hk i hi (h2.trans' (hG.linkO i hi).symm')] at h1; exact h1
    · have := hG.oO_lt hi; simp at h; omega
  have hnoI : ∀ i < nI, ¬ LinkedAt W (.comp G M) 0 (tgtLetter W G j) (i, 0) := by
    intro i hi hl
    rcases hLO.mp hl with ⟨-, k, hk, -, h2⟩ | ⟨h, -⟩
    · exact hG.sepIO i hi k hk h2.symm'
    · have := hG.src_lt hi; simp at h; omega
  have hMmk : ∀ e ∈ markers M, LinkedAt W (.comp G M) 0 (tgtLetter W G j) (e.1 + leafCount G, 0) →
      LinkedAt W M 0 (srcLetter W M j) (e.1, 0) := by
    intro e he hl
    rcases hLO.mp hl with ⟨h, -⟩ | ⟨-, h⟩
    · simp at h
    · simpa [unshiftL] using h
  obtain ⟨aM, ⟨haM, hlaM⟩, huM⟩ := hM.start _ (srcLetter_letter hjl) (hNs j hj)
  by_cases hst : ∃ e ∈ markers M, LinkedAt W M 0 (srcLetter W M j) (e.1, 0) ∧ st e.2.1 = true
  · obtain ⟨e, he, hle, hse⟩ := hst
    have heM : aM = (e.1, 0) := (huM (e.1, 0) ⟨.inl ⟨e, he, rfl, hse⟩, hle⟩).symm
    refine ⟨(e.1 + leafCount G, 0), ⟨.inl ⟨(e.1 + leafCount G, e.2), mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩), rfl,
      hse⟩, hLO.mpr (.inr ⟨by simp, by simpa [unshiftL] using hle⟩)⟩, fun a ⟨ha, hl⟩ => ?_⟩
    rcases hG.start_cases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl, hs⟩ | ⟨e', he', rfl, hs⟩
    · exact absurd hl (hnoI i hi)
    · have h := hGmk i hi hl
      have := ((hstart i hi).mp hs).2 e he (h.symm'.trans' hle)
      rw [hse] at this; cases this
    · have h := hMmk e' he' hl
      have := huM (e'.1, 0) ⟨.inl ⟨e', he', rfl, hs⟩, h⟩
      rw [heM] at this
      simp only [Prod.mk.injEq] at this; rw [this.1]
  · rcases haM with ⟨e, he, rfl, hs⟩ | ⟨haM, -⟩
    · exact absurd ⟨e, he, hlaM, hs⟩ hst
    obtain ⟨k, hk, rfl, hb⟩ := mem_src_index haM
    have hk' : k < nO := by omega
    have hsk : st (cO k) = true := (hstart k hk').mpr ⟨hb, fun e he hl => by
      by_contra h; exact hst ⟨e, he, hlaM.trans' hl, by simpa using h⟩⟩
    obtain ⟨eO, heO, h1, h2⟩ := hG.mkO k hk'
    refine ⟨(oO k, 0), ⟨.inl ⟨eO, mem_markers_comp.mpr (.inl heO), by rw [h1], by rw [h2]; exact hsk⟩,
      hLO.mpr (.inl ⟨hG.oO_lt hk', k, hk', hlaM, hG.linkO k hk'⟩)⟩, fun a ⟨ha, hl⟩ => ?_⟩
    rcases hG.start_cases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl, hs⟩ | ⟨e', he', rfl, hs⟩
    · exact absurd hl (hnoI i hi)
    · have h := hGmk i hi hl
      have hbi := ((hstart i hi).mp hs).1
      have hmem : (srcLetter W M i, false) ∈ runSrc W M 0 := by
        have := getElem?_src (show i < (runSrc W M 0).length by omega)
        rw [hbi] at this; exact List.mem_of_getElem? this
      have := huM _ ⟨.inr ⟨hmem, fun e he hs hle => hst ⟨e, he, h.trans' hle, hs⟩⟩, h⟩
      rw [hnd i hi k hk' this]
    · exact absurd ⟨e', he', hMmk e' he' hl, hs⟩ hst

/-- The start of a run of `M` that meets no place of its source: that of `M`, moved. -/
theorem GatherShape.startM {y : ℕ × ℕ} (hy : LetterAt W M 0 y) (hNy : N y)
    (hno : ∀ k < nO, ¬ LinkedAt W M 0 y (srcLetter W M k)) : StartAt W (.comp G M) st (shiftL (leafCount G) y) := by
  have hL := fun {w : ℕ × ℕ} => hG.linkedM (M := M) (w := w) hlen hno
  obtain ⟨aM, ⟨haM, hlaM⟩, huM⟩ := hM.start y hy hNy
  rcases haM with ⟨e, he, rfl, hs⟩ | haM
  · refine ⟨(e.1 + leafCount G, 0), ⟨.inl ⟨(e.1 + leafCount G, e.2), mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩), rfl,
      hs⟩, hL.mpr ⟨by simp, by simpa [unshiftL] using hlaM⟩⟩, fun a ⟨ha, hl⟩ => ?_⟩
    rcases hG.start_cases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl, -⟩ | ⟨e', he', rfl, hs'⟩
    · have := (hL.mp hl).1; have := hG.src_lt hi; simp at *; omega
    · have := (hL.mp hl).1; have := hG.oO_lt hi; simp at *; omega
    · have h := (hL.mp hl).2
      have := huM (e'.1, 0) ⟨.inl ⟨e', he', rfl, hs'⟩, by simpa [unshiftL] using h⟩
      simp only [Prod.mk.injEq] at this; rw [this.1]
  · obtain ⟨k, hk, rfl, -⟩ := mem_src_index haM.1
    exact absurd hlaM (hno k (by omega))

/-- **The ends and the starts of the runs of new letters through a gathering map** (see the head of the file). -/
theorem RunsShape.gather (hnd : ∀ j < nO, ∀ k < nO, srcLetter W M j = srcLetter W M k → j = k)
    (hNs : ∀ j < nO, N (srcLetter W M j))
    (hstart : ∀ j < nO, (st (cO j) = true ↔ (((runSrc W M 0).getD j ((0, 0), false)).2 = false ∧
      ∀ e ∈ markers M, LinkedAt W M 0 (srcLetter W M j) (e.1, 0) → st e.2.1 = false))) :
    RunsShape W (.comp G M) (newC (leafCount G) (fun _ => True) N) st := by
  have zipk : ∀ k < nO, LinkedAt W (.comp G M) 0 (tgtLetter W G k) (shiftL (leafCount G) (srcLetter W M k)) :=
    fun k hk => linkedAt_comp_zip0 (getElem?_tgt (by rw [hG.tgtLen]; exact hk)) (getElem?_src (by rw [hlen]; exact hk))
  -- every letter of the composite is on an input run, an output run, or a run of `M` alone
  have cls : ∀ x, LetterAt W (.comp G M) 0 x → newC (leafCount G) (fun _ => True) N x →
      (∃ j < nI, LinkedAt W (.comp G M) 0 x (j, 0)) ∨ (∃ j < nO, LinkedAt W (.comp G M) 0 x (tgtLetter W G j)) ∨
      (∃ y, LetterAt W M 0 y ∧ N y ∧ (∀ k < nO, ¬ LinkedAt W M 0 y (srcLetter W M k)) ∧ x = shiftL (leafCount G) y) := by
    intro x hx hn
    rcases (runLetter_comp0 W G M x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · rcases hG.cover x hx with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · exact .inl ⟨j, hj, h.comp_left⟩
      · exact .inr (.inl ⟨j, hj, h.comp_left⟩)
    · have e : shiftL (leafCount G) (x.1 - leafCount G, x.2) = x := shiftL_unshiftL hl
      rw [← e, newC_shift] at hn
      by_cases hk : ∃ k < nO, LinkedAt W M 0 (x.1 - leafCount G, x.2) (srcLetter W M k)
      · obtain ⟨k, hk, h⟩ := hk
        have := linkedAt_comp_right0 (f := G) h
        rw [e] at this
        exact .inr (.inl ⟨k, hk, this.trans' (zipk k hk).symm'⟩)
      · push Not at hk
        exact .inr (.inr ⟨_, hx, hn, fun k hk' => hk k hk', e.symm⟩)
  refine ⟨fun x hx hn => ?_, fun x hx hn => ?_⟩
  · rcases cls x hx hn with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨y, hy, hNy, hno, rfl⟩
    · exact (hG.endsI hj).of_linked h
    · exact (hG.endsO hM hlen hNs hj).of_linked h
    · exact hG.endsM hM hlen hy hNy hno
  · rcases cls x hx hn with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨y, hy, hNy, hno, rfl⟩
    · exact (hG.startI hj).of_linked h
    · exact (hG.startO hM hlen hnd hNs hstart hj).of_linked h
    · exact hG.startM hM hlen hy hNy hno

end Shape

end SymPlGH.Paper.Section14Record
