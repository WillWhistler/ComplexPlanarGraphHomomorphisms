module

public import SymPlGH.Evaluation.Odd.Record.MultLinesOfMorita

/-!
# The word lines of the partial bijections as lines with multiplicities

Lemma 13.23 (a word line has multiplicity at most one, and none unless its left block is the block that the
partial bijection of the word pairs with its right block), Section 14.

Lines with multiplicities (`MultLines`) restrict to the identifications of `WordLines`: at a right block `c` the left
block of a selected word is the one its partial maps reach (`MoritaLines.leftOf`), with the multiplicity index taking
the first copy of each letter (`MoritaLines.leftIdx`); the line of the word at `(b, c)` is the line at that index, and
zero off the partial bijection (`MultLines.toWordLines`). On words of line letters this index is the only one
(`MoritaLines.leftIdx_of_isLine`), so the two families agree there, with equal norms (`MultLines.toWordLines_line`,
`MultLines.toWordLines_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The left block of a selected word at a right block, with the multiplicity index along its partial maps**: at
every letter the block that `leftOf` chooses, and the first copy of the letter there. -/
def leftIdx : (sw : SelWord R) → (c : Fin M.blocks) → Option (Σ b, M.MIdx sw b c)
  | [], c => some ⟨c, ⟨rfl⟩⟩
  | ⟨a, i⟩ :: rest, c => (leftIdx rest c).bind fun x => by
      classical
      exact if h : ∃ b, 0 < M.mult a i b x.1 then
        some ⟨Classical.choose h, ⟨x.1, ⟨0, Classical.choose_spec h⟩, x.2⟩⟩ else none

/-- The block of `leftIdx` is that of `leftOf`. -/
theorem leftIdx_fst : ∀ (sw : SelWord R) (c : Fin M.blocks), (M.leftIdx sw c).map Sigma.fst = M.leftOf sw c
  | [], c => rfl
  | ⟨a, i⟩ :: rest, c => by
      have ih := leftIdx_fst rest c
      simp only [leftIdx, leftOf]
      rw [← ih]
      cases M.leftIdx rest c with
      | none => rfl
      | some x =>
          simp only [Option.bind_some, Option.map_some]
          split_ifs <;> rfl

/-- The left block of a selected word at `c` is `b` exactly when the left index at `c` is some
multiplicity index from `b` to `c`. -/
theorem leftOf_eq_some_iff (sw : SelWord R) (b c : Fin M.blocks) :
    M.leftOf sw c = some b ↔ ∃ ι : M.MIdx sw b c, M.leftIdx sw c = some ⟨b, ι⟩ := by
  rw [← M.leftIdx_fst]
  constructor
  · intro h
    cases hx : M.leftIdx sw c with
    | none =>
        rw [hx] at h
        simp at h
    | some x =>
        rw [hx, Option.map_some] at h
        obtain ⟨b', ι⟩ := x
        have hb : b' = b := Option.some.inj h
        subst hb
        exact ⟨ι, rfl⟩
  · rintro ⟨ι, h⟩
    simp [h]

/-- The index of `leftIdx` with a line letter in front, from that of the rest, when the letter reaches the block
`b`. -/
theorem leftIdx_cons (a : Fin R.letters) (i : Fin (R.readerCount a)) (rest : SelWord R) (b c c' : Fin M.blocks)
    (ι : M.MIdx rest c' c) (h : M.leftIdx rest c = some ⟨c', ι⟩) (ha : M.isLine a) (hb : 0 < M.mult a i b c') :
    M.leftIdx (⟨a, i⟩ :: rest) c = some ⟨b, ⟨c', ⟨0, hb⟩, ι⟩⟩ := by
  have hex : ∃ b, 0 < M.mult a i b c' := ⟨b, hb⟩
  have hch : Classical.choose hex = b := M.line_partial a ha i _ _ c' (Classical.choose_spec hex) hb
  have key : ∀ (b₁ : Fin M.blocks) (e : b₁ = b) (h₁ : 0 < M.mult a i b₁ c'),
      (⟨b₁, ⟨c', ⟨0, h₁⟩, ι⟩⟩ : Σ b, M.MIdx (⟨a, i⟩ :: rest) b c) = ⟨b, ⟨c', ⟨0, hb⟩, ι⟩⟩ := by
    intro b₁ e h₁
    subst e
    rfl
  simp only [leftIdx, h, Option.bind_some]
  rw [dite_eq_left hex]
  exact congrArg some (key _ hch _)

/-- **On words of line letters the multiplicity indices are those of `leftIdx`**: at every pair of blocks there is at
most one index, the one along the partial bijection. -/
theorem leftIdx_of_isLine : ∀ (sw : SelWord R), (∀ s ∈ sw, M.isLine s.1) →
    ∀ (b c : Fin M.blocks) (ι : M.MIdx sw b c), M.leftIdx sw c = some ⟨b, ι⟩
  | [], _, b, c, ι => by
      obtain ⟨rfl⟩ := ι
      rfl
  | ⟨a, i⟩ :: rest, hl, b, c, ⟨c', μ, ι⟩ => by
      have ih := leftIdx_of_isLine rest (fun s hs => hl s (List.mem_cons_of_mem _ hs)) c' c ι
      have ha : M.isLine a := hl _ List.mem_cons_self
      have hb : 0 < M.mult a i b c' := Nat.lt_of_le_of_lt (Nat.zero_le _) μ.isLt
      rw [M.leftIdx_cons a i rest b c c' ι ih ha hb]
      have hμ : μ = ⟨0, hb⟩ := by
        apply Fin.ext
        have h1 := M.line_rankOne a ha i b c'
        have h2 := μ.isLt
        show μ.val = 0
        omega
      subst hμ
      rfl

/-- On words of line letters the multiplicity indices at a pair are at most one. -/
theorem midx_subsingleton (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) (b c : Fin M.blocks) :
    Subsingleton (M.MIdx sw b c) :=
  ⟨fun ι ι' => eq_of_heq (Sigma.mk.inj_iff.mp
    (Option.some.inj ((M.leftIdx_of_isLine sw hl b c ι).symm.trans (M.leftIdx_of_isLine sw hl b c ι')))).2⟩

/-- On or off the partial bijection: either the pair carries the index of `leftIdx`, or the word has another left
block at `c`. -/
theorem leftIdx_cases (sw : SelWord R) (b c : Fin M.blocks) :
    (∃ ι : M.MIdx sw b c, M.leftIdx sw c = some ⟨b, ι⟩) ∨ M.leftOf sw c ≠ some b := by
  by_cases h : M.leftOf sw c = some b
  · exact Or.inl ((M.leftOf_eq_some_iff sw b c).mp h)
  · exact Or.inr h

variable {M} (hsize : ∀ b, 0 < M.size b)

/-- The line of a word at the pair `(b, c)` read at an index `x` of `leftIdx`: the line at its multiplicity index
when its block is `b`, and zero otherwise. -/
def lineAt (sw : SelWord R) (b c : Fin M.blocks) (x : Σ b', M.MIdx sw b' c) (j : Fin (M.size b))
    (k : Fin (M.size c)) : sw.Coords → L.K :=
  if h : x.1 = b then M.mline hsize sw b c (h ▸ x.2) j k else 0

/-- **The line of a selected word at a pair of blocks along its partial maps**: the line at the index of
`leftIdx`, zero off the partial bijection. -/
def wline (sw : SelWord R) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) : sw.Coords → L.K :=
  (M.leftIdx sw c).elim 0 fun x => lineAt hsize sw b c x j k

/-- When the left index at `c` is `⟨b, ι⟩`, the word line from `b` to `c` is the multiplicity line
at `ι`. -/
theorem wline_of_leftIdx {sw : SelWord R} {b c : Fin M.blocks} {ι : M.MIdx sw b c}
    (h : M.leftIdx sw c = some ⟨b, ι⟩) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    wline hsize sw b c j k = M.mline hsize sw b c ι j k := by
  show (M.leftIdx sw c).elim 0 (fun x => lineAt hsize sw b c x j k) = _
  rw [h]
  show lineAt hsize sw b c ⟨b, ι⟩ j k = _
  rw [lineAt, dite_eq_left rfl]

/-- When `b` is not the left block of the word at `c`, the word line from `b` to `c` is zero. -/
theorem wline_off {sw : SelWord R} {b c : Fin M.blocks} (h : M.leftOf sw c ≠ some b) (j : Fin (M.size b))
    (k : Fin (M.size c)) : wline hsize sw b c j k = 0 := by
  cases hx : M.leftIdx sw c with
  | none => simp [wline, hx]
  | some x =>
      obtain ⟨b', ι⟩ := x
      have hb : b' ≠ b := by
        intro e
        subst e
        exact h ((M.leftOf_eq_some_iff sw b' c).mpr ⟨ι, hx⟩)
      simp [wline, hx, lineAt, hb]

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- The norm of a selected word at a right block: that of its line at the index of `leftIdx`. -/
def wnorm (sw : SelWord R) (c : Fin M.blocks) : L.K :=
  (M.leftIdx sw c).elim 1 fun x => ML.norm sw x.1 c x.2

/-- When the left index at `c` is `⟨b, ι⟩`, the word norm at `c` is the norm of the line at `ι`. -/
theorem wnorm_of_leftIdx {sw : SelWord R} {b c : Fin M.blocks} {ι : M.MIdx sw b c}
    (h : M.leftIdx sw c = some ⟨b, ι⟩) : ML.wnorm sw c = ML.norm sw b c ι := by
  simp [wnorm, h]

/-- **The word lines of the partial bijections** (Lemma 13.23): the restriction of the lines with
multiplicities to the index along the partial maps of every selected word. -/
def toWordLines : WordLines M where
  line := MoritaLines.wline hsize
  norm := ML.wnorm
  line_off := fun _ _ _ j k h => MoritaLines.wline_off hsize h j k
  norm_ne := by
    intro sw b c _ h
    obtain ⟨ι, hι⟩ := (M.leftOf_eq_some_iff sw b c).mp h
    rw [ML.wnorm_of_leftIdx hι]
    exact ML.norm_ne sw b c ι
  line_sel := by
    intro sw b c j k
    rcases M.leftIdx_cases sw b c with ⟨ι, hι⟩ | h
    · rw [MoritaLines.wline_of_leftIdx hsize hι]
      exact ML.line_sel sw b c ι j k
    · rw [MoritaLines.wline_off hsize h, Matrix.mulVec_zero]
  line_left := by
    intro sw b c j k b' j' j''
    rcases M.leftIdx_cases sw b c with ⟨ι, hι⟩ | h
    · rw [MoritaLines.wline_of_leftIdx hsize hι, ML.line_left]
      split_ifs
      · exact (MoritaLines.wline_of_leftIdx hsize hι _ _).symm
      · rfl
      · rfl
    · rw [MoritaLines.wline_off hsize h, Matrix.mulVec_zero]
      split_ifs
      · exact (MoritaLines.wline_off hsize h _ _).symm
      · rfl
      · rfl
  line_right := by
    intro sw b c j k c' k' k''
    rcases M.leftIdx_cases sw b c with ⟨ι, hι⟩ | h
    · rw [MoritaLines.wline_of_leftIdx hsize hι, ML.line_right]
      split_ifs
      · exact (MoritaLines.wline_of_leftIdx hsize hι _ _).symm
      · rfl
      · rfl
    · rw [MoritaLines.wline_off hsize h, Matrix.mulVec_zero]
      split_ifs
      · exact (MoritaLines.wline_off hsize h _ _).symm
      · rfl
      · rfl
  line_orth := by
    intro sw b c j k b' c' j' k'
    rcases M.leftIdx_cases sw b c with ⟨ι, hι⟩ | h
    · rcases M.leftIdx_cases sw b' c' with ⟨ι', hι'⟩ | h'
      · rw [MoritaLines.wline_of_leftIdx hsize hι, MoritaLines.wline_of_leftIdx hsize hι']
        by_cases hp : b = b' ∧ c = c'
        · obtain ⟨rfl, rfl⟩ := hp
          have e : ι = ι' := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (hι.symm.trans hι'))).2
          subst e
          have hl : M.leftOf sw c = some b := (M.leftOf_eq_some_iff sw b c).mpr ⟨ι, hι⟩
          rw [ML.line_orth, ML.wnorm_of_leftIdx hι, dite_eq_left ⟨rfl, rfl⟩]
          by_cases hjk : j = j' ∧ k = k'
          · rw [ite_eq_left (show ι = ι ∧ j = j' ∧ k = k' from ⟨rfl, hjk⟩),
              ite_eq_left (show j = j' ∧ k = k' ∧ M.leftOf sw c = some b from ⟨hjk.1, hjk.2, hl⟩)]
          · rw [ite_eq_right (show ¬ (ι = ι ∧ j = j' ∧ k = k') from fun h => hjk h.2),
              ite_eq_right (show ¬ (j = j' ∧ k = k' ∧ M.leftOf sw c = some b) from fun h => hjk ⟨h.1, h.2.1⟩)]
        · rw [ML.line_orth_pair sw b c b' c' ι ι' j k j' k' hp, dite_eq_right hp]
      · rw [MoritaLines.wline_off hsize h', MoritaRel.inner_zero_right]
        by_cases hp : b = b' ∧ c = c'
        · obtain ⟨rfl, rfl⟩ := hp
          exact absurd ((M.leftOf_eq_some_iff sw b c).mpr ⟨ι, hι⟩) h'
        · rw [dite_eq_right hp]
    · rw [MoritaLines.wline_off hsize h, MoritaRel.inner_zero_left]
      by_cases hp : b = b' ∧ c = c'
      · obtain ⟨rfl, rfl⟩ := hp
        rw [dite_eq_left ⟨rfl, rfl⟩,
          ite_eq_right (show ¬ (j = j' ∧ k = k' ∧ M.leftOf sw c = some b) from fun h' => h h'.2.2)]
      · rw [dite_eq_right hp]
  sel_expand := by
    intro sw hl v
    rw [ML.sel_expand]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rcases M.leftIdx_cases sw b c with ⟨ι, hι⟩ | h
    · have huniq : ∀ ι' : M.MIdx sw b c, ι' = ι := fun ι' =>
        eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj ((M.leftIdx_of_isLine sw hl b c ι').symm.trans hι))).2
      rw [Finset.sum_eq_single ι (fun ι' _ hne => absurd (huniq ι') hne) (by simp)]
      simp only [MoritaLines.wline_of_leftIdx hsize hι, ML.wnorm_of_leftIdx hι]
    · have hempty : ∀ ι' : M.MIdx sw b c, False := fun ι' =>
        h ((M.leftOf_eq_some_iff sw b c).mpr ⟨ι', M.leftIdx_of_isLine sw hl b c ι'⟩)
      rw [Finset.sum_eq_zero fun ι' _ => (hempty ι').elim]
      simp [MoritaLines.wline_off hsize h]
  line_nil := by
    intro b c j k
    by_cases h : b = c
    · subst h
      have hl : M.leftIdx [] b = some ⟨b, ⟨rfl⟩⟩ := rfl
      rw [MoritaLines.wline_of_leftIdx hsize hl, dite_eq_left rfl, MoritaLines.mline_nil]
    · have hl : M.leftOf [] c ≠ some b := fun e => h (Option.some.inj e).symm
      rw [MoritaLines.wline_off hsize hl, dite_eq_right h]
      rfl
  line_cons := by
    intro a i rest b c j k c' ha hmid hc μ
    obtain ⟨ι, hι⟩ := (M.leftOf_eq_some_iff rest c' c).mp hmid
    have hb : 0 < M.mult a i b c' := Nat.lt_of_le_of_lt (Nat.zero_le _) μ.isLt
    rw [MoritaLines.wline_of_leftIdx hsize (M.leftIdx_cons a i rest b c c' ι hι ha hb),
      MoritaLines.wline_of_leftIdx hsize hι, MoritaLines.mline_cons]
    have hμ : μ = ⟨0, hb⟩ := by
      apply Fin.ext
      have h1 := M.line_rankOne a ha i b c'
      have h2 := μ.isLt
      show μ.val = 0
      omega
    subst hμ
    rfl

/-- **On words of line letters the word lines are the lines with multiplicities** at the only multiplicity index. -/
theorem toWordLines_line (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) (b c : Fin M.blocks)
    (ι : M.MIdx sw b c) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    ML.toWordLines.line sw b c j k = M.mline hsize sw b c ι j k :=
  MoritaLines.wline_of_leftIdx hsize (M.leftIdx_of_isLine sw hl b c ι) j k

/-- **On words of line letters the norms agree.** -/
theorem toWordLines_norm (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) (b c : Fin M.blocks)
    (ι : M.MIdx sw b c) : ML.toWordLines.norm sw c = ML.norm sw b c ι :=
  ML.wnorm_of_leftIdx (M.leftIdx_of_isLine sw hl b c ι)

end MultLines

end SymPlGH.Evaluation.Odd.Record
