module

public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabels

/-!
# The strands of a recipe on the letters of its words

Lemma 14.23 (a strand is a path through the nodes with one start) and Lemma 14.34
(the access to the word program: every owner recipe is typed by its segments, each segment
references a ribbon interval forward or in reversed dual order, or starts a fresh letter).

A letter of a word occurrence of a recipe is its address and its index. The source and the target of a recipe read
letters of its words, some dualized (`Expr.srcPos`, `Expr.tgtPos`: a cap reads its word dualized, then forward, and a
cup forward, then dualized). Two letters are joined (`Expr.Joins`) when a composite reads one at the target of its
first arm and the other at the same place of the source of its second, or when a table of list `1` continues one into
the other; the flag says whether one reads the dual of the other. The strands are the classes of the joins
(`Expr.Linked`). A recipe typed by labels gives the letters of one strand one label, up to the dual, and a recipe typed
on words whose tables continue their letters gives them one letter, up to the same dual (`Expr.labLetter_of_linked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A labelled segment, dualized when `b`. -/
def LabelSeg.flip (b : Bool) (z : LabelSeg) : LabelSeg := if b then LabelSeg.dual z else z

/-- Dualizing a label segment twice gives it back. -/
theorem LabelSeg.dual_dual (z : LabelSeg) : LabelSeg.dual (LabelSeg.dual z) = z := by
  obtain ⟨a, b, c⟩ := z
  simp [LabelSeg.dual]

/-- Flipping a label segment twice flips by the combined flag. -/
theorem LabelSeg.flip_flip (b c : Bool) (z : LabelSeg) :
    LabelSeg.flip b (LabelSeg.flip c z) = LabelSeg.flip (b != c) z := by
  cases b <;> cases c <;> simp [LabelSeg.flip, LabelSeg.dual_dual]

/-- A letter, dualized when `b`. -/
def letterFlip (b : Bool) (a : Letter) : Letter := if b then dualLetter a else a

/-- Flipping a letter twice flips by the combined flag. -/
theorem letterFlip_letterFlip (b c : Bool) (a : Letter) : letterFlip b (letterFlip c a) = letterFlip (b != c) a := by
  obtain ⟨x, y⟩ := a
  cases b <;> cases c <;> simp [letterFlip, dualLetter]

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-! ## The letters read by a recipe -/

/-- The letters of the word at an address, in order. -/
def posWord (w : ℕ) : List (ℕ × ℕ) := (List.range (ws.word w).length).map fun i => (w, i)

/-- There is one position per letter of a word. -/
theorem length_posWord (w : ℕ) : (posWord ws w).length = (ws.word w).length := by
  simp [posWord]

/-- A list at every address, as long as the word there, is read off the letters of the word. -/
theorem map_posWord_getD {α : Type} (w : ℕ) (F : ℕ → List α) (d : α) (h : (F w).length = (ws.word w).length) :
    (posWord ws w).map (fun x => (F x.1).getD x.2 d) = F w := by
  refine List.ext_getElem (by simp [posWord, h]) fun i h₁ h₂ => ?_
  simp [posWord, List.getElem?_eq_getElem h₂]

/-- **The letters read by the source of a recipe**, each with `true` when read dualized. -/
def srcPos : SymPlGH.Record.Direct.Expr → List ((ℕ × ℕ) × Bool)
  | .coupon _ s _ => (posWord ws s).map fun x => (x, false)
  | .identity w => (posWord ws w).map fun x => (x, false)
  | .cup _ => []
  | .cap w => ((posWord ws w).map fun x => (x, true)).reverse ++ (posWord ws w).map fun x => (x, false)
  | .comp f _ => srcPos f
  | .tensor f g => srcPos f ++ srcPos g

/-- **The letters read by the target of a recipe**, each with `true` when read dualized. -/
def tgtPos : SymPlGH.Record.Direct.Expr → List ((ℕ × ℕ) × Bool)
  | .coupon _ _ t => (posWord ws t).map fun x => (x, false)
  | .identity w => (posWord ws w).map fun x => (x, false)
  | .cup w => (posWord ws w).map (fun x => (x, false)) ++ ((posWord ws w).map fun x => (x, true)).reverse
  | .cap _ => []
  | .comp _ g => tgtPos g
  | .tensor f g => tgtPos f ++ tgtPos g

/-- A position of a word is the address with an index in range. -/
theorem mem_posWord {w : ℕ} {x : ℕ × ℕ} : x ∈ posWord ws w ↔ x.1 = w ∧ x.2 < (ws.word w).length := by
  obtain ⟨a, i⟩ := x
  simp only [posWord, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨i, hi, rfl, rfl⟩

/-- The letters read by the source of a recipe are letters of its words. -/
theorem srcPos_mem : ∀ (r : SymPlGH.Record.Direct.Expr), ∀ xb ∈ srcPos ws r, xb.1 ∈ r.addresses.flatMap (posWord ws)
  | .coupon _ s _, xb, h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_flatMap.mpr ⟨s, by simp [addresses], hx⟩
  | .identity w, xb, h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_flatMap.mpr ⟨w, by simp [addresses], hx⟩
  | .cup _, _, h => by simp [srcPos] at h
  | .cap w, xb, h => by
      simp only [srcPos, List.mem_append, List.mem_reverse, List.mem_map] at h
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact List.mem_flatMap.mpr ⟨w, by simp [addresses], hx⟩
  | .comp f _, xb, h => by
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (srcPos_mem f xb h)
      exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hx⟩
  | .tensor f g, xb, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (srcPos_mem f xb h)
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hx⟩
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (srcPos_mem g xb h)
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hx⟩

/-- The letters read by the target of a recipe are letters of its words. -/
theorem tgtPos_mem : ∀ (r : SymPlGH.Record.Direct.Expr), ∀ xb ∈ tgtPos ws r, xb.1 ∈ r.addresses.flatMap (posWord ws)
  | .coupon _ _ t, xb, h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_flatMap.mpr ⟨t, by simp [addresses], hx⟩
  | .identity w, xb, h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_flatMap.mpr ⟨w, by simp [addresses], hx⟩
  | .cup w, xb, h => by
      simp only [tgtPos, List.mem_append, List.mem_reverse, List.mem_map] at h
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact List.mem_flatMap.mpr ⟨w, by simp [addresses], hx⟩
  | .cap _, _, h => by simp [tgtPos] at h
  | .comp _ g, xb, h => by
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (tgtPos_mem g xb h)
      exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hx⟩
  | .tensor f g, xb, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (tgtPos_mem f xb h)
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hx⟩
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (tgtPos_mem g xb h)
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hx⟩

/-! ## The joins and the strands -/

/-- **Two letters of a recipe next to each other on a strand** (for Lemma 14.24), `φ` when one reads
the dual of the other:
a letter of the target of the first arm of a composite and the letter at its place in the source of the second, or a
continued output of a table of list `1` and its source, an input or, across a bend, an output. -/
def Joins : SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × ℕ → Bool → Prop
  | .coupon l s t, x, y, φ => listOne l = true ∧ ∃ j i, j < (ws.word t).length ∧
      i < (ws.word s).length + (ws.word t).length ∧
      tsrc l (ws.word s).length (ws.word t).length j = some i ∧ x = (t, j) ∧
      if i < (ws.word s).length then y = (s, i) ∧ φ = false else y = (t, i - (ws.word s).length) ∧ φ = true
  | .identity _, _, _, _ => False
  | .cup _, _, _, _ => False
  | .cap _, _, _, _ => False
  | .comp f g, x, y, φ => Joins f x y φ ∨ Joins g x y φ ∨
      ∃ (k : ℕ) (a b : Bool), (tgtPos ws f)[k]? = some (x, a) ∧ (srcPos ws g)[k]? = some (y, b) ∧ φ = (a != b)
  | .tensor f g, x, y, φ => Joins f x y φ ∨ Joins g x y φ

/-- **Two letters of a recipe on one strand**: the classes of the joins. -/
def Linked (r : SymPlGH.Record.Direct.Expr) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.EqvGen fun x y => ∃ φ, Joins ws listOne tsrc r x y φ

/-- **Joined letters are letters of the words of the recipe.** -/
theorem joins_mem : ∀ (r : SymPlGH.Record.Direct.Expr) {x y : ℕ × ℕ} {φ : Bool}, Joins ws listOne tsrc r x y φ →
    x ∈ r.addresses.flatMap (posWord ws) ∧ y ∈ r.addresses.flatMap (posWord ws)
  | .coupon l s t, x, y, φ, h => by
      obtain ⟨-, j, i, hj, hi, -, rfl, hcase⟩ := h
      refine ⟨List.mem_flatMap.mpr ⟨t, by simp [addresses], (mem_posWord ws).mpr ⟨rfl, hj⟩⟩, ?_⟩
      by_cases hin : i < (ws.word s).length
      · simp only [hin, ↓reduceIte] at hcase
        rw [hcase.1]
        exact List.mem_flatMap.mpr ⟨s, by simp [addresses], (mem_posWord ws).mpr ⟨rfl, hin⟩⟩
      · simp only [hin, ↓reduceIte] at hcase
        rw [hcase.1]
        exact List.mem_flatMap.mpr ⟨t, by simp [addresses], (mem_posWord ws).mpr ⟨rfl, by simp; omega⟩⟩
  | .identity _, _, _, _, h => (h : False).elim
  | .cup _, _, _, _, h => (h : False).elim
  | .cap _, _, _, _, h => (h : False).elim
  | .comp f g, x, y, φ, h => by
      have hf : ∀ z ∈ f.addresses.flatMap (posWord ws), z ∈ (Expr.comp f g).addresses.flatMap (posWord ws) := by
        intro z hz
        obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hz⟩
      have hg : ∀ z ∈ g.addresses.flatMap (posWord ws), z ∈ (Expr.comp f g).addresses.flatMap (posWord ws) := by
        intro z hz
        obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hz⟩
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · exact ⟨hf _ (joins_mem f h).1, hf _ (joins_mem f h).2⟩
      · exact ⟨hg _ (joins_mem g h).1, hg _ (joins_mem g h).2⟩
      · exact ⟨hf _ (tgtPos_mem ws f _ (List.mem_of_getElem? hx)),
          hg _ (srcPos_mem ws g _ (List.mem_of_getElem? hy))⟩
  | .tensor f g, x, y, φ, h => by
      have hf : ∀ z ∈ f.addresses.flatMap (posWord ws), z ∈ (Expr.tensor f g).addresses.flatMap (posWord ws) := by
        intro z hz
        obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hz⟩
      have hg : ∀ z ∈ g.addresses.flatMap (posWord ws), z ∈ (Expr.tensor f g).addresses.flatMap (posWord ws) := by
        intro z hz
        obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hz⟩
      rcases h with h | h
      · exact ⟨hf _ (joins_mem f h).1, hf _ (joins_mem f h).2⟩
      · exact ⟨hg _ (joins_mem g h).1, hg _ (joins_mem g h).2⟩

/-! ## Labels and letters along the strands -/

/-- The labelled segment of a letter of a recipe under a labelling of the addresses. -/
def labOf (lab : ℕ → List LabelSeg) (x : ℕ × ℕ) : LabelSeg := (lab x.1).getD x.2 (none, false, false)

/-- The letter of a letter of a recipe. -/
def letterOf (x : ℕ × ℕ) : Letter := (ws.word x.1).getD x.2 (0, false)

variable (lab : ℕ → List LabelSeg)

/-- **The labels of the source of a recipe typed by labels are those of its letters.** -/
theorem lblSrc_eq : ∀ r : SymPlGH.Record.Direct.Expr, r.LabelTyped lab ws listOne tsrc →
    r.lblSrc lab = (srcPos ws r).map fun xb => LabelSeg.flip xb.2 (labOf lab xb.1)
  | .coupon _ s _, h => by
      simp only [lblSrc, srcPos, List.map_map, Function.comp_def, LabelSeg.flip, Bool.false_eq_true, ↓reduceIte, labOf]
      exact (map_posWord_getD ws s lab _ h.1).symm
  | .identity w, h => by
      simp only [lblSrc, srcPos, List.map_map, Function.comp_def, LabelSeg.flip, Bool.false_eq_true, ↓reduceIte, labOf]
      exact (map_posWord_getD ws w lab _ h).symm
  | .cup _, _ => rfl
  | .cap w, h => by
      have e := (map_posWord_getD ws w lab (none, false, false) h).symm
      simp only [lblSrc, srcPos, List.map_append, List.map_reverse, List.map_map, Function.comp_def, LabelSeg.flip,
        ↓reduceIte, Bool.false_eq_true, dualLabels]
      conv_lhs => rw [e]
      simp [List.map_map, Function.comp_def, labOf]
  | .comp f _, h => lblSrc_eq f h.1
  | .tensor f g, h => by
      simp only [lblSrc, srcPos, List.map_append]
      rw [lblSrc_eq f h.1, lblSrc_eq g h.2]

/-- **The labels of the target of a recipe typed by labels are those of its letters.** -/
theorem lblTgt_eq : ∀ r : SymPlGH.Record.Direct.Expr, r.LabelTyped lab ws listOne tsrc →
    r.lblTgt lab = (tgtPos ws r).map fun xb => LabelSeg.flip xb.2 (labOf lab xb.1)
  | .coupon _ _ t, h => by
      simp only [lblTgt, tgtPos, List.map_map, Function.comp_def, LabelSeg.flip, Bool.false_eq_true, ↓reduceIte, labOf]
      exact (map_posWord_getD ws t lab _ h.2.1).symm
  | .identity w, h => by
      simp only [lblTgt, tgtPos, List.map_map, Function.comp_def, LabelSeg.flip, Bool.false_eq_true, ↓reduceIte, labOf]
      exact (map_posWord_getD ws w lab _ h).symm
  | .cup w, h => by
      have e := (map_posWord_getD ws w lab (none, false, false) h).symm
      simp only [lblTgt, tgtPos, List.map_append, List.map_reverse, List.map_map, Function.comp_def, LabelSeg.flip,
        ↓reduceIte, Bool.false_eq_true, dualLabels]
      conv_lhs => rw [e]
      simp [List.map_map, Function.comp_def, labOf]
  | .cap _, _ => rfl
  | .comp _ g, h => lblTgt_eq g h.2.1
  | .tensor f g, h => by
      simp only [lblTgt, tgtPos, List.map_append]
      rw [lblTgt_eq f h.1, lblTgt_eq g h.2]

/-- **The source of a recipe reads the letters of its words.** -/
theorem src_eq : ∀ r : SymPlGH.Record.Direct.Expr,
    r.src ws = (srcPos ws r).map fun xb => letterFlip xb.2 (letterOf ws xb.1)
  | .coupon _ s _ => by
      simp only [src, srcPos, List.map_map, Function.comp_def, letterFlip, Bool.false_eq_true, ↓reduceIte, letterOf]
      exact (map_posWord_getD ws s ws.word _ rfl).symm
  | .identity w => by
      simp only [src, srcPos, List.map_map, Function.comp_def, letterFlip, Bool.false_eq_true, ↓reduceIte, letterOf]
      exact (map_posWord_getD ws w ws.word _ rfl).symm
  | .cup _ => rfl
  | .cap w => by
      have e := (map_posWord_getD ws w ws.word (0, false) rfl).symm
      simp only [src, srcPos, List.map_append, List.map_reverse, List.map_map, Function.comp_def, letterFlip,
        ↓reduceIte, Bool.false_eq_true, WordNode.dualWord]
      conv_lhs => rw [e]
      simp [List.map_map, Function.comp_def, letterOf, dualLetter]
  | .comp f _ => src_eq f
  | .tensor f g => by
      simp only [src, srcPos, List.map_append]
      rw [src_eq f, src_eq g]

/-- **The target of a recipe reads the letters of its words.** -/
theorem tgt_eq : ∀ r : SymPlGH.Record.Direct.Expr,
    r.tgt ws = (tgtPos ws r).map fun xb => letterFlip xb.2 (letterOf ws xb.1)
  | .coupon _ _ t => by
      simp only [tgt, tgtPos, List.map_map, Function.comp_def, letterFlip, Bool.false_eq_true, ↓reduceIte, letterOf]
      exact (map_posWord_getD ws t ws.word _ rfl).symm
  | .identity w => by
      simp only [tgt, tgtPos, List.map_map, Function.comp_def, letterFlip, Bool.false_eq_true, ↓reduceIte, letterOf]
      exact (map_posWord_getD ws w ws.word _ rfl).symm
  | .cup w => by
      have e := (map_posWord_getD ws w ws.word (0, false) rfl).symm
      simp only [tgt, tgtPos, List.map_append, List.map_reverse, List.map_map, Function.comp_def, letterFlip,
        ↓reduceIte, Bool.false_eq_true, WordNode.dualWord]
      conv_lhs => rw [e]
      simp [List.map_map, Function.comp_def, letterOf, dualLetter]
  | .cap _ => rfl
  | .comp _ g => tgt_eq g
  | .tensor f g => by
      simp only [tgt, tgtPos, List.map_append]
      rw [tgt_eq f, tgt_eq g]

/-- **The tables of a recipe continue their letters** (for Lemma 9.14): at every table of list `1` a continued output is
the letter of its source, an input or, across a bend, the dual of an output. -/
def TablesContinue : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t => listOne l = true → ∀ j < (ws.word t).length, ∀ i,
      i < (ws.word s).length + (ws.word t).length → tsrc l (ws.word s).length (ws.word t).length j = some i →
        letterOf ws (t, j) = if i < (ws.word s).length then letterOf ws (s, i)
          else dualLetter (letterOf ws (t, i - (ws.word s).length))
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => TablesContinue f ∧ TablesContinue g
  | .tensor f g => TablesContinue f ∧ TablesContinue g

/-- **Joined letters carry one label and one letter up to the dual of the join**, in a recipe typed by labels and on
words, with tables continuing their letters. -/
theorem labLetter_of_joins : ∀ r : SymPlGH.Record.Direct.Expr, r.LabelTyped lab ws listOne tsrc → r.Typed ws →
    TablesContinue ws listOne tsrc r → ∀ x y φ, Joins ws listOne tsrc r x y φ →
      labOf lab x = LabelSeg.flip φ (labOf lab y) ∧ letterOf ws x = letterFlip φ (letterOf ws y)
  | .coupon l s t, hL, _, hC, x, y, φ, hJ => by
      obtain ⟨hl, j, i, hj, hi, hsrc, rfl, hcase⟩ := hJ
      obtain ⟨hs, ht, hT⟩ := hL
      have hlab := hT hl j (by rw [ht]; exact hj) i (by rw [hs, ht]; exact hsrc)
      have hlet := hC hl j hj i hi hsrc
      rw [hs] at hlab
      have hjt : j < (lab t).length := by rw [ht]; exact hj
      rw [List.getElem?_eq_getElem hjt] at hlab
      by_cases hin : i < (ws.word s).length
      · simp only [hin, ↓reduceIte] at hcase hlab hlet
        obtain ⟨rfl, rfl⟩ := hcase
        refine ⟨?_, by simpa [letterFlip] using hlet⟩
        have his : i < (lab s).length := by rw [hs]; exact hin
        rw [List.getElem?_eq_getElem his, Option.some.injEq] at hlab
        simp [labOf, LabelSeg.flip, List.getElem?_eq_getElem hjt, List.getElem?_eq_getElem his, hlab]
      · simp only [hin, ↓reduceIte] at hcase hlab hlet
        obtain ⟨rfl, rfl⟩ := hcase
        refine ⟨?_, by simpa [letterFlip] using hlet⟩
        cases hz : (lab t)[i - (ws.word s).length]? with
        | none => rw [hz] at hlab; simp at hlab
        | some z =>
            rw [hz, Option.map_some, Option.some.injEq] at hlab
            simp only [labOf, LabelSeg.flip, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt,
              hz, Option.getD_some, hlab]
  | .identity _, _, _, _, _, _, _, hJ => (hJ : False).elim
  | .cup _, _, _, _, _, _, _, hJ => (hJ : False).elim
  | .cap _, _, _, _, _, _, _, hJ => (hJ : False).elim
  | .comp f g, hL, hT, hC, x, y, φ, hJ => by
      rcases hJ with hJ | hJ | ⟨k, a, b, hx, hy, rfl⟩
      · exact labLetter_of_joins f hL.1 hT.1 hC.1 x y φ hJ
      · exact labLetter_of_joins g hL.2.1 hT.2.1 hC.2 x y φ hJ
      · have hlab := hL.2.2
        rw [lblTgt_eq ws listOne tsrc lab f hL.1, lblSrc_eq ws listOne tsrc lab g hL.2.1] at hlab
        have hlet := hT.2.2
        rw [tgt_eq ws f, src_eq ws g] at hlet
        have h1 := congrArg (fun L => L[k]?) hlab
        have h2 := congrArg (fun L => L[k]?) hlet
        simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq] at h1 h2
        refine ⟨?_, ?_⟩
        · rw [← LabelSeg.flip_flip, ← h1, LabelSeg.flip_flip]
          cases a <;> simp [LabelSeg.flip]
        · rw [← letterFlip_letterFlip, ← h2, letterFlip_letterFlip]
          cases a <;> simp [letterFlip]
  | .tensor f g, hL, hT, hC, x, y, φ, hJ => by
      rcases hJ with hJ | hJ
      · exact labLetter_of_joins f hL.1 hT.1 hC.1 x y φ hJ
      · exact labLetter_of_joins g hL.2 hT.2 hC.2 x y φ hJ

/-- **The letters of one strand carry one label and one letter up to one dual**, in a recipe typed by labels and on
words, with tables continuing their letters. -/
theorem labLetter_of_linked {r : SymPlGH.Record.Direct.Expr} (hL : r.LabelTyped lab ws listOne tsrc)
    (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r) {x y : ℕ × ℕ} (h : Linked ws listOne tsrc r x y) :
    ∃ φ, labOf lab x = LabelSeg.flip φ (labOf lab y) ∧ letterOf ws x = letterFlip φ (letterOf ws y) := by
  induction h with
  | rel x y hxy =>
      obtain ⟨φ, hJ⟩ := hxy
      exact ⟨φ, labLetter_of_joins ws listOne tsrc lab r hL hT hC x y φ hJ⟩
  | refl x => exact ⟨false, by simp [LabelSeg.flip], by simp [letterFlip]⟩
  | symm x y _ ih =>
      obtain ⟨φ, h1, h2⟩ := ih
      refine ⟨φ, ?_, ?_⟩
      · rw [h1, LabelSeg.flip_flip]
        cases φ <;> simp [LabelSeg.flip]
      · rw [h2, letterFlip_letterFlip]
        cases φ <;> simp [letterFlip]
  | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, h1, h1'⟩ := ih₁
      obtain ⟨φ₂, h2, h2'⟩ := ih₂
      exact ⟨φ₁ != φ₂, by rw [h1, h2, LabelSeg.flip_flip], by rw [h1', h2', letterFlip_letterFlip]⟩

end Expr

end SymPlGH.Record.Direct
