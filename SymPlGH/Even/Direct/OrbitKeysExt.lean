module

public import SymPlGH.Even.Direct.Cut.CutTargetProgram
public import SymPlGH.Even.Direct.CircleCutsFirsts
public import SymPlGH.Even.Direct.WordProgramNodes
public import SymPlGH.Even.Direct.RecipeAnchorsCongr

/-!
# An owner recipe with its target bent back

Lemma 14.34 (an owner recipe has empty source and target equal to the
concatenation of its ordered port words; the start of a strand is read at its first port). The word of the target of a
recipe is written by a chain of word nodes over the words of the target (`tgtProg`, `word_tgtProg`), three times
(`extWords`). The recipe with its target bent back (`extRecipe`) composes the recipe beside a cup on the target word
with an identity and a cap on it: the place `k` of the target is joined through the letter `k` of the cap to the letter
`k` of the cup, whose other end goes through the letter `k` of the identity to the target of the extended recipe. The
letters of the cup come first among the letters of the extended recipe, so a strand meeting a port has its least
letter at its first port place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CutGraph (tgtBlocks tgtPos_eq_blocks)

/-! ## The words of the target -/

/-- The word of a word of the target: the word, or its genuine dual. -/
def blockWord (ws : WordProgram) (b : ℕ × Bool) : Word :=
  if b.2 then WordNode.dualWord (ws.word b.1) else ws.word b.1

/-- **The target of a recipe is the concatenation of the words of its target.** -/
theorem tgt_eq_blocks (ws : WordProgram) : ∀ r : SymPlGH.Record.Direct.Expr,
    r.tgt ws = (tgtBlocks r).flatMap (blockWord ws)
  | .coupon _ _ t => by simp [Expr.tgt, tgtBlocks, blockWord]
  | .identity w => by simp [Expr.tgt, tgtBlocks, blockWord]
  | .cup w => by simp [Expr.tgt, tgtBlocks, blockWord]
  | .cap _ => rfl
  | .comp _ g => by simp only [Expr.tgt, tgtBlocks, tgt_eq_blocks ws g]
  | .tensor f g => by
      simp only [Expr.tgt, tgtBlocks, tgt_eq_blocks ws f, tgt_eq_blocks ws g, List.flatMap_append]

/-- The words of the target lie at addresses of the recipe. -/
theorem mem_addresses_of_tgtBlocks : ∀ (r : SymPlGH.Record.Direct.Expr) {b : ℕ × Bool}, b ∈ tgtBlocks r →
    b.1 ∈ r.addresses
  | .coupon _ _ t, b, h => by simp [tgtBlocks] at h; subst h; simp [Expr.addresses]
  | .identity w, b, h => by simp [tgtBlocks] at h; subst h; simp [Expr.addresses]
  | .cup w, b, h => by
      simp only [tgtBlocks, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> simp [Expr.addresses]
  | .cap _, _, h => by simp [tgtBlocks] at h
  | .comp f g, b, h => List.mem_append_right _ (mem_addresses_of_tgtBlocks g h)
  | .tensor f g, b, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (mem_addresses_of_tgtBlocks f h)
      · exact List.mem_append_right _ (mem_addresses_of_tgtBlocks g h)

/-- **The word nodes of the words of the target** after the address `base` of an empty node: for every word of the
target its dual, and the concatenation so far. -/
def tgtNodes (base : ℕ) (bl : List (ℕ × Bool)) : WordProgram :=
  (bl.mapIdx fun i b =>
    [WordNode.dual b.1, WordNode.cat (base + 2 * i) (if b.2 then base + 1 + 2 * i else b.1)]).flatten

/-- The target nodes of a block list with one more block end with the nodes of that block. -/
theorem tgtNodes_concat (base : ℕ) (bl : List (ℕ × Bool)) (b : ℕ × Bool) :
    tgtNodes base (bl ++ [b]) = tgtNodes base bl ++
      [WordNode.dual b.1, WordNode.cat (base + 2 * bl.length) (if b.2 then base + 1 + 2 * bl.length else b.1)] := by
  simp [tgtNodes, List.mapIdx_append, List.flatten_append]

/-- There are two target nodes per block. -/
theorem length_tgtNodes (base : ℕ) (bl : List (ℕ × Bool)) : (tgtNodes base bl).length = 2 * bl.length := by
  induction bl using List.reverseRecOn with
  | nil => rfl
  | append_singleton bl b ih =>
      rw [tgtNodes_concat, List.length_append, ih]
      simp
      omega

/-- **The word program with the words of the target written after it**, from an empty node. -/
def tgtProg (ws : WordProgram) (bl : List (ℕ × Bool)) : WordProgram := ws ++ WordNode.empty :: tgtNodes ws.length bl

/-- The target program adds one node plus two per block. -/
theorem length_tgtProg (ws : WordProgram) (bl : List (ℕ × Bool)) :
    (tgtProg ws bl).length = ws.length + 1 + 2 * bl.length := by
  simp [tgtProg, length_tgtNodes]
  omega

/-- **The chain of the words of the target**: its last node has the concatenation of the words, and the earlier
addresses keep their words. -/
theorem word_tgtProg (ws : WordProgram) (bl : List (ℕ × Bool)) (hbl : ∀ b ∈ bl, b.1 < ws.length) :
    (tgtProg ws bl).word (ws.length + 2 * bl.length) = bl.flatMap (blockWord ws) := by
  induction bl using List.reverseRecOn with
  | nil =>
      simp only [tgtProg, tgtNodes, List.mapIdx_nil, List.flatten_nil, List.length_nil, Nat.mul_zero, Nat.add_zero,
        List.flatMap_nil]
      exact WordProgram.word_snoc_empty ws
  | append_singleton bl b ih =>
      have ih' := ih fun c hc => hbl c (List.mem_append_left _ hc)
      have hb := hbl b (List.mem_append_right _ (List.mem_singleton_self _))
      have hP : tgtProg ws (bl ++ [b]) = (tgtProg ws bl ++ [WordNode.dual b.1]) ++
          [WordNode.cat (ws.length + 2 * bl.length) (if b.2 then ws.length + 1 + 2 * bl.length else b.1)] := by
        simp [tgtProg, tgtNodes_concat]
      have hlen : (tgtProg ws bl ++ [WordNode.dual b.1]).length = ws.length + 2 * (bl ++ [b]).length := by
        rw [List.length_append, length_tgtProg]
        simp
        omega
      have hlen0 : (tgtProg ws bl).length = ws.length + 1 + 2 * bl.length := length_tgtProg ws bl
      rw [hP, ← hlen, WordProgram.word_snoc']
      simp only [WordNode.read, List.flatMap_append, List.flatMap_singleton]
      rw [WordProgram.word_append _ _ (by rw [hlen0]; omega), ih']
      congr 1
      unfold blockWord
      cases hb2 : b.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [WordProgram.word_append _ _ (by rw [hlen0]; omega), tgtProg, List.append_cons,
          WordProgram.word_append _ _ (by simp; omega), WordProgram.word_append _ _ hb]
      · simp only [↓reduceIte]
        rw [show ws.length + 1 + 2 * bl.length = (tgtProg ws bl).length by rw [hlen0], WordProgram.word_snoc']
        simp only [WordNode.read]
        rw [tgtProg, List.append_cons, WordProgram.word_append _ _ (by simp; omega), WordProgram.word_append _ _ hb]

/-- The chain keeps the words of the earlier addresses. -/
theorem word_tgtProg_old (ws : WordProgram) (bl : List (ℕ × Bool)) {i : ℕ} (hi : i < ws.length) :
    (tgtProg ws bl).word i = ws.word i :=
  WordProgram.word_append _ _ hi

/-! ## The extended recipe -/

/-- **The address of the target word** in the extended word program (the cup); the identity and the cap read the next
two addresses. -/
def tgtAddr (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : ℕ := ws.length + 2 * (tgtBlocks r).length

/-- **The word program with the target of a recipe three times**: the chain of its words, then two copies. -/
def extWords (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : WordProgram :=
  tgtProg ws (tgtBlocks r) ++ [WordNode.cat (tgtAddr ws r) ws.length, WordNode.cat (tgtAddr ws r) ws.length]

/-- **The recipe with its target bent back**: the recipe beside a cup on its target word, composed with an identity
and a cap on that word. -/
def extRecipe (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : SymPlGH.Record.Direct.Expr :=
  .comp (.tensor (.cup (tgtAddr ws r)) r) (.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2)))

/-- The addresses of the extended recipe are the target address, the old addresses and two new ones. -/
theorem addresses_extRecipe (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) :
    (extRecipe ws r).addresses = [tgtAddr ws r] ++ r.addresses ++ [tgtAddr ws r + 1, tgtAddr ws r + 2] := by
  simp [extRecipe, Expr.addresses]

/-! ## The words of the extended program -/

/-- The addresses of a recipe lie in a word program. -/
def AddrsIn (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : Prop := ∀ a ∈ r.addresses, a < ws.length

variable {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr}

/-- The target address lies inside the target program. -/
theorem tgtAddr_lt (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) :
    tgtAddr ws r < (tgtProg ws (tgtBlocks r)).length := by
  rw [length_tgtProg, tgtAddr]
  omega

/-- The extended program keeps the words at the addresses of the recipe. -/
theorem wordsAgree_extWords (h : AddrsIn ws r) : Expr.WordsAgree ws (extWords ws r) r := by
  intro a ha
  have h1 : a < (tgtProg ws (tgtBlocks r)).length := by rw [length_tgtProg]; have := h a ha; omega
  rw [extWords, WordProgram.word_append _ _ h1, word_tgtProg_old _ _ (h a ha)]

/-- The appended address of the target program spells the empty word. -/
theorem word_tgtProg_empty (ws : WordProgram) (bl : List (ℕ × Bool)) : (tgtProg ws bl).word ws.length = [] := by
  rw [tgtProg, List.append_cons, WordProgram.word_append _ _ (by simp)]
  exact WordProgram.word_snoc_empty ws

/-- **The target word**: the word at the address of the cup is the target of the recipe. -/
theorem word_extWords_tgt (h : AddrsIn ws r) : (extWords ws r).word (tgtAddr ws r) = r.tgt ws := by
  rw [extWords, WordProgram.word_append _ _ (tgtAddr_lt ws r), tgtAddr,
    word_tgtProg ws (tgtBlocks r) fun b hb => h b.1 (mem_addresses_of_tgtBlocks r hb), tgt_eq_blocks]

/-- The words at the addresses of the identity and of the cap are the target of the recipe too. -/
theorem word_extWords_copies (h : AddrsIn ws r) :
    (extWords ws r).word (tgtAddr ws r + 1) = r.tgt ws ∧ (extWords ws r).word (tgtAddr ws r + 2) = r.tgt ws := by
  have hl : (tgtProg ws (tgtBlocks r)).length = tgtAddr ws r + 1 := by rw [length_tgtProg, tgtAddr]; omega
  have hT := word_tgtProg ws (tgtBlocks r) fun b hb => h b.1 (mem_addresses_of_tgtBlocks r hb)
  have hE := word_tgtProg_empty ws (tgtBlocks r)
  have hlt0 : ws.length < (tgtProg ws (tgtBlocks r)).length := by rw [hl, tgtAddr]; omega
  have hlt1 : tgtAddr ws r < (tgtProg ws (tgtBlocks r)).length := by rw [hl]; omega
  have read1 : (tgtProg ws (tgtBlocks r) ++ [WordNode.cat (tgtAddr ws r) ws.length]).word (tgtAddr ws r + 1) =
      r.tgt ws := by
    rw [← hl, WordProgram.word_snoc']
    simp only [WordNode.read]
    rw [hE, List.append_nil, tgtAddr, hT, ← tgt_eq_blocks]
  refine ⟨?_, ?_⟩
  · rw [extWords, ← List.singleton_append, ← List.append_assoc, WordProgram.word_append _ _ (by simp; omega), read1]
  · have hl2 : (tgtProg ws (tgtBlocks r) ++ [WordNode.cat (tgtAddr ws r) ws.length]).length = tgtAddr ws r + 2 := by
      simp [hl]
    rw [extWords, ← List.singleton_append, ← List.append_assoc, ← hl2, WordProgram.word_snoc']
    simp only [WordNode.read]
    rw [WordProgram.word_append _ _ (by omega), WordProgram.word_append _ _ hlt0, hE, List.append_nil, tgtAddr, hT,
      ← tgt_eq_blocks]

/-! ## The typing of the extended recipe -/

/-- **The extended recipe is typed on words**: the target of the recipe beside the cup is the source of the identity
beside the cap. -/
theorem typed_extRecipe (h : AddrsIn ws r) (hT : r.Typed ws) : (extRecipe ws r).Typed (extWords ws r) := by
  have hA := wordsAgree_extWords h
  obtain ⟨h1, h2⟩ := word_extWords_copies h
  refine ⟨⟨trivial, (Expr.typed_congr r hA).mpr hT⟩, ⟨trivial, trivial⟩, ?_⟩
  simp only [Expr.tgt, Expr.src, word_extWords_tgt h, h1, h2, (Expr.src_tgt_congr r hA).2, List.append_assoc]

/-- The labelled segments of the target and of the source read the labelling at the addresses only. -/
theorem lbl_congr {lab lab' : ℕ → List LabelSeg} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ a ∈ r.addresses, lab' a = lab a) →
      r.lblSrc lab' = r.lblSrc lab ∧ r.lblTgt lab' = r.lblTgt lab
  | .coupon _ s t, h => ⟨h s (by simp [Expr.addresses]), h t (by simp [Expr.addresses])⟩
  | .identity w, h => ⟨h w (by simp [Expr.addresses]), h w (by simp [Expr.addresses])⟩
  | .cup w, h => ⟨rfl, by simp only [Expr.lblTgt, h w (by simp [Expr.addresses])]⟩
  | .cap w, h => ⟨by simp only [Expr.lblSrc, h w (by simp [Expr.addresses])], rfl⟩
  | .comp f g, h => ⟨(lbl_congr f fun a ha => h a (List.mem_append_left _ ha)).1,
      (lbl_congr g fun a ha => h a (List.mem_append_right _ ha)).2⟩
  | .tensor f g, h => by
      have hf := lbl_congr f fun a ha => h a (List.mem_append_left _ ha)
      have hg := lbl_congr g fun a ha => h a (List.mem_append_right _ ha)
      exact ⟨by simp only [Expr.lblSrc, hf.1, hg.1], by simp only [Expr.lblTgt, hf.2, hg.2]⟩

/-- **A labelling typing a recipe types it in a program agreeing at its addresses**, read at its addresses only. -/
theorem labelTyped_congr {lab lab' : ℕ → List LabelSeg} {ws ws' : WordProgram} {listOne : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ a ∈ r.addresses, lab' a = lab a) → Expr.WordsAgree ws ws' r →
      (r.LabelTyped lab' ws' listOne tsrc ↔ r.LabelTyped lab ws listOne tsrc)
  | .coupon l s t, h, hA => by
      simp only [Expr.LabelTyped, h s (by simp [Expr.addresses]), h t (by simp [Expr.addresses]),
        hA s (by simp [Expr.addresses]), hA t (by simp [Expr.addresses])]
  | .identity w, h, hA => by
      simp only [Expr.LabelTyped, h w (by simp [Expr.addresses]), hA w (by simp [Expr.addresses])]
  | .cup w, h, hA => by simp only [Expr.LabelTyped, h w (by simp [Expr.addresses]), hA w (by simp [Expr.addresses])]
  | .cap w, h, hA => by simp only [Expr.LabelTyped, h w (by simp [Expr.addresses]), hA w (by simp [Expr.addresses])]
  | .comp f g, h, hA => by
      have hf := fun a ha => h a (List.mem_append_left (g.addresses) ha)
      have hg := fun a ha => h a (List.mem_append_right (f.addresses) ha)
      simp only [Expr.LabelTyped, labelTyped_congr f hf hA.left, labelTyped_congr g hg hA.right,
        (lbl_congr f hf).2, (lbl_congr g hg).1]
  | .tensor f g, h, hA => by
      have hf := fun a ha => h a (List.mem_append_left (g.addresses) ha)
      have hg := fun a ha => h a (List.mem_append_right (f.addresses) ha)
      simp only [Expr.LabelTyped, labelTyped_congr f hf hA.left', labelTyped_congr g hg hA.right']

/-- **The labelling of the extended recipe**: the labelled segments of the target of the recipe on the cup, the
identity and the cap, the given labelling elsewhere. -/
def extLab (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (lab : ℕ → List LabelSeg) : ℕ → List LabelSeg :=
  fun a => if a = tgtAddr ws r ∨ a = tgtAddr ws r + 1 ∨ a = tgtAddr ws r + 2 then r.lblTgt lab else lab a

/-- The extended labelling agrees with the labelling at old addresses. -/
theorem extLab_of_lt {lab : ℕ → List LabelSeg} {a : ℕ} (ha : a < ws.length) : extLab ws r lab a = lab a := by
  have : tgtAddr ws r ≥ ws.length := by unfold tgtAddr; omega
  unfold extLab
  rw [ite_eq_right (by omega)]

/-- The labelled segments of the target have the length of the target. -/
theorem length_lblTgt {lab : ℕ → List LabelSeg} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    (hL : r.LabelTyped lab ws listOne tsrc) : (r.lblTgt lab).length = (r.tgt ws).length := by
  rw [Expr.lblTgt_eq ws listOne tsrc lab r hL, Expr.tgt_eq ws r, List.length_map, List.length_map]

/-- **The extended recipe is typed by the extended labelling.** -/
theorem labelTyped_extRecipe {lab : ℕ → List LabelSeg} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    (h : AddrsIn ws r) (hL : r.LabelTyped lab ws listOne tsrc) :
    (extRecipe ws r).LabelTyped (extLab ws r lab) (extWords ws r) listOne tsrc := by
  have hA := wordsAgree_extWords h
  obtain ⟨h1, h2⟩ := word_extWords_copies h
  have hlab : ∀ a ∈ r.addresses, extLab ws r lab a = lab a := fun a ha => extLab_of_lt (h a ha)
  have e0 : extLab ws r lab (tgtAddr ws r) = r.lblTgt lab := by simp [extLab]
  have e1 : extLab ws r lab (tgtAddr ws r + 1) = r.lblTgt lab := by simp [extLab]
  have e2 : extLab ws r lab (tgtAddr ws r + 2) = r.lblTgt lab := by simp [extLab]
  have hlen := length_lblTgt hL
  refine ⟨⟨?_, (labelTyped_congr r hlab hA).mpr hL⟩, ⟨?_, ?_⟩, ?_⟩
  · show (extLab ws r lab (tgtAddr ws r)).length = ((extWords ws r).word (tgtAddr ws r)).length
    rw [e0, word_extWords_tgt h, hlen]
  · show (extLab ws r lab (tgtAddr ws r + 1)).length = ((extWords ws r).word (tgtAddr ws r + 1)).length
    rw [e1, h1, hlen]
  · show (extLab ws r lab (tgtAddr ws r + 2)).length = ((extWords ws r).word (tgtAddr ws r + 2)).length
    rw [e2, h2, hlen]
  · simp only [Expr.lblTgt, Expr.lblSrc, e0, e1, e2, (lbl_congr r hlab).2, List.append_assoc]

/-- **The extended recipe is typed for its circles.** -/
theorem circleTyped_extRecipe {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (h : AddrsIn ws r)
    (hr : r.CircleTyped ws listOne tsrc) : (extRecipe ws r).CircleTyped (extWords ws r) listOne tsrc := by
  have hA := wordsAgree_extWords h
  obtain ⟨lab, hL⟩ := hr.labels
  have hge : ∀ a ∈ r.addresses, a < tgtAddr ws r := fun a ha => by have := h a ha; unfold tgtAddr; omega
  refine ⟨?_, ?_, ⟨extLab ws r lab, labelTyped_extRecipe h hL⟩, typed_extRecipe h hr.typed, ?_⟩
  · rw [addresses_extRecipe, List.singleton_append, List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨fun hm => ?_, hr.nodup, by simp, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact absurd (hge _ hm) (lt_irrefl _)
      · simp at hm
    · have := hge a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      omega
  · exact ⟨⟨trivial, (Expr.tablesOnce_congr r hA).mpr hr.once⟩, ⟨trivial, trivial⟩⟩
  · exact ⟨⟨trivial, (Expr.tablesContinue_congr r hA).mpr hr.tables⟩, ⟨trivial, trivial⟩⟩

/-! ## The strands of the extended recipe -/

section Strands

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The joins of a recipe read only the words at its addresses.** -/
theorem joins_congr {ws ws' : WordProgram} : ∀ r : SymPlGH.Record.Direct.Expr, Expr.WordsAgree ws ws' r →
    ∀ x y φ, Expr.Joins ws' listOne tsrc r x y φ ↔ Expr.Joins ws listOne tsrc r x y φ
  | .coupon l s t, h, x, y, φ => by
      simp only [Expr.Joins, h s (by simp [Expr.addresses]), h t (by simp [Expr.addresses])]
  | .identity _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _ => Iff.rfl
  | .comp f g, h, x, y, φ => by
      simp only [Expr.Joins, joins_congr f h.left, joins_congr g h.right, Expr.tgtPos_congr f h.left,
        Expr.srcPos_congr g h.right]
  | .tensor f g, h, x, y, φ => by
      simp only [Expr.Joins, joins_congr f h.left', joins_congr g h.right']

/-- **The letter of the recipe of a letter of the extended recipe**: itself, or for a letter of the cup, the identity
or the cap, the letter at its place of the target. -/
def projLetter (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = tgtAddr ws r ∨ x.1 = tgtAddr ws r + 1 ∨ x.1 = tgtAddr ws r + 2 then
    ((r.tgtPos ws).getD x.2 ((0, 0), false)).1 else x

/-- The projection of a letter at an old address is the letter. -/
theorem projLetter_of_lt {x : ℕ × ℕ} (hx : x.1 < ws.length) : projLetter ws r x = x := by
  have : tgtAddr ws r ≥ ws.length := by unfold tgtAddr; omega
  unfold projLetter
  rw [ite_eq_right (by omega)]

/-- The target word has one letter per target position. -/
theorem length_tgt_eq (r : SymPlGH.Record.Direct.Expr) : (r.tgt ws).length = (r.tgtPos ws).length := by
  rw [Expr.tgt_eq ws r, List.length_map]

/-- The letters of the cup, the identity and the cap projected to the letters of the target. -/
theorem map_projLetter_posWord (h : AddrsIn ws r) {a : ℕ}
    (ha : a = tgtAddr ws r ∨ a = tgtAddr ws r + 1 ∨ a = tgtAddr ws r + 2) :
    (Expr.posWord (extWords ws r) a).map (projLetter ws r) = (r.tgtPos ws).map Prod.fst := by
  have hw : (extWords ws r).word a = r.tgt ws := by
    rcases ha with rfl | rfl | rfl
    · exact word_extWords_tgt h
    · exact (word_extWords_copies h).1
    · exact (word_extWords_copies h).2
  refine List.ext_getElem (by simp [Expr.posWord, hw, length_tgt_eq]) fun j h1 h2 => ?_
  simp only [Expr.posWord, List.getElem_map, List.getElem_range]
  unfold projLetter
  rw [ite_eq_left ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2), Option.getD_some]

/-- **The places of the middle word of the extended recipe read one letter of the target**: projected to the letters
of the recipe, the target beside the cup and the source of the identity beside the cap are one list. -/
theorem map_projLetter_middle (h : AddrsIn ws r) :
    ((Expr.tensor (.cup (tgtAddr ws r)) r).tgtPos (extWords ws r)).map (fun xb => projLetter ws r xb.1) =
      ((Expr.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))).srcPos (extWords ws r)).map
        (fun xb => projLetter ws r xb.1) := by
  have hA := wordsAgree_extWords h
  have hC : ((r.tgtPos (extWords ws r)).map fun xb => projLetter ws r xb.1) = (r.tgtPos ws).map Prod.fst := by
    rw [Expr.tgtPos_congr r hA]
    refine List.map_congr_left fun xb hxb => projLetter_of_lt ?_
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (Expr.tgtPos_mem ws r xb hxb)
    rw [((Expr.mem_posWord ws).mp hx).1]
    exact h a ha
  have e0 := map_projLetter_posWord h (Or.inl rfl)
  have e1 := map_projLetter_posWord h (Or.inr (Or.inl rfl))
  have e2 := map_projLetter_posWord h (Or.inr (Or.inr rfl))
  simp only [Expr.tgtPos, Expr.srcPos, List.map_append, List.map_reverse, List.map_map, Function.comp_def]
  rw [hC]
  simp only [e0, e1, e2, List.append_assoc]

/-- **Joined letters of the extended recipe project to letters of one strand of the recipe.** -/
theorem linked_projLetter_of_joins (h : AddrsIn ws r) {x y : ℕ × ℕ} {φ : Bool}
    (hJ : Expr.Joins (extWords ws r) listOne tsrc (extRecipe ws r) x y φ) :
    Expr.Linked ws listOne tsrc r (projLetter ws r x) (projLetter ws r y) := by
  have hA := wordsAgree_extWords h
  rcases hJ with hJ | hJ | ⟨k, a, b, hx, hy, -⟩
  · rcases hJ with hJ | hJ
    · exact (hJ : False).elim
    · have hJ' := (joins_congr r hA x y φ).mp hJ
      obtain ⟨hxm, hym⟩ := Expr.joins_mem ws listOne tsrc r hJ'
      have hxa : x.1 < ws.length := by
        obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hxm
        rw [((Expr.mem_posWord ws).mp hx).1]; exact h c hc
      have hya : y.1 < ws.length := by
        obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hym
        rw [((Expr.mem_posWord ws).mp hy).1]; exact h c hc
      rw [projLetter_of_lt hxa, projLetter_of_lt hya]
      exact Relation.EqvGen.rel _ _ ⟨φ, hJ'⟩
  · rcases hJ with hJ | hJ <;> exact (hJ : False).elim
  · have e := congrArg (fun l => l[k]?) (map_projLetter_middle h)
    simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq] at e
    rw [e]
    exact Relation.EqvGen.refl _

/-- **Letters of one strand of the extended recipe project to letters of one strand of the recipe.** -/
theorem linked_projLetter (h : AddrsIn ws r) {x y : ℕ × ℕ}
    (hl : Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x y) :
    Expr.Linked ws listOne tsrc r (projLetter ws r x) (projLetter ws r y) := by
  induction hl with
  | rel x y hxy =>
      obtain ⟨φ, hJ⟩ := hxy
      exact linked_projLetter_of_joins h hJ
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The strands of the recipe are strands of the extended recipe.** -/
theorem linked_ext_of_linked (h : AddrsIn ws r) {x y : ℕ × ℕ} (hl : Expr.Linked ws listOne tsrc r x y) :
    Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x y := by
  have hA := wordsAgree_extWords h
  induction hl with
  | rel a b hab =>
      obtain ⟨φ, hJ⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨φ, Or.inl (Or.inr ((joins_congr r hA a b φ).mpr hJ))⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The letters of a word of the extended program carrying the target, by index. -/
theorem posWord_extWords (h : AddrsIn ws r) {a : ℕ}
    (ha : a = tgtAddr ws r ∨ a = tgtAddr ws r + 1 ∨ a = tgtAddr ws r + 2) :
    Expr.posWord (extWords ws r) a = (List.range (r.tgtPos ws).length).map fun j => (a, j) := by
  have hw : (extWords ws r).word a = r.tgt ws := by
    rcases ha with rfl | rfl | rfl
    · exact word_extWords_tgt h
    · exact (word_extWords_copies h).1
    · exact (word_extWords_copies h).2
  rw [Expr.posWord, hw, length_tgt_eq]

/-- The places of the target beside the cup, explicitly. -/
theorem tgtPos_middle (h : AddrsIn ws r) :
    (Expr.tensor (.cup (tgtAddr ws r)) r).tgtPos (extWords ws r) =
      (List.range (r.tgtPos ws).length).map (fun j => ((tgtAddr ws r, j), false)) ++
        ((List.range (r.tgtPos ws).length).map (fun j => ((tgtAddr ws r, j), true))).reverse ++ r.tgtPos ws := by
  simp only [Expr.tgtPos, posWord_extWords h (Or.inl rfl), Expr.tgtPos_congr r (wordsAgree_extWords h), List.map_map,
    Function.comp_def]

/-- The places of the source of the identity beside the cap, explicitly. -/
theorem srcPos_middle (h : AddrsIn ws r) :
    (Expr.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))).srcPos (extWords ws r) =
      (List.range (r.tgtPos ws).length).map (fun j => ((tgtAddr ws r + 1, j), false)) ++
        (((List.range (r.tgtPos ws).length).map (fun j => ((tgtAddr ws r + 2, j), true))).reverse ++
          (List.range (r.tgtPos ws).length).map (fun j => ((tgtAddr ws r + 2, j), false))) := by
  simp only [Expr.srcPos, posWord_extWords h (Or.inr (Or.inl rfl)), posWord_extWords h (Or.inr (Or.inr rfl)),
    List.map_map, Function.comp_def]

/-- **A place of the target joins the letter of the cup at that place**, through the letter of the cap. -/
theorem linked_ext_cup (h : AddrsIn ws r) {k : ℕ} (hk : k < (r.tgtPos ws).length) :
    Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) (tgtAddr ws r, k)
      ((r.tgtPos ws).getD k ((0, 0), false)).1 := by
  obtain ⟨L, hL⟩ : ∃ L, (r.tgtPos ws).length = L := ⟨_, rfl⟩
  have hf := tgtPos_middle h
  have hg := srcPos_middle h
  rw [hL] at hf hg hk
  -- the middle place `2L - 1 - k`: the cup and the cap at `k`, both read dualized
  have t1 : ((Expr.tensor (.cup (tgtAddr ws r)) r).tgtPos (extWords ws r))[2 * L - 1 - k]? =
      some ((tgtAddr ws r, k), true) := by
    rw [hf, List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega)]
    simp only [List.length_map, List.length_range, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true,
      true_and]
    omega
  have s1 : ((Expr.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))).srcPos
      (extWords ws r))[2 * L - 1 - k]? = some ((tgtAddr ws r + 2, k), true) := by
    rw [hg, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega)]
    simp only [List.length_map, List.length_range, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true,
      true_and]
    omega
  -- the middle place `2L + k`: the place `k` of the target and the cap at `k`
  have t2 : ((Expr.tensor (.cup (tgtAddr ws r)) r).tgtPos (extWords ws r))[2 * L + k]? = (r.tgtPos ws)[k]? := by
    rw [hf, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range, List.length_reverse]
    congr 1
    omega
  have s2 : ((Expr.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))).srcPos
      (extWords ws r))[2 * L + k]? = some ((tgtAddr ws r + 2, k), false) := by
    rw [hg, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_map, List.getElem?_range (by simp; omega)]
    simp only [List.length_map, List.length_range, List.length_reverse, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, and_true, true_and]
    omega
  obtain ⟨yb, hyb⟩ : ∃ yb, (r.tgtPos ws)[k]? = some yb := ⟨_, List.getElem?_eq_getElem (by rw [hL]; exact hk)⟩
  have hy : ((r.tgtPos ws).getD k ((0, 0), false)).1 = yb.1 := by
    rw [List.getD_eq_getElem?_getD, hyb, Option.getD_some]
  rw [hy]
  have j1 : Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) (tgtAddr ws r, k) (tgtAddr ws r + 2, k) :=
    Relation.EqvGen.rel _ _ ⟨_, Or.inr (Or.inr ⟨_, true, true, t1, s1, rfl⟩)⟩
  have j2 : Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) yb.1 (tgtAddr ws r + 2, k) := by
    rw [hyb] at t2
    exact Relation.EqvGen.rel _ _ ⟨_, Or.inr (Or.inr ⟨_, yb.2, false, t2, s2, rfl⟩)⟩
  exact Relation.EqvGen.trans _ _ _ j1 (Relation.EqvGen.symm _ _ j2)

end Strands

end SymPlGH.Record.Direct.OrbitKeys
