module

public import SymPlGH.Even.Direct.DerivedExprTables
public import SymPlGH.Even.Direct.Cut.CutShape
public import SymPlGH.Even.Direct.DerivedWords

/-!
# The reads of the decorated replay from the drawing

Lemma 14.37 (a node reads finitely many stored words, at their addresses). Every word the
expressions of the decorated replay read is a word of the drawing, read
without writing the copies: at the wrapper of a ribbon its word (`win_wrapper`, when the replay of the starts reproduces
the ribbons), at the copy of a recipe word the word (`win_root`), at the leg of the copy the word of the leg
(`win_leg`), along the spine of the copy the words of the pieces (`spinePieces_derived`, `win_spine`), at the letter
piece of a strand start the letter of the drawing (`word_startLetter`) and at the letter piece of a cut the letter of
the recipe word (`word_capLetter`). The nodes at the copies are their root nodes (`getD_derived_root`), and the ends
of the letter pieces of the starts are those over the replay of the starts with its wrappers (`readEnd_startLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.TrackW

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (WInfo winfo tableAddr windowsOf windowsOf_getD)
open SymPlGH.Record.Direct.DecoProgram (ShapeRel)
open PlanarCounting.Statement (ExactFieldPresentation)

variable (dd : MacroState → RecipeDatum) (b : ℕ) (p : MacroState)

/-- The window of the drawing at an address. -/
abbrev wwin (j : ℕ) : WInfo := (windowsOf b p.1.1).getD j (winfo b [])

/-- The word window at `j` is the window information of the word at `j`. -/
theorem wwin_eq (j : ℕ) : wwin b p j = winfo b (p.1.1.word j) := windowsOf_getD b p.1.1 j

/-- The derived words are the erased compressed decorated program. -/
theorem derivedWords_eq : derivedWords dd p = eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p) := rfl

/-- **The window at the wrapper of a ribbon is the window of the drawing at the ribbon.** -/
theorem win_wrapper (hist : p.StartsHistory) {e : ℕ} (he : e ∈ p.1.ribbonNames) :
    winfo b ((derivedWords dd p).word (wrapperAddr p e)) = wwin b p (p.1.address e) := by
  rw [wwin_eq, ← macroWord_eq_address, ← words_wrapperAddr dd hist he]

/-- **The window at the copy of a recipe word is the window of the drawing at the word.** -/
theorem win_root {w : ℕ} (hw : w ∈ recipeAddrs p) :
    winfo b ((derivedWords dd p).word (derivedRa dd p w)) = wwin b p w := by
  rw [wwin_eq, words_derivedRa dd p hw]

/-- **The window at the leg of the copy of a recipe word is the window of the drawing at the leg.** -/
theorem win_leg {t c r : ℕ} (ht : t ∈ recipeAddrs p) (hn : p.1.1.getD t .empty = .cat c r) (hr : r < t) :
    winfo b ((derivedWords dd p).word (derivedRa dd p t - 1)) = wwin b p r := by
  obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
  rw [wwin_eq, derivedWords_eq, (hc.cat_right hn hr).copy_rel.word]

/-- **The node at the copy of a recipe word is the root node of the copy.** -/
theorem getD_derived_root {t : ℕ} (ht : t ∈ recipeAddrs p) :
    (derivedWords dd p).getD (derivedRa dd p t) .empty = copyRootNode p.1.1 t (derivedRa dd p t) := by
  obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
  rw [derivedWords_eq]
  exact hc.getD

/-- The pieces of the spine of a word of the drawing, none off the program. -/
def origSpine (ws : WordProgram) (t : ℕ) : List ℕ := if t < ws.length then spinePieces ws t else []

/-- The original spine is the concatenation spine for any larger fuel. -/
theorem origSpine_eq (ws : WordProgram) (t F : ℕ) (hF : t < F) : origSpine ws t = catSpine ws F t := by
  unfold origSpine
  split_ifs with ht
  · unfold spinePieces
    exact catSpine_fuel ws t _ _ ht hF
  · obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    simp only [catSpine]
    rw [List.getD_eq_default _ _ (by omega)]

/-- **The pieces of the spine of the copy of a recipe word**: the prefix sums of the sizes of the trees of the pieces
of the spine of the word, from the first address of the copy. -/
def copySpineT (t : ℕ) : List ℕ :=
  (origSpine p.1.1 t).mapIdx fun i _ =>
    (derivedRa dd p t + 1 - treeSize p.1.1 t) + (((origSpine p.1.1 t).take (i + 1)).map (treeSize p.1.1)).sum - 1

/-- **The spine of the copy of a recipe word** is read off the spine of the word and the sizes of the trees. -/
theorem spinePieces_derived {t : ℕ} (ht : t ∈ recipeAddrs p) :
    spinePieces (derivedWords dd p) (derivedRa dd p t) = copySpineT dd p t := by
  obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
  have hroot := hc.root
  have hlen : (derivedWords dd p).length = (compressDeco (derivedProg dd) wrapperAddr p).length := by
    rw [derivedWords_eq, eraseDecorated, List.length_mapIdx]
  unfold spinePieces
  rw [catSpine_fuel (derivedWords dd p) _ _ ((derivedWords dd p).length + t + 1) (by omega) (by omega),
    derivedWords_eq, catSpine_copy _ hc, ← origSpine_eq p.1.1 t _ (by omega)]
  unfold copySpineT
  have hs : start = derivedRa dd p t + 1 - treeSize p.1.1 t := by omega
  rw [hs]

/-- **The windows along the spine of the copy of a recipe word are those of the drawing along the spine.** -/
theorem win_spine {t : ℕ} (ht : t ∈ recipeAddrs p) :
    List.Forall₂ (fun j a => winfo b ((derivedWords dd p).word a) = wwin b p j) (origSpine p.1.1 t)
      (copySpineT dd p t) := by
  rw [← spinePieces_derived dd p ht]
  by_cases htl : t < p.1.1.length
  · obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
    have hlt : derivedRa dd p t < (derivedWords dd p).length := by
      rw [derivedWords_eq, eraseDecorated, List.length_mapIdx]
      exact hc.root.2
    have hrel := spinePieces_copyRel (hc.copy_rel) htl (by rw [← derivedWords_eq]; exact hlt)
    unfold origSpine
    rw [ite_eq_left htl]
    exact hrel.imp fun j a h => by rw [wwin_eq, derivedWords_eq, h.word]
  · have h0 : origSpine p.1.1 t = [] := by unfold origSpine; rw [ite_eq_right htl]
    rw [h0, spinePieces_derived dd p ht]
    unfold copySpineT
    rw [h0]
    exact List.Forall₂.nil

/-- The letter piece of a cut reads the letter of the word at the cut. -/
theorem erase_word_letter {ps qs : DecoProgram} {addr : ℕ → ℕ} {s : StrandStart} {t : ℕ × ℕ × ℕ}
    (h : CutPieces ps qs addr s t) :
    (eraseDecorated qs).word t.2.1 = (((eraseDecorated ps).word (addr s.1)).take (s.2 + 1)).drop s.2 := by
  rw [← word_eraseDecorated, ← word_eraseDecorated, h.2.2.2.2.1, List.map_drop, List.map_take]

/-- Erasing an extension keeps the words at old addresses. -/
theorem erase_word_ext {ps qs : DecoProgram} (h : ∃ extra, qs = ps ++ extra) {i : ℕ} (hi : i < ps.length) :
    (eraseDecorated qs).word i = (eraseDecorated ps).word i := by
  obtain ⟨extra, rfl⟩ := h
  rw [← word_eraseDecorated, ← word_eraseDecorated, DecoProgram.word_append _ _ hi]

/-- Two pointwise relations on a common list combine into one on the zips. -/
theorem forall₂_zip_of {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop} {S : α × β → α × γ → Prop}
    {l : List α} {l₁ : List β} {l₂ : List γ} (h1 : List.Forall₂ P l l₁) (h2 : List.Forall₂ Q l l₂)
    (h : ∀ s x y, s ∈ l → P s x → Q s y → S (s, x) (s, y)) : List.Forall₂ S (l.zip l₁) (l.zip l₂) := by
  induction h1 generalizing l₂ with
  | nil => cases h2; exact .nil
  | @cons s x l l₁ hp _ ih =>
      cases h2 with
      | cons hq hq' =>
          exact .cons (h s _ _ List.mem_cons_self hp hq)
            (ih hq' fun s' x' y' hs' => h s' x' y' (List.mem_cons_of_mem _ hs'))

/-- The appended empty node spells the empty word. -/
theorem word_empty_append_last (ps : DecoProgram) : DecoProgram.word (ps ++ [DecoNode.empty]) ps.length = [] := by
  rw [DecoProgram.word_push]
  rfl

/-- **The letter piece of a strand start reads the letter of the drawing** at the start, when the replay of the starts
reproduces the ribbons. -/
theorem word_startLetter (hist : p.StartsHistory) :
    List.Forall₂ (fun x y => (derivedWords dd p).word x.2.2.1 =
        (compressWords (fun q => drawingProg q) drawingAddr p).word y.2.2.1)
      (startPieces (derivedProg dd) wrapperAddr p) (startPieces (fun q => drawingProg q) drawingAddr p) := by
  have hD := (cutStarts_spec (derivedProg dd p).length (wrapperAddr p) (labelStarts p)
    (derivedProg dd p ++ [DecoNode.empty]) (by simp) (word_empty_append_last _) fun s _ => by
      have := wrapperAddr_lt_derivedProg dd p s.1
      simp only [List.length_append, List.length_singleton]
      omega)
  have hR := (cutStarts_spec (drawingProg p).length (drawingAddr p) (labelStarts p)
    (drawingProg p ++ [DecoNode.empty]) (by simp) (word_empty_append_last _) fun s _ => by
      have := (drawingProg_spec p s.1).1
      simp only [List.length_append, List.length_singleton]
      omega)
  unfold startPieces
  refine forall₂_zip_of hD.2 hR.2 fun s x y hs hx hy => ?_
  show (eraseDecorated (cutStarts (derivedProg dd p).length (wrapperAddr p) (derivedProg dd p ++ [DecoNode.empty])
      (labelStarts p)).1).word x.2.1 = (eraseDecorated (cutStarts (drawingProg p).length (drawingAddr p)
      (drawingProg p ++ [DecoNode.empty]) (labelStarts p)).1).word y.2.1
  rw [erase_word_letter hx, erase_word_letter hy]
  have he : s.1 ∈ p.1.ribbonNames := (mem_drawingPositions_iff.mp (labelStarts_mem hs)).1
  have h1 : (eraseDecorated (derivedProg dd p ++ [DecoNode.empty])).word (wrapperAddr p s.1) = macroWord p.1 s.1 := by
    have hcw : (compressWords (derivedProg dd) wrapperAddr p).word (wrapperAddr p s.1) =
        (eraseDecorated (derivedProg dd p ++ [DecoNode.empty])).word (wrapperAddr p s.1) := by
      unfold compressWords compressDeco
      exact erase_word_ext (DecoProgram.cutStarts_ge _ _ _ _).1 (by
        have := wrapperAddr_lt_derivedProg dd p s.1
        simp only [List.length_append, List.length_singleton]
        omega)
    rw [← hcw, words_wrapperAddr dd hist he]
  have h2 : (eraseDecorated (drawingProg p ++ [DecoNode.empty])).word (drawingAddr p s.1) = macroWord p.1 s.1 := by
    rw [erase_word_ext ⟨_, rfl⟩ (drawingProg_spec p s.1).1, (drawingProg_spec p s.1).2]
  rw [h1, h2]

/-- Two pointwise relations on a common list combine into one between their right lists. -/
theorem forall₂_of_two {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop}
    {l : List α} {l₁ : List β} {l₂ : List γ} (h1 : List.Forall₂ P l l₁) (h2 : List.Forall₂ Q l l₂)
    (h : ∀ s x y, s ∈ l → P s x → Q s y → S x y) : List.Forall₂ S l₁ l₂ := by
  induction h1 generalizing l₂ with
  | nil => cases h2; exact .nil
  | @cons s x l l₁ hp _ ih =>
      cases h2 with
      | cons hq hq' =>
          exact .cons (h s _ _ List.mem_cons_self hp hq)
            (ih hq' fun s' x' y' hs' => h s' x' y' (List.mem_cons_of_mem _ hs'))

/-- The labelled word program of the drawing cut at the cuts of a recipe datum. -/
abbrev shadowCut (cuts : List StrandStart) : DecoProgram :=
  (cutStarts p.1.1.length (drawingRa p) (drawingProg p) cuts).1

/-- **The letter piece of a cut reads the letter of the recipe word at the cut**, as on the drawing, when the cuts lie
on recipe words. -/
theorem word_capLetter (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    List.Forall₂ (fun x y => (derivedWords dd p).word x.2.1 = (eraseDecorated (shadowCut p (dd p).cuts)).word y.2.1)
      (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2
      (cutStarts p.1.1.length (drawingRa p) (drawingProg p) (dd p).cuts).2 := by
  have hD := (derivedProg_spec dd p).2
  have hL : p.1.1.length < (drawingProg p).length := by rw [length_drawingProg]; omega
  have hz : DecoProgram.word (drawingProg p) p.1.1.length = [] := by
    have h := drawingProg_word_min p p.1.1.length
    rw [Nat.min_self, WordProgram.word_of_le _ le_rfl, ← word_eraseDecorated] at h
    exact List.map_eq_nil_iff.mp h
  have hS := (cutStarts_spec p.1.1.length (drawingRa p) (dd p).cuts (drawingProg p) hL hz fun s _ => by
    rw [length_drawingProg]; unfold drawingRa; omega).2
  refine forall₂_of_two hD hS fun s x y hs hx hy => ?_
  have hw := hcuts s hs
  have hx2 : x.2.1 < (derivedProg dd p).length := hx.2.1
  have e1 : (derivedWords dd p).word x.2.1 = (eraseDecorated (derivedProg dd p)).word x.2.1 := by
    rw [derivedWords_eq]
    unfold compressDeco
    rw [erase_word_ext (DecoProgram.cutStarts_ge _ _ _ _).1 (by simp; omega), erase_word_ext ⟨_, rfl⟩ hx2]
  have hchain : (eraseDecorated (derivedChains p (dd p)).1).word (derivedRa dd p s.1) = p.1.1.word s.1 := by
    rw [← word_eraseDecorated, ← words_derivedRa_chains dd p s.1, words_derivedRa dd p hw]
  rw [e1, erase_word_letter hx, erase_word_letter hy, hchain]
  unfold drawingRa
  rw [drawingProg_word_min]

/-- A pointwise relation lifts to zips with a common first list. -/
theorem forall₂_zip_same {α β γ : Type} {S : β → γ → Prop} :
    ∀ (l : List α) {l₁ : List β} {l₂ : List γ}, List.Forall₂ S l₁ l₂ →
      List.Forall₂ (fun x y => S x.2 y.2) (l.zip l₁) (l.zip l₂)
  | [], _, _, _ => by simp
  | _ :: _, _, _, .nil => by simp
  | _ :: l, _, _, .cons h hr => .cons h (forall₂_zip_same l hr)

/-- The replay of the starts with its wrappers cut at the strand starts. -/
abbrev shadowStartsCut : DecoProgram × List (ℕ × ℕ × ℕ) :=
  cutStarts (ribbonShadow p).length (wrapperAddr p) (ribbonShadow p ++ [.empty]) (labelStarts p)

/-- **The ends of the letter pieces of the strand starts of the decorated replay** are those over the replay of the
starts with its wrappers. -/
theorem readEnd_startLetter :
    List.Forall₂ (fun x y => readEnd (compressDeco (derivedProg dd) wrapperAddr p) x.2.2.1 =
        readEnd (shadowStartsCut p).1 y.2.2.1)
      (startPieces (derivedProg dd) wrapperAddr p) ((labelStarts p).zip (shadowStartsCut p).2) := by
  have hrs : (ribbonShadow p).length = (ribbonProgram p).length := length_ribbonShadow p
  obtain ⟨extra, hx⟩ := derivedProg_eq dd p
  have hlenD : (ribbonProgram p).length ≤ (derivedProg dd p).length := by rw [hx]; simp
  have h := DecoProgram.cutStarts_shape_rel (ribbonShadow p).length (derivedProg dd p).length (wrapperAddr p)
    (wrapperAddr p) (labelStarts p) (ribbonShadow p ++ [.empty]) (derivedProg dd p ++ [.empty])
    (fun s _ => by
      have hlt := wrapperAddr_lt p s.1
      refine ⟨(shapeRel_ribbonShadow dd p s.1).mono ⟨_, rfl⟩ ⟨[], by simp⟩ (by omega) (by simp; omega),
        by simp; omega, by simp; omega⟩)
    (.empty (node_append_singleton _ _) (node_append_singleton _ _))
    (by simp) (by simp)
  have h' := forall₂_zip_same (labelStarts p) (h.flip)
  unfold startPieces
  refine h'.imp fun x y hxy => ?_
  show (DecoProgram.endNE _ x.2.2.1).1 = (DecoProgram.endNE _ y.2.2.1).1
  rw [hxy.2.1.endNE]
  rfl

end SymPlGH.Record.Direct.TrackW
