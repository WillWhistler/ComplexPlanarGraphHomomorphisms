module

public import SymPlGH.Even.Direct.Replay.ReplayDecoRanks
public import SymPlGH.Even.Direct.CompletedRecipe
public import SymPlGH.Even.Direct.ReadEndCuts

/-!
# The segments of the completed owners

Lemma 14.23 and Section 14 (the data of a node): an owner recipe has
empty source and target equal to the concatenation of its ordered port words. Each segment references a ribbon interval
forward or in reversed dual order, or starts a fresh letter (Lemmas 14.20 and 14.23).

The decorated replay of a state copies the recipe words of its owners after the ribbons, each as the node tree of the
drawing's word (`derivedChains`). The addresses of the copies and the leaf occurrences of every node do not depend on
the labels the recipe datum gives the letters (`derivedChains_snd`, `occs_derivedChains`): erasing the labels commutes
with the copies (`copyChains_mapLetter`), and the leaf occurrences of a node do not read the letters
(`occs_map_mapLetter`).

A completed owner `(vb ⊗ va) ∘ (vc ⊗ id) ∘ (id ⊗ cap)` reads its ports with the output word of its coupon, which starts
the strands of the remaining letters; its vacua read the duals of those strands (`ownerWordSegs`). A recipe datum giving
the words of a completed owner these segments (`CompletedOwnerAt`) types it by its segments
(`CompletedOwnerAt.wordsOK`), with no source segment and the segments of its ports as targets (`segSrc_eq`,
`segTgt_keys`), every segment one letter of the compiled program (`CompletedOwnerAt.oneLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The skeleton of the written recipe words -/

section Skeleton

/-- **The leaf occurrences of a node do not read its letters.** -/
theorem occs_map_mapLetter (φ : Letter × StrandStart → Letter × StrandStart) (ps : DecoProgram) :
    ∀ i, DecoProgram.occs (ps.map (DecoNode.mapLetter φ)) i = ps.occs i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [DecoProgram.occs, DecoProgram.occs, node_map_mapLetter]
  cases ps.node i with
  | empty => rfl
  | letter t => rfl
  | cat l r =>
      simp only [DecoNode.mapLetter]
      congr 1
      · split_ifs with hl
        · exact ih l hl
        · rfl
      · split_ifs with hr
        · exact ih r hr
        · rfl
  | dual j =>
      simp only [DecoNode.mapLetter]
      split_ifs with hj
      · rw [ih j hj]
      · rfl
  | deco g j =>
      simp only [DecoNode.mapLetter]
      split_ifs with hj
      · exact ih j hj
      · rfl

/-- The labels erased. -/
def eraseLabel (t : Letter × StrandStart) : Letter × StrandStart := (t.1, (0, 0))

/-- **The recipe words copied with their labels erased**: the skeleton of the decorated replay program. -/
def chainSkeleton (p : MacroState) : DecoProgram × (ℕ → ℕ) :=
  copyChains p.1.1 ((ribbonProgram p).map (DecoNode.mapLetter eraseLabel))
    (fun w => (p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ))) (recipeAddrs p)

/-- The labels of a recipe word erased do not depend on the recipe datum. -/
theorem erase_recipeLabelled (p : MacroState) (σ : List (ℕ × Bool × Bool × ℕ)) (w : ℕ) :
    ((recipeLabelled p σ w).map Prod.snd).map (fun _ => ((0 : ℕ), (0 : ℕ))) =
      (p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ)) := by
  rw [← map_fst_recipeLabelled p σ w, List.map_map, List.map_map]
  rfl

/-- **The copied recipe words with their labels erased are the skeleton.** -/
theorem derivedChains_erase (p : MacroState) (d : RecipeDatum) :
    ((derivedChains p d).1.map (DecoNode.mapLetter eraseLabel), (derivedChains p d).2) = chainSkeleton p := by
  have h := copyChains_mapLetter p.1.1 (fun _ => ((0 : ℕ), (0 : ℕ))) rfl (ribbonProgram p)
    (fun w => (recipeLabelled p (d.segs w) w).map Prod.snd) (recipeAddrs p)
  simp only [erase_recipeLabelled] at h
  exact h.symm

/-- **The addresses of the recipe words do not depend on the recipe datum.** -/
theorem derivedChains_snd (p : MacroState) (d : RecipeDatum) : (derivedChains p d).2 = (chainSkeleton p).2 := by
  rw [← derivedChains_erase p d]

/-- **The leaf occurrences of the decorated replay program do not depend on the recipe datum.** -/
theorem occs_derivedChains (p : MacroState) (d : RecipeDatum) (i : ℕ) :
    (derivedChains p d).1.occs i = (chainSkeleton p).1.occs i := by
  rw [← derivedChains_erase p d, occs_map_mapLetter]

end Skeleton

/-! ## The compiled program keeps the decorated replay program -/

section Compress

variable (dd : MacroState → RecipeDatum)

/-- The compressed decorated program extends the derived program followed by an empty node. -/
theorem compressDeco_derived_ext (p : MacroState) :
    ∃ extra, compressDeco (derivedProg dd) wrapperAddr p = (derivedProg dd p ++ [DecoNode.empty]) ++ extra :=
  (compressDeco_spec (derivedProg dd) wrapperAddr p fun s _ => wrapperAddr_lt_derivedProg dd p s.1).1

/-- **The compiled program keeps the leaf occurrences of the decorated replay program.** -/
theorem occs_compressDeco_derived (p : MacroState) {i : ℕ} (hi : i < (derivedProg dd p).length) :
    (compressDeco (derivedProg dd) wrapperAddr p).occs i = (derivedProg dd p).occs i := by
  obtain ⟨extra, he⟩ := compressDeco_derived_ext dd p
  rw [he, List.append_assoc, DecoProgram.occs_append _ _ i hi]

/-- **The compiled program keeps the words of the decorated replay program.** -/
theorem word_compressDeco_derived (p : MacroState) {i : ℕ} (hi : i < (derivedProg dd p).length) :
    (compressDeco (derivedProg dd) wrapperAddr p).word i = (derivedProg dd p).word i := by
  obtain ⟨extra, he⟩ := compressDeco_derived_ext dd p
  rw [he, List.append_assoc]
  exact Ext.word ⟨_, rfl⟩ hi

/-- **The compiled program keeps the nodes of the decorated replay program.** -/
theorem node_compressDeco_derived (p : MacroState) {i : ℕ} (hi : i < (derivedProg dd p).length) :
    (compressDeco (derivedProg dd) wrapperAddr p).node i = (derivedProg dd p).node i := by
  obtain ⟨extra, he⟩ := compressDeco_derived_ext dd p
  rw [he, List.append_assoc]
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

end Compress

/-! ## The segments of the words of a completed owner -/

section Datum

/-- **The addresses of a completed owner** `(e₀, xB, xA, xc, xIn, xV, w)`, read off its recipe. -/
def Expr.completedAddrs : Expr → Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | .comp (.tensor (.coupon _ e₀ xB) (.coupon _ _ xA))
      (.comp (.tensor (.coupon _ _ xc) (.identity xIn)) (.tensor (.identity xV) (.cap w))) =>
      some (e₀, xB, xA, xc, xIn, xV, w)
  | _ => none

/-- The completed addresses of a completed owner are its seven addresses. -/
theorem completedAddrs_completedOwner (lb la lc e₀ xB xA xc xIn xV w : ℕ) :
    (completedOwner lb la lc e₀ xB xA xc xIn xV w).completedAddrs = some (e₀, xB, xA, xc, xIn, xV, w) := rfl

/-- **The port segments of a node**, of rank `0`, read off the ribbons of the decorated replay program. -/
def portSegsZero (p : MacroState) (v : MacroVertex) : List (ℕ × Bool × Bool × ℕ) :=
  v.2.flatMap (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p))

/-- The leaf occurrences of the written recipe word at an address, in the skeleton. -/
def chainOccs (p : MacroState) (w : ℕ) : List (ℕ × Bool) := (chainSkeleton p).1.occs ((chainSkeleton p).2 w)

/-- **The segments of the strands of a completed owner meeting no port**: the letters of the output word of its coupon
after the port word, each starting its strand there. -/
def internalSegs (p : MacroState) (xc n : ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  ((chainOccs p xc).drop n).map fun x => (x.1, x.2, true, 0)

/-- **The segments of the words of a completed owner** (Lemma 14.34): the port word reads the ports, the output word of
the coupon the ports and the strands it starts, the vacuum word their duals, split between the two vacua. -/
def ownerWordSegs (p : MacroState) (v : MacroVertex) (a : ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  match v.1 with
  | .inl _ => []
  | .inr r =>
      match r.completedAddrs with
      | none => []
      | some (_, xB, xA, xc, _, xV, w) =>
          if a = xV then portSegsZero p v
          else if a = xc then portSegsZero p v ++ internalSegs p xc (p.1.1.word xV).length
          else if a = w then dualSegs (internalSegs p xc (p.1.1.word xV).length)
          else if a = xB then (dualSegs (internalSegs p xc (p.1.1.word xV).length)).take (p.1.1.word xB).length
          else if a = xA then (dualSegs (internalSegs p xc (p.1.1.word xV).length)).drop (p.1.1.word xB).length
          else []

end Datum

/-! ## The words and the owners of the recipes -/

/-- A word of a plain program without letters has no leaf occurrence. -/
theorem occs_eq_nil_of_word_nil {P : DecoProgram} (hP : P.Plain) {a : ℕ} (h : P.word a = []) : P.occs a = [] := by
  rcases hocc : P.occs a with _ | ⟨x, l⟩
  · rfl
  · have hw := DecoProgram.word_eq_occs P hP a
    rw [hocc, h, List.flatMap_cons] at hw
    obtain ⟨-, t, ht⟩ := DecoProgram.occs_letter P a x (by rw [hocc]; exact List.mem_cons_self)
    have hx := word_of_node_letter ht
    unfold DecoProgram.wordAt at hw
    split_ifs at hw <;> simp [hx] at hw

/-- Every address of the recipe of an owner is a recipe address of the state. -/
theorem recipeAddrs_of_owner {p : MacroState} {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Expr} (hr : v.1 = .inr r)
    {w : ℕ} (hw : w ∈ r.addresses) : w ∈ recipeAddrs p := by
  unfold recipeAddrs
  refine List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨v, hv, ?_⟩)
  rw [hr]
  exact hw

/-! ## The segments read the letters of the recipe words -/

section Letters

/-- **A segment reads a letter**: the decorated word of its node in its orientation is the letter with the label of
the node. -/
def SegLetter (P : DecoProgram) (p : MacroState) (s : ℕ × Bool × Bool × ℕ) (x : Letter) : Prop :=
  decoWordAt P s.1 s.2.1 = [(x, nodeLabel p s.1, [])]

/-- **Segments reading the letters of a word read the word with their labels.** -/
theorem segDecoWord_of_forall₂ (P : DecoProgram) (p : MacroState) : ∀ (segs : List (ℕ × Bool × Bool × ℕ)) (w : Word),
    List.Forall₂ (SegLetter P p) segs w →
      segDecoWord P segs = (List.zipWith (fun s x => (x, nodeLabel p s.1)) segs w).map
        fun t => (t.1, t.2, ([] : List ℕ))
  | [], [], .nil => rfl
  | s :: segs, x :: w, .cons h t => by
      have ih := segDecoWord_of_forall₂ P p segs w t
      have h' : decoWordAt P s.1 s.2.1 = [(x, nodeLabel p s.1, [])] := h
      simp only [segDecoWord, List.map_cons, List.flatten_cons, List.zipWith_cons_cons] at ih ⊢
      rw [h', ih]
      rfl

/-- **A word of a plain program is its erased word without decorations.** -/
theorem word_eq_of_erase {Q : DecoProgram} (hQ : Q.Plain) {i : ℕ} {L : LabelledWord}
    (h : (Q.word i).map DecoLetter.erase = L) : Q.word i = L.map fun t => (t.1, t.2, ([] : List ℕ)) := by
  rw [← h, List.map_map]
  conv_lhs => rw [← List.map_id (Q.word i)]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨x, l, d⟩ := t
  have hd := ReplayDeco.decos_nil_of_plain hQ i _ ht
  simp only at hd
  subst hd
  rfl

/-- **The recipe words of the compiled program are their labelled words.** -/
theorem word_derivedRa (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ} (ha : a ∈ recipeAddrs p) :
    (compressDeco (derivedProg dd) wrapperAddr p).word (derivedRa dd p a) =
      (recipeLabelled p ((dd p).segs a) a).map fun t => (t.1, t.2, ([] : List ℕ)) := by
  have hinv := chainsInv_derived p (dd p)
  have hlt : derivedRa dd p a < (derivedProg dd p).length := derivedRa_lt_derivedProg dd p a
  rw [word_compressDeco_derived dd p hlt]
  have h := hinv.word a
  rw [← word_derivedProg dd p (hinv.lt a)] at h
  simp only [ha, ↓reduceIte] at h
  exact word_eq_of_erase (plain_derivedProg dd p) h

/-- A recipe word labelled by segments of its length. -/
theorem recipeLabelled_eq_zipWith (p : MacroState) (σ : List (ℕ × Bool × Bool × ℕ)) (w : ℕ)
    (hl : σ.length = (p.1.1.word w).length) :
    recipeLabelled p σ w = List.zipWith (fun s x => (x, nodeLabel p s.1)) σ (p.1.1.word w) := by
  refine List.ext_getElem (by simp [recipeLabelled, hl]) fun i h₁ h₂ => ?_
  have hi : i < σ.length := by simp [recipeLabelled] at h₁; omega
  simp [recipeLabelled, List.getElem_zipIdx, List.getElem?_eq_getElem hi]

/-- **The segments of a recipe word reading its letters read its word in the compiled program** (the atoms of
`WordsOK`). -/
theorem segDecoWord_derivedRa (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ} (ha : a ∈ recipeAddrs p)
    (hseg : List.Forall₂ (SegLetter (compressDeco (derivedProg dd) wrapperAddr p) p) ((dd p).segs a)
      (p.1.1.word a)) :
    segDecoWord (compressDeco (derivedProg dd) wrapperAddr p) ((dd p).segs a) =
      (compressDeco (derivedProg dd) wrapperAddr p).word (derivedRa dd p a) := by
  rw [word_derivedRa dd p ha, recipeLabelled_eq_zipWith p _ a hseg.length_eq,
    segDecoWord_of_forall₂ _ p _ _ hseg]

/-- **The leaf occurrences of a node of a plain program read the letters of its word, one each.** -/
theorem forall₂_occs_word {Q : DecoProgram} (hQ : Q.Plain) (a : ℕ) :
    List.Forall₂ (fun x t => decoWordAt Q x.1 x.2 = [t]) (Q.occs a) (Q.word a) := by
  have hsing : ∀ x ∈ Q.occs a, ∃ t, decoWordAt Q x.1 x.2 = [t] := by
    intro x hx
    obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter Q a x hx
    have hw := word_of_node_letter hl
    unfold decoWordAt
    split_ifs
    · exact ⟨_, hw⟩
    · exact ⟨DecoLetter.dual (l.1, l.2, []), by simp [hw]⟩
  have key : ∀ os : List (ℕ × Bool), (∀ x ∈ os, ∃ t, decoWordAt Q x.1 x.2 = [t]) →
      List.Forall₂ (fun x t => decoWordAt Q x.1 x.2 = [t]) os (os.flatMap fun x => decoWordAt Q x.1 x.2) := by
    intro os hos
    induction os with
    | nil => exact .nil
    | cons x os ih =>
        obtain ⟨t, ht⟩ := hos x List.mem_cons_self
        rw [List.flatMap_cons, ht, List.singleton_append]
        exact .cons ht (ih fun y hy => hos y (List.mem_cons_of_mem _ hy))
  have h := key (Q.occs a) hsing
  have e : ((Q.occs a).flatMap fun x => decoWordAt Q x.1 x.2) = Q.word a := DecoProgram.word_eq_occs Q hQ a
  rw [e] at h
  exact h

/-- **The occurrences of a recipe word read its letters** when the decorated word of each, in its orientation, is the
letter of its place with the label of its node: the segments starting their strands at them read the word. -/
theorem forall₂_segLetter_occs (P : DecoProgram) (p : MacroState) :
    ∀ (os : List (ℕ × Bool)) (w : Word),
      List.Forall₂ (fun x t => decoWordAt P x.1 x.2 = [t]) os
        ((List.zipWith (fun s x => (x, nodeLabel p s.1)) (os.map fun x => (x.1, x.2, true, 0)) w).map
          fun t => (t.1, t.2, ([] : List ℕ))) →
      os.length = w.length →
      List.Forall₂ (SegLetter P p) (os.map fun x => (x.1, x.2, true, 0)) w
  | [], [], _, _ => .nil
  | x :: os, y :: w, h, hl => by
      simp only [List.map_cons, List.zipWith_cons_cons] at h
      obtain ⟨hx, t⟩ := List.forall₂_cons.mp h
      refine .cons ?_ (forall₂_segLetter_occs P p os w t (by simpa using hl))
      show decoWordAt P x.1 x.2 = [(y, nodeLabel p x.1, [])]
      exact hx
  | [], _ :: _, _, hl => absurd hl (by simp)
  | _ :: _, [], _, hl => absurd hl (by simp)

/-- **A dual segment reads the dual letter.** -/
theorem segLetter_dual {P : DecoProgram} {p : MacroState} {s : ℕ × Bool × Bool × ℕ} {x : Letter}
    (h : SegLetter P p s x) : SegLetter P p (s.1, !s.2.1, !s.2.2.1, s.2.2.2) (dualLetter x) := by
  unfold SegLetter decoWordAt at h ⊢
  cases hb : s.2.1
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
    have h' := congrArg (fun l => (l.map DecoLetter.dual).reverse) h
    simp only [List.map_reverse, List.reverse_reverse, List.map_map] at h'
    rw [show (DecoLetter.dual ∘ DecoLetter.dual) = id from funext fun t => by
      simp [DecoLetter.dual], List.map_id] at h'
    rw [h']
    rfl
  · simp only [hb, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
    rw [h]
    rfl

/-- **The dual segments read the dual word.** -/
theorem forall₂_segLetter_dualSegs {P : DecoProgram} {p : MacroState} {segs : List (ℕ × Bool × Bool × ℕ)} {w : Word}
    (h : List.Forall₂ (SegLetter P p) segs w) : List.Forall₂ (SegLetter P p) (dualSegs segs) (WordNode.dualWord w) := by
  unfold dualSegs WordNode.dualWord
  rw [List.map_reverse, List.forall₂_reverse_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun s x hsx => segLetter_dual hsx

/-- The leaf occurrences of a ribbon of the decorated replay program are letter nodes of the replay of the starts. -/
theorem node_realProgram_of_occ (p : MacroState) {e : ℕ} {x : ℕ × Bool}
    (hx : x ∈ (ribbonProgram p).occs (wrapperAddr p e)) :
    x.1 < (realProgram p).length ∧
      ∃ l, (realProgram p).node x.1 = .letter l ∧ (ribbonProgram p).node x.1 = .letter l := by
  obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
  have hreal : x.1 < (realProgram p).length := by
    by_contra hge
    rw [not_lt] at hge
    have hxl : x.1 < (ribbonProgram p).length := by
      have := (DecoProgram.occs_letter _ _ x hx).1
      have := wrapperAddr_lt p e
      omega
    have hnode : (ribbonProgram p).node x.1 =
        (ribbonWrappers p)[x.1 - (realProgram p).length]'(by
          rw [length_ribbonProgram] at hxl; simp [ribbonWrappers]; omega) := by
      unfold DecoProgram.node
      rw [List.getD_eq_getElem _ _ hxl]
      simp only [ribbonProgram]
      rw [List.getElem_append_right hge]
    rw [hnode] at hl
    simp [ribbonWrappers] at hl
  refine ⟨hreal, l, ?_, hl⟩
  rw [← hl, ribbonProgram, DecoProgram.node_append _ _ hreal]

/-- **The leaves of a ribbon read the letters of its word** in every program extending the decorated replay program
with the wrappers. -/
theorem forall₂_segLetter_ribbon (p : MacroState) (extra : DecoProgram) (e : ℕ) :
    List.Forall₂ (SegLetter (ribbonProgram p ++ extra) p) (occSegs (ribbonProgram p) (wrapperAddr p e) fun _ => 0)
      (((ribbonProgram p).word (wrapperAddr p e)).map Prod.fst) := by
  have h := forall₂_occs_word (plain_ribbonProgram p) (wrapperAddr p e)
  have hocc : occSegs (ribbonProgram p) (wrapperAddr p e) (fun _ => 0) =
      ((ribbonProgram p).occs (wrapperAddr p e)).map fun x => (x.1, x.2, x.2, 0) := by
    unfold occSegs
    exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  rw [hocc, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine forall₂_imp_mem h ?_
  intro x hx t ht
  obtain ⟨hreal, l, hlr, hl⟩ := node_realProgram_of_occ p hx
  have hlt : x.1 < (ribbonProgram p).length := by rw [length_ribbonProgram]; omega
  have hw : (ribbonProgram p ++ extra).word x.1 = (ribbonProgram p).word x.1 := Ext.word ⟨_, rfl⟩ hlt
  have hword := word_of_node_letter hl
  have hlab : nodeLabel p x.1 = l.2 := by
    unfold nodeLabel
    simp only [hlt, ↓reduceIte, hlr]
  show decoWordAt (ribbonProgram p ++ extra) x.1 x.2 = [(t.1, nodeLabel p x.1, [])]
  unfold decoWordAt at ht ⊢
  rw [hw, hlab]
  rw [hword] at ht ⊢
  obtain ⟨t1, t2⟩ := t
  cases hx2 : x.2 <;> simp only [hx2, Bool.false_eq_true, ↓reduceIte, List.reverse_singleton, List.map_cons,
    List.map_nil, List.cons.injEq, and_true, DecoLetter.dual] at ht ⊢ <;>
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      rfl

end Letters

/-! ## The strands a completed owner starts read its letters -/

/-- **The segments of the strands started by the coupon of a completed owner read the letters of its output word**
after the ports. -/
theorem forall₂_internalSegs (p : MacroState) (d : RecipeDatum) {xc : ℕ} (hxc : xc ∈ recipeAddrs p)
    (pre : List (ℕ × Bool × Bool × ℕ)) (hsegs : d.segs xc = pre ++ internalSegs p xc pre.length)
    (hlen : pre.length ≤ (p.1.1.word xc).length) :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (internalSegs p xc pre.length) ((p.1.1.word xc).drop pre.length) := by
  have hlt : (derivedChains p d).2 xc < (derivedChains p d).1.length := (chainsInv_derived p d).lt xc
  -- the occurrences of the copy of `xc` in the compiled program, in their orientations, read its labelled letters
  have hocc : (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs ((derivedChains p d).2 xc) =
      chainOccs p xc := by
    show (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs (derivedRa (fun _ => d) p xc) = chainOccs p xc
    rw [occs_compressDeco_derived (fun _ => d) p (derivedRa_lt_derivedProg (fun _ => d) p xc),
      occs_derivedProg (fun _ => d) p (i := derivedRa (fun _ => d) p xc) hlt]
    show (derivedChains p d).1.occs ((derivedChains p d).2 xc) = chainOccs p xc
    unfold chainOccs
    rw [derivedChains_snd p d, occs_derivedChains p d]
  have hF := forall₂_occs_word (plain_compressDeco (addrOf := wrapperAddr) (plain_derivedProg (fun _ => d) p))
    ((derivedChains p d).2 xc)
  rw [hocc, show (derivedChains p d).2 xc = derivedRa (fun _ => d) p xc from rfl,
    word_derivedRa (fun _ => d) p hxc] at hF
  have hlenO : (chainOccs p xc).length = (p.1.1.word xc).length := by
    rw [hF.length_eq]
    simp [recipeLabelled]
  have hlenS : (d.segs xc).length = (p.1.1.word xc).length := by
    rw [hsegs]
    simp only [internalSegs, List.length_append, List.length_map, List.length_drop, hlenO]
    omega
  rw [recipeLabelled_eq_zipWith p _ xc hlenS, hsegs] at hF
  have hz : List.zipWith (fun s x => (x, nodeLabel p s.1)) (pre ++ internalSegs p xc pre.length) (p.1.1.word xc) =
      List.zipWith (fun s x => (x, nodeLabel p s.1)) pre ((p.1.1.word xc).take pre.length) ++
        List.zipWith (fun s x => (x, nodeLabel p s.1)) (internalSegs p xc pre.length)
          ((p.1.1.word xc).drop pre.length) := by
    conv_lhs => rw [← List.take_append_drop pre.length (p.1.1.word xc)]
    exact List.zipWith_append (by simp; omega)
  rw [hz, List.map_append] at hF
  have hD := List.forall₂_drop pre.length hF
  rw [List.drop_left' (by simp; omega)] at hD
  unfold internalSegs at hD ⊢
  exact forall₂_segLetter_occs _ p _ _ hD (by simp [hlenO])

/-! ## A completed owner of a state -/

/-- **A completed owner of a state under a recipe datum** (Lemmas 14.20 and 14.23): an owner whose recipe is a
completed owner on distinct words, with the words of its typing, the datum giving every word of its recipe the
segments of its role. -/
structure CompletedOwnerAt (p : MacroState) (d : RecipeDatum) (v : MacroVertex) (lb la lc e₀ xB xA xc w xV : ℕ) :
    Prop where
  mem : v ∈ p.1.2.2
  recipe : v.1 = .inr (completedOwner lb la lc e₀ xB xA xc w xV w)
  nodup : [xB, xA, xc, w, xV].Nodup
  segs : ∀ a ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses, d.segs a = ownerWordSegs p v a
  empty : p.1.1.word e₀ = []
  vacua : p.1.1.word w = p.1.1.word xB ++ p.1.1.word xA
  coupon : p.1.1.word xc = p.1.1.word xV ++ WordNode.dualWord (p.1.1.word w)
  ports : p.1.1.word xV = v.2.flatMap (portWord (macroWord p.1))

namespace CompletedOwnerAt

variable {p : MacroState} {d : RecipeDatum} {v : MacroVertex} {lb la lc e₀ xB xA xc w xV : ℕ}
  (h : CompletedOwnerAt p d v lb la lc e₀ xB xA xc w xV)

include h

/-- The five word addresses of a completed owner are pairwise distinct. -/
theorem ne : xB ≠ xA ∧ xB ≠ xc ∧ xB ≠ w ∧ xB ≠ xV ∧ xA ≠ xc ∧ xA ≠ w ∧ xA ≠ xV ∧ xc ≠ w ∧ xc ≠ xV ∧ w ≠ xV := by
  have hn := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  omega

omit h in
/-- The address `xB` is an address of the completed owner. -/
theorem mem_addrs_xB : xB ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses := by
  simp [completedOwner, completedMap, Expr.addresses]

omit h in
/-- The address `xA` is an address of the completed owner. -/
theorem mem_addrs_xA : xA ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses := by
  simp [completedOwner, completedMap, Expr.addresses]

omit h in
/-- The address `xc` is an address of the completed owner. -/
theorem mem_addrs_xc : xc ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses := by
  simp [completedOwner, completedMap, Expr.addresses]

omit h in
/-- The address `w` is an address of the completed owner. -/
theorem mem_addrs_w : w ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses := by
  simp [completedOwner, completedMap, Expr.addresses]

omit h in
/-- The address `xV` is an address of the completed owner. -/
theorem mem_addrs_xV : xV ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses := by
  simp [completedOwner, completedMap, Expr.addresses]

omit h in
/-- The address `e₀` is an address of the completed owner. -/
theorem mem_addrs_e₀ : e₀ ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses := by
  simp [completedOwner, completedMap, Expr.addresses]

/-- The segments of `xV` are the port segments. -/
theorem segs_xV : d.segs xV = portSegsZero p v := by
  rw [h.segs _ mem_addrs_xV]
  simp only [ownerWordSegs, h.recipe, completedAddrs_completedOwner, ↓reduceIte]

/-- The segments of `xc` are the port segments followed by the internal segments. -/
theorem segs_xc : d.segs xc =
    portSegsZero p v ++ internalSegs p xc (p.1.1.word xV).length := by
  have hne := h.ne
  rw [h.segs _ mem_addrs_xc]
  simp only [ownerWordSegs, h.recipe, completedAddrs_completedOwner, hne.2.2.2.2.2.2.2.2.1, ↓reduceIte]

/-- The segments of `w` are the dual internal segments. -/
theorem segs_w : d.segs w = dualSegs (internalSegs p xc (p.1.1.word xV).length) := by
  have hne := h.ne
  rw [h.segs _ mem_addrs_w]
  simp only [ownerWordSegs, h.recipe, completedAddrs_completedOwner, hne.2.2.2.2.2.2.2.2.2, Ne.symm hne.2.2.2.2.2.2.2.1,
    ↓reduceIte]

/-- The segments of `xB` are the prefix of the dual internal segments of the length of its word. -/
theorem segs_xB : d.segs xB =
    (dualSegs (internalSegs p xc (p.1.1.word xV).length)).take (p.1.1.word xB).length := by
  have hne := h.ne
  rw [h.segs _ mem_addrs_xB]
  simp only [ownerWordSegs, h.recipe, completedAddrs_completedOwner, hne.2.2.2.1, hne.2.1, hne.2.2.1, ↓reduceIte]

/-- The segments of `xA` are the rest of the dual internal segments. -/
theorem segs_xA : d.segs xA =
    (dualSegs (internalSegs p xc (p.1.1.word xV).length)).drop (p.1.1.word xB).length := by
  have hne := h.ne
  rw [h.segs _ mem_addrs_xA]
  simp only [ownerWordSegs, h.recipe, completedAddrs_completedOwner, hne.2.2.2.2.2.2.1, hne.2.2.2.2.1,
    hne.2.2.2.2.2.1, Ne.symm hne.1, ↓reduceIte]

/-- Every address of the completed owner is a recipe address. -/
theorem recipeAddrs_mem {a : ℕ} (ha : a ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses) :
    a ∈ recipeAddrs p :=
  recipeAddrs_of_owner h.mem h.recipe ha

variable (hports : List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
  (portSegsZero p v) (v.2.flatMap (portWord (macroWord p.1))))

include hports

/-- There is one port segment for each letter of the word at `xV`. -/
theorem length_ports : (portSegsZero p v).length = (p.1.1.word xV).length := by
  rw [hports.length_eq, h.ports]

/-- The strands the coupon starts read the dual of the vacuum word. -/
theorem forall₂_internal :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (internalSegs p xc (p.1.1.word xV).length) (WordNode.dualWord (p.1.1.word w)) := by
  have hl := h.length_ports hports
  have key := forall₂_internalSegs p d (h.recipeAddrs_mem mem_addrs_xc) (portSegsZero p v)
    (by rw [h.segs_xc, hl]) (by rw [h.coupon, List.length_append, hl]; omega)
  rw [hl, h.coupon, List.drop_left' rfl] at key
  exact key

/-- The segments of `xV` spell its word. -/
theorem forall₂_xV :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (d.segs xV) (p.1.1.word xV) := by
  rw [h.segs_xV, h.ports]
  exact hports

/-- The segments of `xc` spell its word. -/
theorem forall₂_xc :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (d.segs xc) (p.1.1.word xc) := by
  have hI := h.forall₂_internal hports
  rw [h.segs_xc, h.coupon]
  refine List.rel_append ?_ hI
  rw [h.ports]
  exact hports

/-- The dual internal segments spell the word at `w`. -/
theorem forall₂_dualInternal :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (dualSegs (internalSegs p xc (p.1.1.word xV).length)) (p.1.1.word w) := by
  have := forall₂_segLetter_dualSegs (h.forall₂_internal hports)
  rwa [dualWord_dualWord] at this

/-- The segments of `w` spell its word. -/
theorem forall₂_w :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (d.segs w) (p.1.1.word w) := by
  rw [h.segs_w]
  exact h.forall₂_dualInternal hports

/-- The segments of `xB` spell its word. -/
theorem forall₂_xB :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (d.segs xB) (p.1.1.word xB) := by
  have := List.forall₂_take (p.1.1.word xB).length (h.forall₂_dualInternal hports)
  rw [h.vacua, List.take_left' rfl] at this
  rw [h.segs_xB]
  exact this

/-- The segments of `xA` spell its word. -/
theorem forall₂_xA :
    List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
      (d.segs xA) (p.1.1.word xA) := by
  have := List.forall₂_drop (p.1.1.word xB).length (h.forall₂_dualInternal hports)
  rw [h.vacua, List.drop_left' rfl] at this
  rw [h.segs_xA]
  exact this

end CompletedOwnerAt

/-! ## The segments of the datum of a completed owner are of rank `0` -/

/-! ## The segments of the decorated replay at the recipe words are those of the datum -/

section DerivedSegs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)

/-- A recipe word found at an address is written there and is not empty. -/
theorem recipeAt_spec (dd : MacroState → RecipeDatum) (p : MacroState) {a w : ℕ} (h : recipeAt dd p a = some w) :
    w ∈ recipeAddrs p ∧ derivedRa dd p w = a ∧ p.1.1.word w ≠ [] := by
  unfold recipeAt at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff] at hp
  exact ⟨hmem, hp.1, hp.2⟩

/-- **An empty recipe word has no segment.** -/
theorem derivedSegs_derivedRa_nil (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ} (ha : a ∈ recipeAddrs p)
    (hne : p.1.1.word a = []) : derivedSegs NT dd p (derivedRa dd p a) = [] := by
  have hinv := chainsInv_derived p (dd p)
  have hlt : derivedRa dd p a < (derivedProg dd p).length := derivedRa_lt_derivedProg dd p a
  have hword : (derivedProg dd p).word (derivedRa dd p a) = [] := by
    have h := hinv.word a
    rw [← word_derivedProg dd p (hinv.lt a)] at h
    simp only [ha, ↓reduceIte] at h
    have hl : recipeLabelled p ((dd p).segs a) a = [] := by simp [recipeLabelled, hne]
    rw [hl, List.map_eq_nil_iff] at h
    exact h
  unfold derivedSegs
  split
  · rename_i w hw
    obtain ⟨hwm, hwa, hwne⟩ := recipeAt_spec dd p hw
    have h1 : ((derivedChains p (dd p)).1.word (derivedRa dd p w)).map DecoLetter.erase =
        if w ∈ recipeAddrs p then recipeLabelled p ((dd p).segs w) w else [] := hinv.word w
    rw [← word_derivedProg dd p (i := derivedRa dd p w) (hinv.lt w)] at h1
    simp only [hwm, ↓reduceIte] at h1
    rw [hwa, hword] at h1
    have h2 := congrArg (List.map Prod.fst) h1
    rw [map_fst_recipeLabelled] at h2
    exact absurd h2.symm hwne
  · have hocc : (compressDeco (derivedProg dd) wrapperAddr p).occs (derivedRa dd p a) = [] := by
      rw [occs_compressDeco_derived dd p hlt]
      exact occs_eq_nil_of_word_nil (plain_derivedProg dd p) hword
    rw [occSegs, hocc]
    rfl

/-- **The segments of the decorated replay at a recipe word are those of the datum** when they are as many as its
letters. -/
theorem derivedSegs_derivedRa_eq_segs (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ}
    (ha : a ∈ recipeAddrs p) (hlen : ((dd p).segs a).length = (p.1.1.word a).length) :
    derivedSegs NT dd p (derivedRa dd p a) = (dd p).segs a := by
  by_cases hne : p.1.1.word a = []
  · rw [derivedSegs_derivedRa_nil NT _ p ha hne]
    rw [hne, List.length_nil, List.length_eq_zero_iff] at hlen
    exact hlen.symm
  · exact derivedSegs_derivedRa NT _ p ha hne

/-- **The words of the compiled expression at the recipe words are the recipe words.** -/
theorem words_derivedRa (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ} (ha : a ∈ recipeAddrs p) :
    (compressWords (derivedProg dd) wrapperAddr p).word (derivedRa dd p a) = p.1.1.word a := by
  unfold compressWords
  rw [← word_eraseDecorated, word_derivedRa dd p ha, List.map_map, ← map_fst_recipeLabelled p ((dd p).segs a) a]
  rfl

/-- **The compiled program keeps the leaf occurrences of the ribbons.** -/
theorem occs_compressDeco_wrapperAddr (dd : MacroState → RecipeDatum) (p : MacroState) (e : ℕ) :
    (compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p e) =
      (ribbonProgram p).occs (wrapperAddr p e) := by
  rw [occs_compressDeco_derived dd p (wrapperAddr_lt_derivedProg dd p e)]
  obtain ⟨extra, he⟩ := derivedProg_eq dd p
  rw [he, DecoProgram.occs_append _ _ _ (wrapperAddr_lt p e)]

end DerivedSegs

/-! ## A completed owner is typed by its segments -/

namespace CompletedOwnerAt

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  {p : MacroState} {d : RecipeDatum} {v : MacroVertex} {lb la lc e₀ xB xA xc w xV : ℕ}
  (h : CompletedOwnerAt p d v lb la lc e₀ xB xA xc w xV)
  (hports : List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
    (portSegsZero p v) (v.2.flatMap (portWord (macroWord p.1))))

include h hports

/-- The derived segments of `xV` are the port segments. -/
theorem derivedSegs_xV : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xV) =
    portSegsZero p v := by
  rw [derivedSegs_derivedRa_eq_segs NT _ p (h.recipeAddrs_mem mem_addrs_xV) (h.forall₂_xV hports).length_eq,
    h.segs_xV]

/-- The derived segments of `xc` are the port segments followed by the internal segments. -/
theorem derivedSegs_xc : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xc) =
    portSegsZero p v ++ internalSegs p xc (p.1.1.word xV).length := by
  rw [derivedSegs_derivedRa_eq_segs NT _ p (h.recipeAddrs_mem mem_addrs_xc) (h.forall₂_xc hports).length_eq,
    h.segs_xc]

/-- The derived segments of `w` are the dual internal segments. -/
theorem derivedSegs_w : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p w) =
    dualSegs (internalSegs p xc (p.1.1.word xV).length) := by
  rw [derivedSegs_derivedRa_eq_segs NT _ p (h.recipeAddrs_mem mem_addrs_w) (h.forall₂_w hports).length_eq,
    h.segs_w]

/-- The derived segments of `xB` are the prefix of the dual internal segments. -/
theorem derivedSegs_xB : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xB) =
    (dualSegs (internalSegs p xc (p.1.1.word xV).length)).take (p.1.1.word xB).length := by
  rw [derivedSegs_derivedRa_eq_segs NT _ p (h.recipeAddrs_mem mem_addrs_xB) (h.forall₂_xB hports).length_eq,
    h.segs_xB]

/-- The derived segments of `xA` are the rest of the dual internal segments. -/
theorem derivedSegs_xA : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xA) =
    (dualSegs (internalSegs p xc (p.1.1.word xV).length)).drop (p.1.1.word xB).length := by
  rw [derivedSegs_derivedRa_eq_segs NT _ p (h.recipeAddrs_mem mem_addrs_xA) (h.forall₂_xA hports).length_eq,
    h.segs_xA]

omit hports in
/-- The derived segments of `e₀` are empty. -/
theorem derivedSegs_e₀ : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p e₀) =
    [] :=
  derivedSegs_derivedRa_nil NT _ p (h.recipeAddrs_mem mem_addrs_e₀) h.empty

/-- **A completed owner is typed by its segments over labelled words** (`WordsOK`, Lemma 14.23): every word of an atom
reads its segments, every coupon is an occurrence of a label that is not a decoder, typed by the node tables, and the
compositions join equal segments. -/
theorem wordsOK (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    (hcuts : d.cuts = [])
    (hocc : ∀ c ∈ recipeTriples (completedOwner lb la lc e₀ xB xA xc w xV w), NT.listOne c.1 = false ∧
      NT.decoder c.1 = false ∧ ∃ k, NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some k ∧
        R.signature.input k = (p.1.1.word c.2.1).map X.letterOf ∧
        R.signature.output k = (p.1.1.word c.2.2).map X.letterOf ∧ carries k = false) :
    WordsOK NT (compressWords (derivedProg (fun _ => d)) wrapperAddr p)
      (derivedRa (fun _ => d) p) (derivedCutsAt (fun _ => d) p) (derivedSegs NT (fun _ => d) p)
      (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) X carries
      (completedOwner lb la lc e₀ xB xA xc w xV w) := by
  have mem : ∀ {a : ℕ}, a ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses → a ∈ recipeAddrs p :=
    fun ha => h.recipeAddrs_mem ha
  have atom : ∀ {a : ℕ}, a ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses →
      List.Forall₂ (SegLetter (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) p)
        (d.segs a) (p.1.1.word a) →
      derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
        d.segs a →
      segDecoWord (compressDeco (derivedProg (fun _ => d)) wrapperAddr p)
          (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a)) =
        (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).word
          (derivedRa (fun _ => d) p a) := by
    intro a ha hF hd
    rw [hd]
    exact segDecoWord_derivedRa (fun _ => d) p (mem ha) hF
  have aB := atom mem_addrs_xB (h.forall₂_xB hports) (by rw [h.derivedSegs_xB NT hports, h.segs_xB])
  have aA := atom mem_addrs_xA (h.forall₂_xA hports) (by rw [h.derivedSegs_xA NT hports, h.segs_xA])
  have ac := atom mem_addrs_xc (h.forall₂_xc hports) (by rw [h.derivedSegs_xc NT hports, h.segs_xc])
  have aw := atom mem_addrs_w (h.forall₂_w hports) (by rw [h.derivedSegs_w NT hports, h.segs_w])
  have aV := atom mem_addrs_xV (h.forall₂_xV hports) (by rw [h.derivedSegs_xV NT hports, h.segs_xV])
  have a0 : segDecoWord (compressDeco (derivedProg (fun _ => d)) wrapperAddr p)
      (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p e₀)) =
      (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).word
        (derivedRa (fun _ => d) p e₀) := by
    rw [h.derivedSegs_e₀ NT, word_derivedRa _ p (mem mem_addrs_e₀)]
    simp [recipeLabelled, h.empty, segDecoWord]
  have occ : ∀ c ∈ recipeTriples (completedOwner lb la lc e₀ xB xA xc w xV w), NT.listOne c.1 = false →
      ∃ k, NT.occOf c.1 ((compressWords (derivedProg (fun _ => d)) wrapperAddr p).word
          (derivedRa (fun _ => d) p c.2.1))
        ((compressWords (derivedProg (fun _ => d)) wrapperAddr p).word
          (derivedRa (fun _ => d) p c.2.2)) = some k ∧
        R.signature.input k = ((compressWords (derivedProg (fun _ => d)) wrapperAddr p).word
          (derivedRa (fun _ => d) p c.2.1)).map X.letterOf ∧
        R.signature.output k = ((compressWords (derivedProg (fun _ => d)) wrapperAddr p).word
          (derivedRa (fun _ => d) p c.2.2)).map X.letterOf ∧ carries k = false ∧
        ∀ r, decoderLeg NT (compressWords (derivedProg (fun _ => d)) wrapperAddr p) c.1
            (derivedRa (fun _ => d) p c.2.2) k = some r →
          ∃ sz sl, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.2) = sz ++ [sl] ∧
            (segDecoWord (compressDeco (derivedProg (fun _ => d)) wrapperAddr p) [sl]).length = 1 := by
    intro c hc _
    obtain ⟨hs, ht⟩ := recipeTriples_addresses _ c hc
    rw [words_derivedRa _ p (mem hs), words_derivedRa _ p (mem ht)]
    obtain ⟨k, hk⟩ := (hocc c hc).2.2
    refine ⟨k, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, fun r hr => ?_⟩
    rw [decoderLeg_of_not k (hocc c hc).2.1] at hr
    cases hr
  have fresh : ∀ c ∈ recipeTriples (completedOwner lb la lc e₀ xB xA xc w xV w), NT.listOne c.1 = true →
      FreshAligned NT (compressWords (derivedProg (fun _ => d)) wrapperAddr p)
        (compressDeco (derivedProg (fun _ => d)) wrapperAddr p)
        (derivedSegs NT (fun _ => d) p) c.1 (derivedRa (fun _ => d) p c.2.1)
        (derivedRa (fun _ => d) p c.2.2) :=
    fun c hc hl => absurd hl (by rw [(hocc c hc).1]; decide)
  have k1 := congrArg (List.map segKey)
    (show derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xB) ++
        derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xA) =
      derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p e₀) ++
        derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p w) by
      rw [h.derivedSegs_xB NT hports, h.derivedSegs_xA NT hports, h.derivedSegs_e₀ NT, h.derivedSegs_w NT hports,
        List.take_append_drop, List.nil_append])
  have k2 := congrArg (List.map segKey)
    (show derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xc) ++
        derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p w) =
      derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p xV) ++
        (dualSegs (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p w)) ++
          derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p w)) by
      rw [h.derivedSegs_xc NT hports, h.derivedSegs_w NT hports, h.derivedSegs_xV NT hports, dualSegs_dualSegs,
        List.append_assoc])
  have tB : (lb, e₀, xB) ∈ recipeTriples (completedOwner lb la lc e₀ xB xA xc w xV w) := by
    simp [completedOwner, completedMap, recipeTriples]
  have tA : (la, e₀, xA) ∈ recipeTriples (completedOwner lb la lc e₀ xB xA xc w xV w) := by
    simp [completedOwner, completedMap, recipeTriples]
  have tc : (lc, e₀, xc) ∈ recipeTriples (completedOwner lb la lc e₀ xB xA xc w xV w) := by
    simp [completedOwner, completedMap, recipeTriples]
  exact ⟨⟨⟨a0, aB, occ _ tB, fresh _ tB⟩, ⟨a0, aA, occ _ tA, fresh _ tA⟩⟩,
    ⟨⟨⟨a0, ac, occ _ tc, fresh _ tc⟩, aw⟩, ⟨aV, aw, by simp [derivedCutsAt, hcuts]⟩, k2⟩, k1⟩

end CompletedOwnerAt

/-! ## Every segment of a completed owner is one letter -/

section OneLetter

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)

/-- **A leaf occurrence of the decorated replay program is a letter of the compiled program.** -/
theorem node_compressDeco_of_occ (dd : MacroState → RecipeDatum) (p : MacroState) {b : ℕ} {x : ℕ × Bool}
    (hx : x ∈ (derivedProg dd p).occs b) (hb : b < (derivedProg dd p).length) :
    ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node x.1 = .letter t := by
  obtain ⟨hle, t, ht⟩ := DecoProgram.occs_letter _ b x hx
  exact ⟨t, by rw [node_compressDeco_derived dd p (by omega), ht]⟩

/-- **The port segments of a node are letters of the compiled program.** -/
theorem node_portSegsZero (dd : MacroState → RecipeDatum) (p : MacroState) (v : MacroVertex) :
    ∀ s ∈ portSegsZero p v, ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter t := by
  intro s hs
  obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hs
  have key : ∀ s' ∈ occSegs (ribbonProgram p) (wrapperAddr p q.1) (fun _ => 0),
      ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s'.1 = .letter t := by
    intro s' hs'
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hs'
    obtain ⟨extra, he⟩ := derivedProg_eq dd p
    have hx : ((ribbonProgram p).occs (wrapperAddr p q.1))[i] ∈ (derivedProg dd p).occs (wrapperAddr p q.1) := by
      rw [he, DecoProgram.occs_append _ _ _ (wrapperAddr_lt p q.1)]
      exact List.getElem_mem _
    exact node_compressDeco_of_occ dd p hx (wrapperAddr_lt_derivedProg dd p q.1)
  unfold portSegsAt at hq
  split_ifs at hq
  · simp only [dualSegs, List.mem_reverse, List.mem_map] at hq
    obtain ⟨s', hs', rfl⟩ := hq
    exact key s' hs'
  · exact key s hq

/-- **The strands a completed owner starts begin at letters of the compiled program.** -/
theorem node_internalSegs (dd : MacroState → RecipeDatum) (p : MacroState) (xc n : ℕ) :
    ∀ s ∈ internalSegs p xc n, ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter t := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  have hx' : x ∈ (derivedProg dd p).occs (derivedRa dd p xc) := by
    have h := List.mem_of_mem_drop hx
    unfold chainOccs at h
    rw [← derivedChains_snd p (dd p), ← occs_derivedChains p (dd p)] at h
    rw [occs_derivedProg dd p (i := derivedRa dd p xc) ((chainsInv_derived p (dd p)).lt xc)]
    exact h
  exact node_compressDeco_of_occ dd p hx' (derivedRa_lt_derivedProg dd p xc)

/-- **Every segment of the words of a completed owner is a letter of the compiled program.** -/
theorem node_ownerWordSegs (dd : MacroState → RecipeDatum) (p : MacroState) (v : MacroVertex) (a : ℕ) :
    ∀ s ∈ ownerWordSegs p v a, ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter t := by
  have hI := node_internalSegs dd p
  have hD : ∀ xc n, ∀ s ∈ dualSegs (internalSegs p xc n),
      ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter t := by
    intro xc n s hs
    simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    exact hI xc n s' hs'
  intro s hs
  unfold ownerWordSegs at hs
  split at hs
  · exact absurd hs List.not_mem_nil
  · split at hs
    · exact absurd hs List.not_mem_nil
    · split_ifs at hs
      · exact node_portSegsZero dd p v s hs
      · rcases List.mem_append.mp hs with hs | hs
        · exact node_portSegsZero dd p v s hs
        · exact hI _ _ s hs
      · exact hD _ _ s hs
      · exact hD _ _ s (List.mem_of_mem_take hs)
      · exact hD _ _ s (List.mem_of_mem_drop hs)
      · exact absurd hs List.not_mem_nil

/-- **Every segment of a recipe word is one letter** (`RecipeLaws.oneLetter`) when every segment the datum gives the
word is a letter of the compiled program. -/
theorem oneLetter_derivedRa (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ} (ha : a ∈ recipeAddrs p)
    (hs : ∀ s ∈ (dd p).segs a, ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter t) :
    ∀ s ∈ derivedSegs NT dd p (derivedRa dd p a),
      ∃ t, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter t := by
  intro s hs'
  by_cases hne : p.1.1.word a = []
  · rw [derivedSegs_derivedRa_nil NT dd p ha hne] at hs'
    exact absurd hs' List.not_mem_nil
  · rw [derivedSegs_derivedRa NT dd p ha hne] at hs'
    exact hs s hs'

/-- **Every segment of the words of a completed owner is one letter** (`RecipeLaws.oneLetter`). -/
theorem CompletedOwnerAt.oneLetter {p : MacroState} {d : RecipeDatum} {v : MacroVertex}
    {lb la lc e₀ xB xA xc w xV : ℕ} (h : CompletedOwnerAt p d v lb la lc e₀ xB xA xc w xV) :
    ∀ a ∈ (completedOwner lb la lc e₀ xB xA xc w xV w).addresses,
      ∀ s ∈ derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a),
        ∃ t, (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).node s.1 = .letter t :=
  fun a ha => oneLetter_derivedRa NT _ p (h.recipeAddrs_mem ha) fun s hs =>
    node_ownerWordSegs _ p v a s (by rw [← h.segs a ha]; exact hs)

end OneLetter

/-! ## The words of a typed completed owner -/

/-- **The words of a typed completed owner** (for Lemma 14.13): the vacua read the empty word, the coupon input word is
the two vacuum words, the coupon output word followed by its input word is the port word followed by the word read by
the cap, and the port word is the word at the ports. -/
theorem completedOwner_typed {ws : WordProgram} {lb la lc e₀ xB xA xc xIn xV w : ℕ} {ports : Word}
    (h : RecipeTyped ws (completedOwner lb la lc e₀ xB xA xc xIn xV w) ports) :
    ws.word e₀ = [] ∧ ws.word xIn = ws.word xB ++ ws.word xA ∧
      ws.word xc ++ ws.word xIn = ws.word xV ++ (WordNode.dualWord (ws.word w) ++ ws.word w) ∧
        ws.word xV = ports := by
  obtain ⟨⟨-, ⟨-, -, eq2⟩, eq1⟩, hsrc, htgt⟩ := h
  simp only [completedOwner, completedMap, Expr.src, Expr.tgt] at eq1 eq2 hsrc htgt
  have he : ws.word e₀ = [] := (List.append_eq_nil_iff.mp hsrc).1
  rw [he, List.nil_append] at eq1
  exact ⟨he, eq1.symm, eq2, by simpa using htgt⟩

end SymPlGH.Record.Direct
