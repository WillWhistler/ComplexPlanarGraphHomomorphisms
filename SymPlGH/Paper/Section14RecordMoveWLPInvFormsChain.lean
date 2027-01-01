module

public import SymPlGH.Paper.Section14RecordMoveWLPInvEmission

/-!
# The four steps of the content of the face beyond keep the record typed and the form sound (Lemma 14.23)

Through the rotation, the juxtaposition after the emitted vector, the closing along `U` and the rotation that write
the content of the face beyond (`wlpContent`), the record stays typed and typechecks at its composites, and the form
of the content stays sound, with bank wires, a generated map and the target items of its node
(`wlpContent_forms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The nodes of a prefix of the expressions refer backwards when all do. -/
theorem exprsBackward_of_ext {s R : Record} (h : WlpExt s R) (hB : R.ExprsBackward) : s.ExprsBackward := by
  obtain ⟨-, me, hme⟩ := h
  intro i hi c hc
  have hi' : i < R.exprs.length := by rw [hme, List.length_append]; omega
  have := hB i hi' c (by simpa [hme, List.getElem_append_left hi] using hc)
  exact this

/-- The state of a step of the content: a typed record whose composites typecheck, with a sound form with bank wires,
a generated map, and the target items `T` of its node. -/
structure ChainState (K : RecordKit) (Kt : OpenKit) (bank : Bool → ℕ → Prop) (Gen : NVal → Prop) (s : Record)
    (f : BVForm) (T : List Item) : Prop where
  old : OldExprs K s
  typed : s.ExprTyped K
  sound : s.FormSoundAt K Kt f
  right : OptBank bank true f.right
  left : OptBank bank false f.left
  gen : Gen (nodeValue K s f.map)
  node : s.exprLegs K f.node = some ([], T)
  map : ∃ S, s.exprLegs K f.map = some (S, T)

theorem ChainState.tgt {s : Record} {f : BVForm} {T : List Item} (h : ChainState K Kt bank Gen s f T) :
    (nodeValue K s f.node).tgt = itemsWord s.program T :=
  ((legsAt_of_typed h.old.typed h.node).2.2.1).symm

theorem ChainState.mapTgt {s : Record} {f : BVForm} {T : List Item} (h : ChainState K Kt bank Gen s f T) :
    (nodeValue K s f.map).tgt = itemsWord s.program T := by
  obtain ⟨S, hS⟩ := h.map
  exact ((legsAt_of_typed h.old.typed hS).2.2.1).symm

theorem ChainState.on {s : Record} {f : BVForm} {T : List Item} (h : ChainState K Kt bank Gen s f T) :
    ∀ it ∈ T, it.InProgram s.program := fun it hit =>
  (legsAt_of_typed h.old.typed h.node).2.2.2 it (by simp [hit])

theorem crossWord_ne_of {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {x : ℕ × Bool}
    (hx : x.1 < ws.length) : crossWord ws x.1 x.2 ≠ [] := by
  unfold crossWord
  split
  · simp only [WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]; exact hne _ hx
  · exact hne _ hx

theorem ChainState.ext {s s' : Record} {f : BVForm} {T : List Item} (h : ChainState K Kt bank Gen s f T)
    (hE : s.Extends s') (hO' : OldExprs K s') (hT' : s'.ExprTyped K) : ChainState K Kt bank Gen s' f T := by
  have hon := itemsOn_of_wellTyped h.old.typed
  obtain ⟨S, hS⟩ := h.map
  have hsnd : s'.FormSoundAt K Kt f := by
    obtain ⟨hn, hm, hs, hF⟩ := h.sound
    refine ⟨lt_of_lt_of_le hn hE.length_le, lt_of_lt_of_le hm hE.length_le, ?_⟩
    rw [nodeValue_extend h.old.detached hE h.old.backward h.old.below _ hn,
      nodeValue_extend h.old.detached hE h.old.backward h.old.below _ hm]
    exact ⟨hs, hF⟩
  refine ⟨hO', hT', hsnd, h.right, h.left, ?_, ?_, S, ?_⟩
  · rw [nodeValue_extend h.old.detached hE h.old.backward h.old.below _ h.sound.2.1]; exact h.gen
  · rw [exprLegs_extend h.old.detached hE h.old.backward h.old.below hon _ h.sound.1]; exact h.node
  · rw [exprLegs_extend h.old.detached hE h.old.backward h.old.below hon _ h.sound.2.1]; exact hS

section Steps

variable (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (hK : K.DetachedLocal)
  (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
  (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters)

include hrot hK hdim PL M hbl in
/-- **A rotation step keeps the state**, moving the leading items `A` to the end. -/
theorem chain_rot {s : Record} {f : BVForm} {A B : List Item} (hs : ChainState K Kt bank Gen s f (A ++ B))
    (hBk : s.ExprsBackward) (hon : ProgAll (MagicBlocks.OnWord letters) s.program)
    (hne : ∀ p < s.program.length, s.program.word p ≠ []) (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < s.program.length)
    (hA : itemsWord s.program A = itemsString s.program l) (hAne : ∀ it ∈ A, it.word s.program ≠ []) :
    ChainState K Kt bank Gen (wlpRotStep ops s f l).1 (wlpRotStep ops s f l).2 (B ++ A) := by
  obtain ⟨S, hS⟩ := hs.map
  have hv : (nodeValue K s f.node).tgt = itemsString s.program l ++ itemsWord s.program B := by
    rw [hs.tgt, itemsWord_append', hA]
  have hJ : (nodeValue K s f.map).tgt = itemsString s.program l ++ itemsWord s.program B := by
    rw [hs.mapTgt, itemsWord_append', hA]
  obtain ⟨sS, sR, sL, sG, -⟩ := wlpRotStep_sound hK hdim PL ops M hbl ⟨hs.old.backward, hs.old.below⟩ hs.sound
    hs.right hs.left l hl hv hJ (onWord_itemsString hon l hl) hs.gen
  obtain ⟨tT, tO, tN, S', tM⟩ := wlpRotStep_exprTyped ops hrot M hs.old hs.typed hBk hs.sound hs.right hs.left l hl hon
    (fun x hx => crossWord_ne_of hne (hl x hx)) hs.node hS hA hAne
  exact ⟨tO, tT, sS, sR, sL, sG, tN, S', tM⟩

include hdim M in
/-- **The juxtaposition step keeps the state**, the items of the two forms side by side. -/
theorem chain_juxt {s : Record} {f₁ f₂ : BVForm} {T₁ T₂ : List Item} (h₁ : ChainState K Kt bank Gen s f₁ T₁)
    (h₂ : ChainState K Kt bank Gen s f₂ T₂) (hBk : s.ExprsBackward) :
    ChainState K Kt bank Gen (wlpJuxtStep ops s f₁ f₂).1 (wlpJuxtStep ops s f₁ f₂).2 (T₁ ++ T₂) := by
  obtain ⟨S₁, hS₁⟩ := h₁.map
  obtain ⟨S₂, hS₂⟩ := h₂.map
  obtain ⟨tO, tN, tM, tF⟩ := juxtStep_typed ops h₁.old h₁.sound h₂.sound h₁.right h₁.left h₂.right h₂.left h₁.node hS₁
    h₂.node hS₂
  obtain ⟨sS, sR, sL, sG, -⟩ := juxtStep_sound h₁.old.detached hdim ops M ⟨h₁.old.backward, h₁.old.below⟩ h₁.sound
    h₂.sound h₁.right h₁.left h₂.right h₂.left (by rw [h₁.tgt, h₁.mapTgt]) (by rw [h₂.tgt, h₂.mapTgt]) h₁.gen h₂.gen
  have hE : s.Extends (wlpJuxtStep ops s f₁ f₂).1 :=
    ⟨(wlpJuxtStep_ext ops s f₁ f₂).1, (wlpJuxtStep_ext ops s f₁ f₂).2⟩
  exact ⟨tO, exprTyped_extend_of h₁.old hE h₁.typed hBk tF, sS, sR, sL, sG, tN, tM⟩

include hdim PL M in
/-- **The closing step along `U` keeps the state**, the closed items removed. -/
theorem chain_close {s : Record} {f : BVForm} {N UI F C : List Item}
    (hs : ChainState K Kt bank Gen s f (N ++ (UI ++ F) ++ C)) (hBk : s.ExprsBackward)
    (hon : ProgAll (MagicBlocks.OnWord letters) s.program) (hne : ∀ p < s.program.length, s.program.word p ≠ [])
    (pos k p : ℕ) (inv : Bool) (hp : p < s.program.length) (hN : (itemsWord s.program N).length = pos)
    (hUI : itemsWord s.program UI = wlpCloseWord s.program p inv)
    (hF : itemsWord s.program F = WordNode.dualWord (wlpCloseWord s.program p inv)) :
    ChainState K Kt bank Gen (wlpCloseStep s f pos (some (k, p, inv))).1 (wlpCloseStep s f pos (some (k, p, inv))).2
      (N ++ C) := by
  obtain ⟨S, hS⟩ := hs.map
  obtain ⟨tO, tN, tM, tF⟩ := closeStep_typed hs.old hs.sound.1 hs.sound.2.1 pos k p inv hp hs.node hS hN hUI hF hne
  have hv : (nodeValue K s f.node).tgt = itemsWord s.program N ++
      ((wlpCloseWord s.program p inv ++ WordNode.dualWord (wlpCloseWord s.program p inv)) ++ itemsWord s.program C) := by
    rw [hs.tgt]; simp only [itemsWord_append', hUI, hF, List.append_assoc]
  obtain ⟨sS, sR, sL, sG, -⟩ := closeStep_sound hs.old.detached hdim PL M ⟨hs.old.backward, hs.old.below⟩ hs.sound
    pos k p inv (hon p hp) hN hv (by rw [hs.mapTgt, hs.tgt]) hs.gen
  have hE : s.Extends (wlpCloseStep s f pos (some (k, p, inv))).1 :=
    ⟨(wlpCloseStep_ext s f pos _).1, (wlpCloseStep_ext s f pos _).2⟩
  refine ⟨tO, exprTyped_extend_of hs.old hE hs.typed hBk tF, sS, ?_, ?_, sG, tN, S, tM⟩
  · rw [sR]; exact hs.right
  · rw [sL]; exact hs.left

end Steps

theorem progAll_of_ext {P : Word → Prop} {s R : Record} (h : WlpExt s R) (hR : ProgAll P R.program) :
    ProgAll P s.program := by
  obtain ⟨⟨m, hm⟩, -⟩ := h
  intro p hp
  have := hR p (by rw [hm, List.length_append]; omega)
  rwa [hm, WordProgram.word_append _ _ hp] at this

theorem itemsWord_of_ext {s R : Record} (h : WlpExt s R) {l : List Item} (hl : ∀ it ∈ l, it.InProgram s.program) :
    itemsWord R.program l = itemsWord s.program l := by
  obtain ⟨⟨m, hm⟩, -⟩ := h
  rw [hm]; exact itemsWord_append_prog _ _ _ hl

theorem item_word_of_ext {s R : Record} (h : WlpExt s R) {it : Item} (hit : it.InProgram s.program) :
    it.word R.program = it.word s.program := by
  obtain ⟨⟨m, hm⟩, -⟩ := h
  rw [hm]; exact Item.word_append _ _ _ hit

section Content

variable (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (hK : K.DetachedLocal)
  (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
  (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters)

include hrot hK hdim PL M hbl in
/-- **The four steps of the content keep the state**: from the old content with the items `A F C` and the emitted
vector with the items `N UI`, the new content has the items `A N C`. -/
theorem wlpContent_forms (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    {A F C N UI : List Item}
    (hρ : ChainState K Kt bank Gen (r.wlpS₀ lk d) (r.wlpFρ d) (A ++ (F ++ C)))
    (hE : ChainState K Kt bank Gen (r.wlpS₀ lk d) (r.wlpFE lk d) (N ++ UI))
    (hBx : (wlpContent ops lk r d U new).1.ExprsBackward)
    (hon : ProgAll (MagicBlocks.OnWord letters) (wlpContent ops lk r d U new).1.program)
    (hne : ∀ p < (wlpContent ops lk r d U new).1.program.length, (wlpContent ops lk r d U new).1.program.word p ≠ [])
    (hpre : ∀ x ∈ (r.wlpPre d).map r.wlpItemPair, x.1 < (r.wlpS₀ lk d).program.length)
    (hA : itemsWord (r.wlpS₀ lk d).program A = itemsString (r.wlpS₀ lk d).program ((r.wlpPre d).map r.wlpItemPair))
    (hAne : ∀ it ∈ A, it.word (r.wlpS₀ lk d).program ≠ [])
    (hpos : (itemsWord (r.wlpS₀ lk d).program N).length = itemsLetters (r.wlpS₀ lk d).program new)
    (hUn : U = none → UI = [] ∧ F = [])
    (hUs : ∀ k p inv, U = some (k, p, inv) → p < (r.wlpS₀ lk d).program.length ∧
      itemsWord (r.wlpS₀ lk d).program UI = wlpCloseWord (r.wlpS₀ lk d).program p inv ∧
      itemsWord (r.wlpS₀ lk d).program F = WordNode.dualWord (wlpCloseWord (r.wlpS₀ lk d).program p inv))
    (hsuf : ∀ it ∈ new ++ r.wlpSuf d U, it.node < (r.wlpS₀ lk d).program.length)
    (hNC : itemsWord (r.wlpS₀ lk d).program (N ++ C) =
      itemsString (r.wlpS₀ lk d).program ((new ++ r.wlpSuf d U).map r.wlpItemPair))
    (hNCne : ∀ it ∈ N ++ C, it.word (r.wlpS₀ lk d).program ≠ []) :
    ChainState K Kt bank Gen (wlpContent ops lk r d U new).1 (wlpContent ops lk r d U new).2 (A ++ (N ++ C)) := by
  set s₀ := r.wlpS₀ lk d
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have e₁ : WlpExt s₀ x₁.1 := wlpRotStep_ext ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have e₂ : WlpExt x₁.1 x₂.1 := wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2
  have e₃ : WlpExt x₂.1 x₃.1 := wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have e₄ := wlpRotStep_ext ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have h₃ : WlpExt x₃.1 (wlpContent ops lk r d U new).1 := e₄
  have h₂ : WlpExt x₂.1 (wlpContent ops lk r d U new).1 := e₃.trans h₃
  have h₁ : WlpExt x₁.1 (wlpContent ops lk r d U new).1 := e₂.trans h₂
  have h₀ : WlpExt s₀ (wlpContent ops lk r d U new).1 := e₁.trans h₁
  have neOf : ∀ {s : Record}, WlpExt s (wlpContent ops lk r d U new).1 →
      ∀ p < s.program.length, s.program.word p ≠ [] := fun {s} h p hp => by
    obtain ⟨⟨m, hm⟩, -⟩ := h
    have := hne p (by rw [hm, List.length_append]; omega)
    rwa [hm, WordProgram.word_append _ _ hp] at this
  -- step 1
  have c₁ := chain_rot ops hrot hK hdim PL M hbl hρ (exprsBackward_of_ext h₀ hBx) (progAll_of_ext h₀ hon)
    (neOf h₀) _ hpre hA hAne
  -- step 2
  have hE₁ := hE.ext ⟨e₁.1, e₁.2⟩ c₁.old c₁.typed
  have c₂ := chain_juxt ops hdim M hE₁ c₁ (exprsBackward_of_ext h₁ hBx)
  -- the items, on the later programs
  have onE := hE.on
  have onρ := hρ.on
  have e₀₂ : WlpExt s₀ x₂.1 := e₁.trans e₂
  have e₀₃ : WlpExt s₀ x₃.1 := e₀₂.trans e₃
  -- step 3
  have c₃ : ChainState K Kt bank Gen x₃.1 x₃.2 (N ++ (C ++ A)) := by
    rcases hU : U with _ | ⟨k, p, inv⟩
    · obtain ⟨rfl, rfl⟩ := hUn hU
      have hx : x₃ = (x₂.1, x₂.2) := by simp only [x₃, hU]; rfl
      rw [hx]
      have eq : (N ++ []) ++ (([] ++ C) ++ A) = N ++ (C ++ A) := by simp only [List.append_nil, List.nil_append]
      rw [eq] at c₂; exact c₂
    · obtain ⟨hp, hUI, hF⟩ := hUs k p inv hU
      have hcw : wlpCloseWord x₂.1.program p inv = wlpCloseWord s₀.program p inv := by
        obtain ⟨⟨m, hm⟩, -⟩ := e₀₂
        simp only [wlpCloseWord, hm, WordProgram.word_append _ _ hp]
      have eq : (N ++ UI) ++ ((F ++ C) ++ A) = N ++ (UI ++ F) ++ (C ++ A) := by simp only [List.append_assoc]
      rw [eq] at c₂
      have c := chain_close hdim PL M c₂ (exprsBackward_of_ext h₂ hBx) (progAll_of_ext h₂ hon) (neOf h₂)
        (itemsLetters s₀.program new) k p inv (by obtain ⟨⟨m, hm⟩, -⟩ := e₀₂; rw [hm, List.length_append]; omega)
        (by rw [itemsWord_of_ext e₀₂ (fun it h => onE it (by simp [h])), hpos])
        (by rw [itemsWord_of_ext e₀₂ (fun it h => onE it (by simp [h])), hUI, hcw])
        (by rw [itemsWord_of_ext e₀₂ (fun it h => onρ it (by simp [h])), hF, hcw])
      simp only [x₃, hU]; exact c
  -- step 4
  have eq : N ++ (C ++ A) = (N ++ C) ++ A := by simp only [List.append_assoc]
  rw [eq] at c₃
  have onNC : ∀ it ∈ N ++ C, it.InProgram s₀.program := fun it h => by
    rcases List.mem_append.mp h with h | h
    · exact onE it (by simp [h])
    · exact onρ it (by simp [h])
  have c₄ := chain_rot ops hrot hK hdim PL M hbl c₃ (exprsBackward_of_ext h₃ hBx) (progAll_of_ext h₃ hon)
    (neOf h₃) ((new ++ r.wlpSuf d U).map r.wlpItemPair)
    (fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := hsuf it hit
      obtain ⟨⟨m, hm⟩, -⟩ := e₀₃
      show it.node < _
      rw [hm, List.length_append]; omega)
    (by
      rw [itemsWord_of_ext e₀₃ onNC, hNC]
      obtain ⟨⟨m, hm⟩, -⟩ := e₀₃
      rw [hm, itemsString_progExt_pairs r _ _ _ hsuf])
    (fun it h => by rw [item_word_of_ext e₀₃ (onNC it h)]; exact hNCne it h)
  exact c₄

end Content

end SymPlGH.Paper.Section14Record
