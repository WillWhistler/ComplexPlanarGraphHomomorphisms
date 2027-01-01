module

public import SymPlGH.Paper.Section14RecordMoveWBRerootAgrees

/-!
# The normal form below another stack of the same string (Theorem 14.10, clearing)

The normal form of a tree below a stack (`Pushes`) does not depend on how the outer strips of the stack are cut into
strips: below any other stack of the same length and the same string, the tree has a normal form whose chains are
the old ones with their outer strips replaced (`SimilarAt`). A stack of strips on a tree is pushed into the stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Stacks -/

theorem stackOn_append : ∀ (ps qs : StripStack) (C : CTree), stackOn (ps ++ qs) C = stackOn ps (stackOn qs C)
  | [], _, _ => rfl
  | (W, a, b) :: ps, qs, C => by simp only [List.cons_append, stackOn, stackOn_append ps qs C]

theorem stackWord_append' : ∀ (ps qs : StripStack), stackWord (ps ++ qs) = stackWord qs ++ stackWord ps
  | [], qs => by simp [stackWord]
  | (W, a, b) :: ps, qs => by simp only [List.cons_append, stackWord, stackWord_append' ps qs, List.append_assoc]

theorem sidesOK_append {ps qs : StripStack} (h₁ : SidesOK ps) (h₂ : SidesOK qs) : SidesOK (ps ++ qs) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

theorem sidesOK_of_append_left {ps qs : StripStack} (h : SidesOK (ps ++ qs)) : SidesOK ps :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem sidesOK_of_append_right {ps qs : StripStack} (h : SidesOK (ps ++ qs)) : SidesOK qs :=
  fun x hx => h x (List.mem_append_right _ hx)

/-- Two stacks of the same length on trees are equal only strip by strip. -/
theorem stackOn_inj : ∀ {P P' : StripStack} {C C' : CTree}, stackOn P C = stackOn P' C' → P.length = P'.length →
    P = P' ∧ C = C'
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | (W, a, b) :: P, (W', a', b') :: P', C, C', h, hl => by
    simp only [stackOn, CTree.strip.injEq] at h
    obtain ⟨h₁, h₂⟩ := stackOn_inj h.2.2.2 (by simpa using hl)
    exact ⟨by rw [h.1, h.2.1, h.2.2.1, h₁], h₂⟩
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl

/-! ## Chains with other outer strips -/

/-- **Two chains differ only in their outer `n` strips**, which have the string `w` in both. -/
def SimilarAt (n : ℕ) (w : Word) (c c' : CTree) : Prop :=
  ∃ P P' : StripStack, ∃ C : CTree, c = stackOn P C ∧ c' = stackOn P' C ∧ P.length = n ∧ P'.length = n ∧
    stackWord P = w ∧ stackWord P' = w ∧ SidesOK P ∧ SidesOK P'

theorem SimilarAt.symm {n : ℕ} {w : Word} {c c' : CTree} (h : SimilarAt n w c c') : SimilarAt n w c' c := by
  obtain ⟨P, P', C, h₁, h₂, l₁, l₂, w₁, w₂, s₁, s₂⟩ := h
  exact ⟨P', P, C, h₂, h₁, l₂, l₁, w₂, w₁, s₂, s₁⟩

theorem SimilarAt.trans {n : ℕ} {w : Word} {c₁ c₂ c₃ : CTree} (h₁ : SimilarAt n w c₁ c₂) (h₂ : SimilarAt n w c₂ c₃) :
    SimilarAt n w c₁ c₃ := by
  obtain ⟨P, P', C, e₁, e₂, l₁, l₂, w₁, w₂, s₁, s₂⟩ := h₁
  obtain ⟨Q, Q', D, f₁, f₂, m₁, m₂, v₁, v₂, t₁, t₂⟩ := h₂
  obtain ⟨-, hCD⟩ := stackOn_inj (e₂.symm.trans f₁) (by omega)
  exact ⟨P, Q', C, e₁, by rw [f₂, ← hCD], l₁, m₂, w₁, v₂, s₁, t₂⟩

/-! ## Stacks split at a gap -/

theorem stackLeft_append : ∀ (ps qs : StripStack) (bl : List (List ℕ × List ℕ)), ps.length ≤ bl.length →
    stackLeft (ps ++ qs) bl = stackLeft ps (bl.take ps.length) ++ stackLeft qs (bl.drop ps.length)
  | [], qs, bl, _ => by
    cases qs <;> cases bl <;> simp [stackLeft]
  | x :: ps, qs, gp :: bl, h => by
    simp only [List.cons_append, stackLeft, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    rw [stackLeft_append ps qs bl (by simpa using h)]
  | _ :: _, _, [], h => by simp at h

theorem stackRight_append : ∀ (ps qs : StripStack) (bl : List (List ℕ × List ℕ)), ps.length ≤ bl.length →
    stackRight (ps ++ qs) bl = stackRight ps (bl.take ps.length) ++ stackRight qs (bl.drop ps.length)
  | [], qs, bl, _ => by
    cases qs <;> cases bl <;> simp [stackRight]
  | x :: ps, qs, gp :: bl, h => by
    simp only [List.cons_append, stackRight, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    rw [stackRight_append ps qs bl (by simpa using h)]
  | _ :: _, _, [], h => by simp at h

theorem length_stackLeft : ∀ (ps : StripStack) (bl : List (List ℕ × List ℕ)), ps.length = bl.length →
    (stackLeft ps bl).length = ps.length
  | [], [], _ => rfl
  | _ :: ps, _ :: bl, h => by simp [stackLeft, length_stackLeft ps bl (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_stackRight : ∀ (ps : StripStack) (bl : List (List ℕ × List ℕ)), ps.length = bl.length →
    (stackRight ps bl).length = ps.length
  | [], [], _ => rfl
  | _ :: ps, _ :: bl, h => by simp [stackRight, length_stackRight ps bl (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A block for a stack: each strip's own sides. -/
def canonBlock (ps : StripStack) : List (List ℕ × List ℕ) := ps.map fun x => (x.2.2, x.2.1.reverse)

theorem canonBlock_forall₂ {ps : StripStack} (h : SidesOK ps) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps (canonBlock ps) := by
  induction ps with
  | nil => exact .nil
  | cons x ps ih =>
    have hx := h x List.mem_cons_self
    exact .cons ⟨hx.2, by simpa using hx.1⟩ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m : List β}, List.Forall₂ R (l₁ ++ l₂) m →
      List.Forall₂ R l₁ (m.take l₁.length) ∧ List.Forall₂ R l₂ (m.drop l₁.length)
  | [], _, _, h => ⟨by simp, by simpa using h⟩
  | _ :: _, _, _ :: _, .cons h₁ h₂ => by
    obtain ⟨a, b⟩ := forall₂_append_split h₂
    exact ⟨.cons h₁ a, by simpa using b⟩

theorem forall₂_append_of {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) : List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) :=
  forall₂_append' h₁ h₂

/-! ## The normal form below another stack -/

/-- **The normal form below another stack of the same string**: replacing the outer strips `pre` of the stack by
strips `pre'` of the same number and the same string gives a normal form whose chains differ from the old ones only
in their outer strips. -/
theorem pushes_restack : ∀ {ps : StripStack} {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps T ch cu → ∀ (pre post pre' : StripStack), ps = pre ++ post → pre'.length = pre.length →
      SidesOK pre → SidesOK pre' → stackWord pre' = stackWord pre →
      ∃ (ch' : List CTree) (cu' : List (Word × List ℕ × List ℕ)), Pushes (pre' ++ post) T ch' cu' ∧
        List.Forall₂ (SimilarAt pre.length (stackWord pre)) ch ch' := by
  intro ps T ch cu h
  induction h with
  | leaf ps k =>
    intro pre post pre' hps hl hs hs' hw
    subst hps
    refine ⟨_, _, .leaf (pre' ++ post) k, .cons ⟨pre, pre', stackOn post (.leaf k), ?_, ?_, rfl, hl, rfl, hw, hs, hs'⟩
      .nil⟩
    · rw [libStackOn_eq, stackOn_append]
    · rw [libStackOn_eq, stackOn_append]
  | decoder ps d a =>
    intro pre post pre' hps hl hs hs' hw
    subst hps
    refine ⟨_, _, .decoder (pre' ++ post) d a,
      .cons ⟨pre, pre', stackOn post (.decoder d a), ?_, ?_, rfl, hl, rfl, hw, hs, hs'⟩ .nil⟩
    · rw [libStackOn_eq, stackOn_append]
    · rw [libStackOn_eq, stackOn_append]
  | nil ps =>
    intro pre post pre' hps hl hs hs' hw
    subst hps
    refine ⟨_, _, .nil (pre' ++ post), .cons ⟨pre, pre', stackOn post (.copy .nil), ?_, ?_, rfl, hl, rfl, hw, hs, hs'⟩
      .nil⟩
    · rw [libStackOn_eq, stackOn_append]
    · rw [libStackOn_eq, stackOn_append]
  | strip ps S a b c chains cups _ ih =>
    intro pre post pre' hps hl hs hs' hw
    subst hps
    obtain ⟨ch', cu', h', hsim⟩ := ih pre (post ++ [(S, a, b)]) pre' (by simp) hl hs hs' hw
    exact ⟨ch', cu', .strip _ S a b c _ _ (by simpa using h'), hsim⟩
  | one ps c chains cups _ ih =>
    intro pre post pre' hps hl hs hs' hw
    obtain ⟨ch', cu', h', hsim⟩ := ih pre post pre' hps hl hs hs' hw
    exact ⟨ch', cu', .one _ c _ _ h', hsim⟩
  | cons ps c c' cs block chains chains' cups cups' hbl _ _ ih₁ ih₂ =>
    intro pre post pre' hps hl hs hs' hw
    subst hps
    have hlen : pre.length ≤ block.length := by
      have := hbl.length_eq
      simp at this
      omega
    obtain ⟨hb₁, hb₂⟩ := forall₂_append_split hbl
    have hcan := canonBlock_forall₂ hs'
    have hcl : (canonBlock pre').length = pre.length := by simp [canonBlock, hl]
    let bl' := canonBlock pre' ++ block.drop pre.length
    have hbl' : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (pre' ++ post) bl' := forall₂_append' hcan hb₂
    have hL : stackLeft (pre' ++ post) bl' = stackLeft pre' (canonBlock pre') ++ stackLeft post (block.drop pre.length) := by
      rw [stackLeft_append pre' post bl' (by simp [bl', hl, hcl])]
      simp [bl', hl, hcl, List.take_left', List.drop_left']
    have hR : stackRight (pre' ++ post) bl' =
        stackRight pre' (canonBlock pre') ++ stackRight post (block.drop pre.length) := by
      rw [stackRight_append pre' post bl' (by simp [bl', hl, hcl])]
      simp [bl', hl, hcl, List.take_left', List.drop_left']
    have hlt := hb₁.length_eq
    obtain ⟨c₁, u₁, h₁', s₁⟩ := ih₁ (stackLeft pre (block.take pre.length)) (stackLeft post (block.drop pre.length))
      (stackLeft pre' (canonBlock pre')) (stackLeft_append pre post block hlen)
      (by rw [length_stackLeft _ _ hcan.length_eq, length_stackLeft _ _ hlt, hl])
      (sidesOK_left hb₁ hs) (sidesOK_left hcan hs')
      (by rw [stackWord_left _ _ hcan.length_eq, stackWord_left _ _ hlt, hw])
    obtain ⟨c₂, u₂, h₂', s₂⟩ := ih₂ (stackRight pre (block.take pre.length)) (stackRight post (block.drop pre.length))
      (stackRight pre' (canonBlock pre')) (stackRight_append pre post block hlen)
      (by rw [length_stackRight _ _ hcan.length_eq, length_stackRight _ _ hlt, hl])
      (sidesOK_right hb₁ hs) (sidesOK_right hcan hs')
      (by rw [stackWord_right _ _ hcan.length_eq, stackWord_right _ _ hlt, hw])
    rw [length_stackLeft _ _ hlt, stackWord_left _ _ hlt] at s₁
    rw [length_stackRight _ _ hlt, stackWord_right _ _ hlt] at s₂
    exact ⟨c₁ ++ c₂, _, .cons (pre' ++ post) c c' cs bl' c₁ c₂ u₁ u₂ hbl' (by rw [hL]; exact h₁')
      (by rw [hR]; exact h₂'), forall₂_append' s₁ s₂⟩

theorem forall₂_left_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {a : α}, a ∈ l → ∃ b, R a b
  | [], [], .nil, _, h => absurd h List.not_mem_nil
  | _ :: _, b :: _, .cons hab hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, hab⟩
    · exact forall₂_left_mem hr h

/-- **Every chain of a normal form below `ps`** is a stack of `|ps|` outer strips of the string of `ps`. -/
theorem pushes_shape {ps : StripStack} {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps T ch cu) (hs : SidesOK ps) : ∀ c ∈ ch, SimilarAt ps.length (stackWord ps) c c := by
  obtain ⟨ch', _, _, hsim⟩ := pushes_restack h ps [] ps (by simp) rfl hs hs rfl
  intro c hc
  obtain ⟨c', hcc'⟩ := forall₂_left_mem hsim hc
  exact hcc'.trans hcc'.symm

theorem forall₂_similar_refl {n : ℕ} {w : Word} {ch : List CTree} (h : ∀ c ∈ ch, SimilarAt n w c c) :
    List.Forall₂ (SimilarAt n w) ch ch := by
  induction ch with
  | nil => exact .nil
  | cons c ch ih => exact .cons (h c List.mem_cons_self) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem forall₂_similar_trans {n : ℕ} {w : Word} :
    ∀ {l₁ l₂ l₃ : List CTree}, List.Forall₂ (SimilarAt n w) l₁ l₂ → List.Forall₂ (SimilarAt n w) l₂ l₃ →
      List.Forall₂ (SimilarAt n w) l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons a h, .cons b h' => .cons (a.trans b) (forall₂_similar_trans h h')

/-- The number of trees of a forest. -/
def forestLen : CForest → ℕ
  | .nil => 0
  | .cons _ rest => forestLen rest + 1

theorem forestApp_nil : ∀ cs : CForest, forestApp cs .nil = cs
  | .nil => rfl
  | .cons t rest => by simp only [forestApp, forestApp_nil rest]

/-- A normal form below a stack restacked onto another stack of the same number and string of strips. -/
theorem pushes_restack' {ps qs : StripStack} {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps T ch cu) (hl : qs.length = ps.length) (hs : SidesOK ps) (hs' : SidesOK qs)
    (hw : stackWord qs = stackWord ps) :
    ∃ (ch' : List CTree) (cu' : List (Word × List ℕ × List ℕ)), Pushes qs T ch' cu' ∧
      List.Forall₂ (SimilarAt ps.length (stackWord ps)) ch ch' := by
  obtain ⟨ch', cu', h', hsim⟩ := pushes_restack h ps [] qs (by simp) hl hs hs' hw
  exact ⟨ch', cu', by simpa using h', hsim⟩

/-- **A nonempty COPY child spliced into its parent**: the normal form of the parent with the child spliced in has the
chains of the old normal form, up to their outer strips. -/
theorem pushes_splice : ∀ (n : ℕ) (inner rest : CForest) (ps : StripStack) (ch : List CTree)
    (cu : List (Word × List ℕ × List ℕ)), forestLen inner ≤ n → inner ≠ .nil → SidesOK ps →
    Pushes ps (.copy (.cons (.copy inner) rest)) ch cu →
    ∃ (ch' : List CTree) (cu' : List (Word × List ℕ × List ℕ)), Pushes ps (.copy (forestApp inner rest)) ch' cu' ∧
      List.Forall₂ (SimilarAt ps.length (stackWord ps)) ch ch'
  | _, .nil, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | n, .cons i₁ inner', .nil, ps, ch, cu, _, _, hs, h => by
    cases h with
    | one _ _ _ _ h' =>
      rw [forestApp_nil]
      exact ⟨ch, cu, h', forall₂_similar_refl (pushes_shape h' hs)⟩
  | n, .cons i₁ .nil, .cons r₁ rest', ps, ch, cu, _, _, hs, h => by
    cases h with
    | cons _ _ _ _ bl chA chB cuA cuB hbl hA hB =>
      cases hA with
      | one _ _ _ _ hA' =>
        refine ⟨chA ++ chB, _, .cons ps i₁ r₁ rest' bl chA chB cuA cuB hbl hA' hB, ?_⟩
        exact forall₂_similar_refl (pushes_shape (.cons ps i₁ r₁ rest' bl chA chB cuA cuB hbl hA' hB) hs)
  | n + 1, .cons i₁ (.cons i₂ inner''), .cons r₁ rest', ps, ch, cu, hn, _, hs, h => by
    cases h with
    | cons _ _ _ _ bl chA chB cuA cuB hbl hA hB =>
      have hlt := hbl.length_eq
      have hsL := sidesOK_left hbl hs
      have hsR := sidesOK_right hbl hs
      cases hA with
      | cons _ _ _ _ bl₂ chA₁ chA₂ cuA₁ cuA₂ hbl₂ hA₁ hA₂ =>
        have hlt₂ := hbl₂.length_eq
        -- the first child, restacked onto the stack of the spliced parent
        obtain ⟨X₁, Y₁, hX₁, sX₁⟩ := pushes_restack' hA₁ (qs := stackLeft ps bl)
          (by rw [length_stackLeft _ _ hlt₂, length_stackLeft _ _ hlt])
          (sidesOK_left hbl₂ hsL) hsL (by rw [stackWord_left _ _ hlt₂])
        -- the rest of the old child and the old rest, as one COPY below the right stack
        let qs := stackRight ps bl
        have hql : qs.length = ps.length := length_stackRight _ _ hlt
        have hcan := canonBlock_forall₂ hsR
        obtain ⟨Z₁, W₁, hZ₁, sZ₁⟩ := pushes_restack' hA₂ (qs := stackLeft qs (canonBlock qs))
          (by rw [length_stackLeft _ _ hcan.length_eq, length_stackRight _ _ hlt₂, length_stackLeft _ _ hlt, hql])
          (sidesOK_right hbl₂ hsL) (sidesOK_left hcan hsR)
          (by rw [stackWord_left _ _ hcan.length_eq, stackWord_right _ _ hlt₂, stackWord_left _ _ hlt,
            stackWord_right _ _ hlt])
        obtain ⟨Z₂, W₂, hZ₂, sZ₂⟩ := pushes_restack' hB (qs := stackRight qs (canonBlock qs))
          (by rw [length_stackRight _ _ hcan.length_eq])
          hsR (sidesOK_right hcan hsR) (by rw [stackWord_right _ _ hcan.length_eq])
        have hmid : Pushes qs (.copy (.cons (.copy (.cons i₂ inner'')) (.cons r₁ rest'))) (Z₁ ++ Z₂) _ :=
          .cons qs _ r₁ rest' (canonBlock qs) Z₁ Z₂ W₁ W₂ hcan hZ₁ hZ₂
        obtain ⟨V, U, hV, sV⟩ := pushes_splice n (.cons i₂ inner'') (.cons r₁ rest') qs (Z₁ ++ Z₂) _
          (by simp only [forestLen] at hn ⊢; omega) (by simp) hsR hmid
        refine ⟨X₁ ++ V, Y₁ ++ cupBlock ps bl :: U, ?_, ?_⟩
        · simp only [forestApp] at hV ⊢
          exact .cons ps i₁ i₂ (forestApp inner'' (.cons r₁ rest')) bl X₁ V Y₁ U hbl hX₁ hV
        rw [length_stackLeft _ _ hlt₂, length_stackLeft _ _ hlt, stackWord_left _ _ hlt₂, stackWord_left _ _ hlt]
          at sX₁
        rw [length_stackRight _ _ hlt₂, length_stackLeft _ _ hlt, stackWord_right _ _ hlt₂,
          stackWord_left _ _ hlt] at sZ₁
        rw [length_stackRight _ _ hlt, stackWord_right _ _ hlt] at sZ₂
        rw [hql, show stackWord qs = stackWord ps from stackWord_right _ _ hlt] at sV
        rw [List.append_assoc]
        exact forall₂_append' sX₁ (forall₂_similar_trans (forall₂_append' sZ₁ sZ₂) sV)
  | 0, .cons _ (.cons _ _), .cons _ _, _, _, _, hn, _, _, _ => by
    simp [forestLen] at hn

end SymPlGH.Paper.Section14Record
