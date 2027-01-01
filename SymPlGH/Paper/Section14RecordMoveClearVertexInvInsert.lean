module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvRot
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFold

/-!
# The cups inserted into a reading (proof of Theorem 14.10, `Clearing`; Lemma 14.23, `Boxes`)

A reading after the clearing spells a list of atoms (`Spell`): each item a run of letter atoms, gaps between. When the
cups stand at the gaps (`Cupped`), the cups of the gaps (`atomCups`, at the letters where `secCups` places them)
inserted one after the other into the letters of the old atoms give the letters of all atoms (`insW_atoms`), which are
the letters of the new items. On the target items of a content whose items stand at the old atoms, the cups fit one
after the other at item boundaries (`chainFits_atoms`), and the items with the cups inserted stand at the new items
(`spell_chunks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The cups of a list of atoms -/

/-- **The cups of a list of atoms**, counted from the letter `n`: at a gap with the node `P`, the letter where the cup
of `P` begins (the last `|P|` letters before the gap). -/
def atomCups (ws : WordProgram) : List CAtom → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | .gapM (some P) :: A, n => (n - (ws.word P).length, P) :: atomCups ws A n
  | a :: A, n => atomCups ws A (n + (a.word ws).length)

theorem atomCups_letters (ws : WordProgram) : ∀ (ch A : List CAtom) (n : ℕ), (∀ a ∈ ch, a.IsLetter) →
    atomCups ws (ch ++ A) n = atomCups ws A (n + (atomsWord ws ch).length)
  | [], A, n, _ => by simp [atomsWord]
  | a :: ch, A, n, h => by
    have ha := h a List.mem_cons_self
    have ih := atomCups_letters ws ch A (n + (a.word ws).length) fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases a with
    | gapM g => exact absurd ha (by simp [CAtom.IsLetter])
    | corner c => exact absurd ha (by simp [CAtom.IsLetter])
    | old it inv => simp only [List.cons_append, atomCups, ih, atomsWord, List.flatMap_cons, List.length_append]; ring_nf
    | cupA P => simp only [List.cons_append, atomCups, ih, atomsWord, List.flatMap_cons, List.length_append]; ring_nf
    | cupB P => simp only [List.cons_append, atomCups, ih, atomsWord, List.flatMap_cons, List.length_append]; ring_nf

theorem length_itemWordS (ws : WordProgram) (it : RItem) (inv : Bool) :
    (itemWordS ws it inv).length = (ws.word it.node).length := by
  unfold itemWordS
  split <;> simp [crossWord, Decision.Even.Open.length_dualWord] <;> split <;>
    simp [Decision.Even.Open.length_dualWord]

/-- **The cups of a contour are the cups of its atoms.** -/
theorem TA.secCups_eq {ws : WordProgram} : ∀ {T : List CTok} {A : List CAtom}, TA ws T A → ∀ n,
    Section14Record.secCups ws T n = atomCups ws A n
  | _, _, .nil, _ => rfl
  | _, _, .item it ch T A hw hl h, n => by
    rw [Section14Record.secCups, atomCups_letters ws ch A n hl, ← hw, length_itemWordS]
    exact h.secCups_eq _
  | _, _, .corner c T A h, n => by
    simp [Section14Record.secCups, atomCups, h.secCups_eq n, CAtom.word]
  | _, _, .gap none T A h, n => by
    simp [Section14Record.secCups, atomCups, h.secCups_eq n, CAtom.word]
  | _, _, .gap (some P) T A h, n => by
    rw [Section14Record.secCups, atomCups, h.secCups_eq]

/-- With the cups at the gaps, the cups move with the letter they are counted from. -/
theorem Cupped.atomCups_shift (ws : WordProgram) : ∀ {A : List CAtom}, Cupped A → ∀ n m,
    atomCups ws A (n + m) = (atomCups ws A n).map fun c => (c.1 + m, c.2)
  | _, .nil, _, _ => rfl
  | _, .old it inv A h, n, m => by
    simp only [atomCups]; rw [Nat.add_right_comm n m]; exact h.atomCups_shift ws _ _
  | _, .corner c A h, n, m => by
    simp only [atomCups]; rw [Nat.add_right_comm n m]; exact h.atomCups_shift ws _ _
  | _, .gapNone A h, n, m => by
    simp only [atomCups]; rw [Nat.add_right_comm n m]; exact h.atomCups_shift ws _ _
  | _, .cup P A h, n, m => by
    simp only [atomCups, CAtom.word, List.map_cons]
    rw [show n + m + (ws.word P).length + (WordNode.dualWord (ws.word P)).length =
      n + (ws.word P).length + (WordNode.dualWord (ws.word P)).length + m by omega, h.atomCups_shift ws _ _]
    congr 1
    simp only [Prod.mk.injEq, and_true]
    omega

theorem atomCups_append (ws : WordProgram) : ∀ (A B : List CAtom) (n : ℕ),
    atomCups ws (A ++ B) n = atomCups ws A n ++ atomCups ws B (n + (atomsWord ws A).length)
  | [], B, n => by simp [atomCups, atomsWord]
  | .gapM (some P) :: A, B, n => by
    simp only [List.cons_append, atomCups, atomCups_append ws A B n, List.cons_append]
    simp [atomsWord, CAtom.word]
  | .gapM none :: A, B, n => by
    simp only [List.cons_append, atomCups, atomCups_append ws A B, CAtom.word]
    simp [atomsWord, CAtom.word]
  | .old it inv :: A, B, n => by
    simp only [List.cons_append, atomCups, atomCups_append ws A B]
    simp [atomsWord, Nat.add_assoc]
  | .cupA P :: A, B, n => by
    simp only [List.cons_append, atomCups, atomCups_append ws A B]
    simp [atomsWord, Nat.add_assoc]
  | .cupB P :: A, B, n => by
    simp only [List.cons_append, atomCups, atomCups_append ws A B]
    simp [atomsWord, Nat.add_assoc]
  | .corner c :: A, B, n => by
    simp only [List.cons_append, atomCups, atomCups_append ws A B]
    simp [atomsWord, CAtom.word]

/-! ## The letters with the cups inserted -/

/-- The cups inserted one after the other into a word. -/
def insW (ws : WordProgram) : List (ℕ × ℕ) → Word → Word
  | [], w => w
  | c :: C, w => insW ws C (w.take c.1 ++ (ws.word c.2 ++ WordNode.dualWord (ws.word c.2)) ++ w.drop c.1)

theorem insCups_tgt (ws : WordProgram) : ∀ (C : List (ℕ × ℕ)) (v : NVal), (insCups ws C v).tgt = insW ws C v.tgt
  | [], _ => rfl
  | c :: C, v => by rw [insCups, insW, insCups_tgt ws C]; rfl

/-- **The cups at the gaps inserted into the letters of the old atoms give the letters of all atoms.** -/
theorem Cupped.insW_atoms (ws : WordProgram) : ∀ {A : List CAtom}, Cupped A → ∀ (Wp Ws : Word),
    insW ws (atomCups ws A Wp.length) (Wp ++ atomsWord ws (cleanA A) ++ Ws) = Wp ++ atomsWord ws A ++ Ws
  | _, .nil, Wp, Ws => by simp [atomCups, insW, cleanA, atomsWord]
  | _, .old it inv A h, Wp, Ws => by
    have ih := h.insW_atoms ws (Wp ++ itemWordS ws it inv) Ws
    simp only [List.length_append] at ih
    simp only [atomCups, cleanA, List.filter_cons, CAtom.kept, ite_true, atomsWord, List.flatMap_cons,
      CAtom.word] at ih ⊢
    simpa [List.append_assoc] using ih
  | _, .corner c A h, Wp, Ws => by
    have ih := h.insW_atoms ws Wp Ws
    simp only [atomCups, cleanA, List.filter_cons, CAtom.kept, ite_true, atomsWord, List.flatMap_cons,
      CAtom.word, List.length_nil, Nat.add_zero, List.nil_append] at ih ⊢
    exact ih
  | _, .gapNone A h, Wp, Ws => by
    have ih := h.insW_atoms ws Wp Ws
    simp only [atomCups, cleanA, List.filter_cons, CAtom.kept, Bool.false_eq_true, ite_false, atomsWord,
      List.flatMap_cons, CAtom.word, List.length_nil, Nat.add_zero, List.nil_append] at ih ⊢
    exact ih
  | _, .cup P A h, Wp, Ws => by
    have ih := h.insW_atoms ws (Wp ++ (ws.word P ++ WordNode.dualWord (ws.word P))) Ws
    simp only [atomCups, cleanA, List.filter_cons, CAtom.kept, Bool.false_eq_true, ite_false, atomsWord,
      List.flatMap_cons, CAtom.word, List.length_append, List.length_nil, Nat.add_zero, List.nil_append,
      Nat.add_sub_cancel] at ih ⊢
    rw [insW]
    have e₁ : (Wp ++ List.flatMap (CAtom.word ws) (List.filter CAtom.kept A) ++ Ws).take Wp.length = Wp := by
      simp [List.append_assoc]
    have e₂ : (Wp ++ List.flatMap (CAtom.word ws) (List.filter CAtom.kept A) ++ Ws).drop Wp.length =
        List.flatMap (CAtom.word ws) (List.filter CAtom.kept A) ++ Ws := by
      simp [List.append_assoc]
    rw [e₁, e₂, show Wp.length + (ws.word P).length + (WordNode.dualWord (ws.word P)).length =
      Wp.length + ((ws.word P).length + (WordNode.dualWord (ws.word P)).length) by omega]
    simpa [List.append_assoc] using ih

/-! ## Spelling a reading -/

/-- **A list of items spells a list of atoms**: each item, with the letters `w`, a run of letter atoms; gaps
between. -/
inductive Spell (ws : WordProgram) (w : RItem → Word) : List RItem → List CAtom → Prop
  | nil : Spell ws w [] []
  | gap (g : Option ℕ) (N : List RItem) (A : List CAtom) : Spell ws w N A → Spell ws w N (.gapM g :: A)
  | item (it : RItem) (ch : List CAtom) (N : List RItem) (A : List CAtom) :
      w it = atomsWord ws ch → (∀ a ∈ ch, a.IsLetter) → Spell ws w N A → Spell ws w (it :: N) (ch ++ A)

theorem Spell.append {ws : WordProgram} {w : RItem → Word} : ∀ {N₁ N₂ : List RItem} {A₁ A₂ : List CAtom},
    Spell ws w N₁ A₁ → Spell ws w N₂ A₂ → Spell ws w (N₁ ++ N₂) (A₁ ++ A₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .gap g N A h₁, h => .gap g _ _ (h₁.append h)
  | _, _, _, _, .item it ch N A hw hl h₁, h => by
    rw [List.cons_append, List.append_assoc]; exact .item it ch _ _ hw hl (h₁.append h)

theorem Spell.congr {ws : WordProgram} {w w' : RItem → Word} : ∀ {N : List RItem} {A : List CAtom},
    Spell ws w N A → (∀ it ∈ N, w' it = w it) → Spell ws w' N A
  | _, _, .nil, _ => .nil
  | _, _, .gap g N A h, hw => .gap g _ _ (h.congr hw)
  | _, _, .item it ch N A he hl h, hw => .item it ch _ _ ((hw it List.mem_cons_self).trans he) hl
      (h.congr fun i hi => hw i (List.mem_cons_of_mem _ hi))

/-- **The letters of the atoms are the letters of the items.** -/
theorem Spell.atomsWord_eq {ws : WordProgram} {w : RItem → Word} : ∀ {N : List RItem} {A : List CAtom},
    Spell ws w N A → Section14Record.atomsWord ws A = N.flatMap w
  | _, _, .nil => rfl
  | _, _, .gap g N A h => by
    rw [← h.atomsWord_eq]; simp [Section14Record.atomsWord, CAtom.word]
  | _, _, .item it ch N A hw hl h => by
    rw [atomsWord_append, h.atomsWord_eq, List.flatMap_cons, hw]

/-- **A contour without corners spells its atoms as a reading.** -/
theorem TA.spell {ws : WordProgram} : ∀ {T : List CTok} {A : List CAtom}, TA ws T A →
    (∀ t ∈ T, t.notCorner = true) → Spell ws (fun it => itemWordS ws it false) (secItems T) A
  | _, _, .nil, _ => .nil
  | _, _, .item it ch T A hw hl h, hc => by
    have ih := h.spell fun t ht => hc t (List.mem_cons_of_mem _ ht)
    simpa [secItems] using Spell.item it ch _ _ hw hl ih
  | _, _, .corner c T A h, hc => absurd (hc _ List.mem_cons_self) (by simp [CTok.notCorner])
  | _, _, .gap g T A h, hc => by
    have ih := h.spell fun t ht => hc t (List.mem_cons_of_mem _ ht)
    simpa [secItems] using Spell.gap g _ _ ih

/-! ## The items of a content with the cups inserted -/

/-- **The items of the letter atoms**: the items `its` of the old atoms in order, and the node of the cup and its
dual at its two halves. -/
def expandIts : List CAtom → List (List Item) → List (List Item)
  | [], _ => []
  | .old _ _ :: A, l :: ls => l :: expandIts A ls
  | .old _ _ :: _, [] => []
  | .cupA P :: A, ls => [.node P false] :: expandIts A ls
  | .cupB P :: A, ls => [.node P true] :: expandIts A ls
  | .gapM _ :: A, ls => expandIts A ls
  | .corner _ :: A, ls => expandIts A ls

/-- Items with letters. -/
def NonemptyItems (ws : WordProgram) (l : List Item) : Prop := ∀ it ∈ l, it.word ws ≠ []

theorem splitItems_boundary (ws : WordProgram) : ∀ (X Y : List Item), NonemptyItems ws X →
    splitItems ws (itemsWord ws X).length (X ++ Y) = some (X, Y)
  | [], [], _ => by simp [splitItems, itemsWord]
  | [], it :: Y, _ => by simp [splitItems, itemsWord]
  | it :: X, Y, h => by
    have hit := h it List.mem_cons_self
    have ih := splitItems_boundary ws X Y fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hpos : (it.word ws).length ≠ 0 := by simpa using hit
    simp only [List.cons_append, splitItems, itemsWord, List.flatMap_cons, List.length_append]
    rw [if_neg (by omega), if_pos (by omega), show (it.word ws).length + (X.flatMap (Item.word ws)).length -
      (it.word ws).length = (itemsWord ws X).length by simp [itemsWord]]
    rw [ih]; rfl

/-- The lengths of the items at the old atoms. -/
abbrev ItsFit (ws : WordProgram) (A : List CAtom) (its : List (List Item)) : Prop :=
  List.Forall₂ (fun (a : CAtom) (l : List Item) => (itemsWord ws l).length = (a.word ws).length) (cleanA A) its

theorem nonempty_append {ws : WordProgram} {X Y : List Item} (hX : NonemptyItems ws X) (hY : NonemptyItems ws Y) :
    NonemptyItems ws (X ++ Y) := by
  intro it hit; rcases List.mem_append.mp hit with h | h
  · exact hX it h
  · exact hY it h

/-- **The cups at the gaps fit the items of a content one after the other**, at item boundaries, and give the items
of the letter atoms. -/
theorem Cupped.chainFits_atoms (ws : WordProgram) (letters : List ℕ) : ∀ {A : List CAtom}, Cupped A →
    (∀ a ∈ A, a.isCorner = false) →
    (∀ P, .cupA P ∈ A → P < ws.length ∧ MagicBlocks.OnWord letters (ws.word P) ∧ ws.word P ≠ []) →
    ∀ (Ip : List Item) (its : List (List Item)) (Is : List Item), ItsFit ws A its → NonemptyItems ws Ip →
      (∀ l ∈ its, NonemptyItems ws l) →
      ChainFits ws letters (Ip ++ its.flatten ++ Is) (atomCups ws A (itemsWord ws Ip).length) ∧
        chainItems ws (Ip ++ its.flatten ++ Is) (atomCups ws A (itemsWord ws Ip).length) =
          Ip ++ (expandIts A its).flatten ++ Is
  | _, .nil, _, _, Ip, its, Is, hf, _, _ => by
    cases hf
    exact ⟨trivial, by simp [atomCups, chainItems, expandIts]⟩
  | _, .old it inv A h, hc, hP, Ip, its, Is, hf, hIp, hits => by
    cases hf with
    | cons hl hf' =>
      rename_i l ls
      have ih := h.chainFits_atoms ws letters (fun a ha => hc a (List.mem_cons_of_mem _ ha))
        (fun P hm => hP P (List.mem_cons_of_mem _ hm)) (Ip ++ l) ls Is hf'
        (nonempty_append hIp (hits l List.mem_cons_self)) (fun l' hl' => hits l' (List.mem_cons_of_mem _ hl'))
      have e : (itemsWord ws (Ip ++ l)).length = (itemsWord ws Ip).length + (CAtom.word ws (.old it inv)).length := by
        rw [← hl]; simp [itemsWord]
      simp only [atomCups, ← e, List.flatten_cons, expandIts]
      simpa [List.append_assoc] using ih
  | _, .corner c A h, hc, _, _, _, _, _, _, _ => absurd (hc _ List.mem_cons_self) (by simp [CAtom.isCorner])
  | _, .gapNone A h, hc, hP, Ip, its, Is, hf, hIp, hits => by
    have ih := h.chainFits_atoms ws letters (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun P hm => hP P (List.mem_cons_of_mem _ hm)) Ip its Is hf hIp hits
    simpa [atomCups, CAtom.word, expandIts] using ih
  | _, .cup P A h, hc, hP, Ip, its, Is, hf, hIp, hits => by
    obtain ⟨hp, hon, hne⟩ := hP P List.mem_cons_self
    have hcup : NonemptyItems ws [.node P false, .node P true] := by
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · simpa [Item.word] using hne
      · simpa [Item.word, WordNode.dualWord] using hne
    have ih := h.chainFits_atoms ws letters (fun a ha => hc a (by simp [ha]))
      (fun P' hm => hP P' (by simp [hm])) (Ip ++ [.node P false, .node P true]) its Is hf
      (nonempty_append hIp hcup) hits
    have e : (itemsWord ws (Ip ++ [.node P false, .node P true])).length =
        (itemsWord ws Ip).length + (ws.word P).length + (WordNode.dualWord (ws.word P)).length := by
      simp [itemsWord, Item.word, Nat.add_assoc]
    have hsp := splitItems_boundary ws Ip (its.flatten ++ Is) hIp
    have e₂ : (itemsWord ws Ip).length + (ws.word P).length - (ws.word P).length = (itemsWord ws Ip).length := by
      omega
    simp only [atomCups, CAtom.word, e₂]
    rw [← e]
    refine ⟨⟨hp, hon, _, by rw [List.append_assoc]; exact hsp, ?_⟩, ?_⟩
    · simpa [List.append_assoc] using ih.1
    · simp only [chainItems]
      rw [List.append_assoc, hsp]
      simpa [List.append_assoc, expandIts] using ih.2

theorem cvForall₂_split {α β : Type} {R : α → β → Prop} : ∀ {l₁ l₂ : List α} {m : List β}, List.Forall₂ R (l₁ ++ l₂) m →
    ∃ m₁ m₂, m = m₁ ++ m₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], _, m, h => ⟨[], m, rfl, .nil, h⟩
  | a :: l₁, l₂, m, h => by
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨m₁, m₂, rfl, a₁, a₂⟩ := cvForall₂_split h₂
      exact ⟨_ :: m₁, m₂, rfl, .cons h₁ a₁, a₂⟩

theorem expandIts_letters (ws : WordProgram) : ∀ (ch A : List CAtom) (its₁ its₂ : List (List Item)),
    (∀ a ∈ ch, a.IsLetter) → ItsFit ws ch its₁ →
    expandIts (ch ++ A) (its₁ ++ its₂) = expandIts ch its₁ ++ expandIts A its₂ ∧
      (itemsWord ws (expandIts ch its₁).flatten).length = (atomsWord ws ch).length
  | [], A, its₁, its₂, _, hf => by cases hf; simp [expandIts, atomsWord, itemsWord]
  | a :: ch, A, its₁, its₂, hl, hf => by
    have hl' : ∀ b ∈ ch, b.IsLetter := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    cases a with
    | gapM g => exact absurd (hl _ List.mem_cons_self) (by simp [CAtom.IsLetter])
    | corner c => exact absurd (hl _ List.mem_cons_self) (by simp [CAtom.IsLetter])
    | old it inv =>
      simp only [ItsFit, cleanA, List.filter_cons, CAtom.kept, ite_true] at hf
      cases hf with
      | cons h₁ h₂ =>
        rename_i l ls
        obtain ⟨ih₁, ih₂⟩ := expandIts_letters ws ch A ls its₂ hl' h₂
        refine ⟨by simp [expandIts, ih₁], ?_⟩
        simp only [expandIts, List.flatten_cons]
        simp only [itemsWord, List.flatMap_append, List.length_append] at ih₂ h₁ ⊢
        rw [ih₂, h₁]; simp [atomsWord]
    | cupA P =>
      have hf' : ItsFit ws ch its₁ := by simpa [ItsFit, cleanA, List.filter_cons, CAtom.kept] using hf
      obtain ⟨ih₁, ih₂⟩ := expandIts_letters ws ch A its₁ its₂ hl' hf'
      refine ⟨by simp [expandIts, ih₁], ?_⟩
      simp only [expandIts, List.flatten_cons]
      simp only [itemsWord, List.flatMap_append, List.length_append] at ih₂ ⊢
      rw [ih₂]; simp [atomsWord, Item.word, CAtom.word]
    | cupB P =>
      have hf' : ItsFit ws ch its₁ := by simpa [ItsFit, cleanA, List.filter_cons, CAtom.kept] using hf
      obtain ⟨ih₁, ih₂⟩ := expandIts_letters ws ch A its₁ its₂ hl' hf'
      refine ⟨by simp [expandIts, ih₁], ?_⟩
      simp only [expandIts, List.flatten_cons]
      simp only [itemsWord, List.flatMap_append, List.length_append] at ih₂ ⊢
      rw [ih₂]; simp [atomsWord, Item.word, CAtom.word]

/-- **The items with the cups inserted stand at the new items**: they are cut, item by item of the reading, into lists
with the lengths of the strings of the new items. -/
theorem Spell.chunks {ws : WordProgram} {w : RItem → Word} : ∀ {N : List RItem} {A : List CAtom},
    Spell ws w N A → ∀ its : List (List Item), ItsFit ws A its →
      ∃ chunks : List (List Item), List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord ws l).length = (w it).length) N chunks ∧ chunks.flatten = (expandIts A its).flatten
  | _, _, .nil, its, hf => by cases hf; exact ⟨[], .nil, by simp [expandIts]⟩
  | _, _, .gap g N A h, its, hf => by
    have hf' : ItsFit ws A its := by simpa [ItsFit, cleanA, List.filter_cons, CAtom.kept] using hf
    obtain ⟨chunks, h₁, h₂⟩ := h.chunks its hf'
    exact ⟨chunks, h₁, by simpa [expandIts] using h₂⟩
  | _, _, .item it ch N A hw hl h, its, hf => by
    rw [ItsFit, cleanA_append] at hf
    obtain ⟨its₁, its₂, rfl, hf₁, hf₂⟩ := cvForall₂_split hf
    obtain ⟨e₁, e₂⟩ := expandIts_letters ws ch A its₁ its₂ hl hf₁
    obtain ⟨chunks, h₁, h₂⟩ := h.chunks its₂ hf₂
    refine ⟨(expandIts ch its₁).flatten :: chunks, .cons (by rw [e₂, hw]) h₁, ?_⟩
    rw [e₁, List.flatten_append, List.flatten_cons, h₂]

end SymPlGH.Paper.Section14Record
