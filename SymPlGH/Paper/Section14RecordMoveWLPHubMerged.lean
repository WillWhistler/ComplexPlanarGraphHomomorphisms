module

public import SymPlGH.Paper.Section14RecordMoveWLPHubTree
public import SymPlGH.Paper.Section14RecordNormMerged
public import SymPlGH.Paper.Section14RecordMoveWBBareMerged

/-!
# The structure of the tree of the hub after the move (Lemma 14.11)

The tree of the hub in the record has the structure of the cleaned tree of the hub in the state (`CTree.Merged`).
Before the move both are equality tensors whose first leg is the leg of `P_z`; that leg is never spliced, so the
further legs have the structure of the cleaned further legs of the state, and these are not empty
(`hub_merged_split`). After the move the readout of (B2) takes the place of the leg of `P_z`
(`hub_merged_readout`), or, without displacement wire, the further legs stand alone (`hub_merged_bare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open (CTree CForest OpenKit)

theorem mergedF_cons_inv {a B : CTree} {as BS : CForest} (h : CForest.MergedF (.cons a as) (.cons B BS))
    (hB : ¬ CTree.IsCopy B) : CTree.Merged a B ∧ CForest.MergedF as BS := by
  cases h with
  | cons _ _ _ _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | splice _ inner rest _ _ => exact absurd trivial hB

theorem CForest.clean_cons_of_not_empty {A : CTree} (G : CForest) (hA : A.clean.isEmptyCopy = false) :
    (CForest.cons A G).clean = .cons A.clean G.clean := by
  simp [CForest.clean, hA]

/-- **The further legs of the hub before the move**: their structure, and they are not empty. -/
theorem hub_merged_split {A A' : CTree} {G thC : CForest} (hAc : ¬ CTree.IsCopy A.clean)
    (hAe : A.clean.isEmptyCopy = false)
    (h : CTree.Merged (.copy (.cons A' thC)) (CTree.copy (.cons A G)).clean) :
    G.clean ≠ .nil ∧ CTree.Merged A' A.clean ∧ CForest.MergedF thC G.clean := by
  rw [CTree.clean_copy, CForest.clean_cons_of_not_empty G hAe] at h
  cases hG : G.clean with
  | nil =>
    rw [hG] at h
    obtain ⟨CS, e, -⟩ := merged_copy_inv h
    exact absurd (e ▸ trivial : CTree.IsCopy (CForest.collapse (.cons A.clean .nil))) hAc
  | cons T rest =>
    rw [hG] at h
    obtain ⟨CS, e, hm⟩ := merged_copy_inv h
    simp only [CForest.collapse, CTree.copy.injEq] at e
    subst e
    exact ⟨by simp, mergedF_cons_inv hm hAc⟩

/-- **The hub after the move, with the readout of (B2).** -/
theorem hub_merged_readout {G thC : CForest} (k : ℕ) (n : List ℕ) (hne : G.clean ≠ .nil)
    (h : CForest.MergedF thC G.clean) :
    CTree.Merged (.copy (.cons (.decoder k n) thC)) (CTree.copy (.cons (.decoder k n) G)).clean := by
  rw [CTree.clean_copy, CForest.clean_cons_of_not_empty G rfl]
  cases hG : G.clean with
  | nil => exact absurd hG hne
  | cons T rest =>
    rw [hG] at h
    exact .copy _ _ (.cons _ _ _ _ (.decoder k n) h)

/-- **The hub after the move, without displacement wire**: the further legs alone, one leg standing for the tensor. -/
theorem hub_merged_bare {G : CForest} (th : RForest) (ws : WordProgram) (nm : Naming) (hne : G.clean ≠ .nil)
    (hnot : ∀ t ∈ (th.toCForest ws nm).toList, ¬ CTree.IsCopy t)
    (h : CForest.MergedF (th.toCForest ws nm) G.clean) :
    CTree.Merged ((hubAfter none th).toCTree ws nm) (CTree.copy G).clean := by
  rw [CTree.clean_copy]
  have hNE := CForest.noEmpty_clean G
  cases th with
  | nil =>
    exact absurd (mergedF_nil_left h) hne
  | cons t rest =>
    cases rest with
    | nil =>
      -- one further leg: the record tree is that leg
      have ht : ¬ CTree.IsCopy (t.toCTree ws nm) := hnot _ (by simp [RForest.toCForest, CForest.toList])
      have hf := CForest.MergedF.flat h
      simp only [RForest.toCForest, CForest.flat, CTree.flatT_of_not_copy ht, List.append_nil] at hf
      have hc := CTree.flatT_collapse G.clean
      obtain ⟨T₀, hT₀, hm⟩ := forall₂_singleton_right (hf.flip)
      have hcol : ¬ CTree.IsCopy (CForest.collapse G.clean) := by
        intro hcopy
        have hNET : CTree.NoEmptyT (CForest.collapse G.clean) := by
          cases hG : G.clean with
          | nil => exact absurd hG hne
          | cons T r =>
            cases r with
            | nil => rw [hG] at hNE; exact hNE.1
            | cons T' r' =>
              rw [hG] at hNE
              exact ⟨by simp [CForest.toList], hNE⟩
        have := (CTree.flatT_length _ hNET).2 hcopy
        rw [hc, hT₀] at this
        simp at this
      rw [CTree.flatT_of_not_copy hcol] at hc
      rw [hT₀] at hc
      have e : CForest.collapse G.clean = T₀ := by simpa using hc
      show CTree.Merged (t.toCTree ws nm) _
      rw [e]
      exact hm
    | cons u rest' =>
      show CTree.Merged (.copy (RForest.toCForest ws nm (.cons t (.cons u rest')))) _
      cases hG : G.clean with
      | nil => exact absurd hG hne
      | cons T r =>
        rw [hG] at h
        cases r with
        | nil =>
          simp only [CForest.collapse]
          cases h with
          | cons _ _ _ _ _ h₂ =>
            simp only [RForest.toCForest] at h₂
            exact absurd (mergedF_nil_right h₂) (by simp)
          | splice _ inner _ _ h₂ =>
            rw [forestApp_nil_norm] at h₂
            exact .copy _ _ h₂
        | cons T' r' =>
          exact .copy _ _ h

/-! ## Matching from the structure -/

/-- **A record tree with the structure of the cleaned state tree matches it.** -/
theorem CTree.Merged.matches (Kt : OpenKit) (s : Bool) {T t : CTree} (h : CTree.Merged t T.clean) :
    CTree.Matches Kt s T t := by
  refine ⟨CTree.Agrees.trans ?_ (h.agrees Kt s), h⟩
  exact ⟨(CTree.items_clean T).symm, (CTree.word_clean (Kt.strand s) T).symm,
    fun p hp κ ℓ => (CTree.val_clean (Kt.strand s) T p hp κ ℓ).symm⟩

/-! ## The stack of the hub is the crossing -/

theorem ostackOn_eq (t : CTree) : ∀ ps : StripStack, SymPlGH.Decision.Even.Open.stackOn ps t = stackOn ps t
  | [] => rfl
  | (W, a, b) :: ps => by
    simp only [SymPlGH.Decision.Even.Open.stackOn, stackOn]
    rw [ostackOn_eq t ps]

theorem ostackWord_eq : ∀ ps : StripStack, SymPlGH.Decision.Even.Open.stackWord ps = stackWord ps
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [stackWord, ← ostackWord_eq ps]
    simp [SymPlGH.Decision.Even.Open.stackWord]

theorem stackFirst_eq : ∀ ps : StripStack, SymPlGH.Decision.Even.Open.stackFirst ps = stackA ps
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [stackA, ← stackFirst_eq ps]
    simp [SymPlGH.Decision.Even.Open.stackFirst]

theorem stackSecond_eq : ∀ ps : StripStack, SymPlGH.Decision.Even.Open.stackSecond ps = stackB ps
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [stackB, ← stackSecond_eq ps]
    simp [SymPlGH.Decision.Even.Open.stackSecond]

theorem stackOn_leaf_inj {k k' : ℕ} : ∀ {ps qs : StripStack},
    stackOn ps (.leaf k) = stackOn qs (.leaf k') → ps = qs ∧ k = k'
  | [], [], h => by simp only [stackOn, CTree.leaf.injEq] at h; exact ⟨rfl, h⟩
  | [], (_, _, _) :: _, h => by simp [stackOn] at h
  | (_, _, _) :: _, [], h => by simp [stackOn] at h
  | (W, a, b) :: ps, (W', a', b') :: qs, h => by
    simp only [stackOn, CTree.strip.injEq] at h
    obtain ⟨e₁, e₂, e₃, e₄⟩ := h
    obtain ⟨e₅, e₆⟩ := stackOn_leaf_inj e₄
    subst e₁ e₂ e₃ e₅
    exact ⟨rfl, e₆⟩

/-- The stack without its empty strips. -/
def cleanStack (ps : StripStack) : StripStack :=
  ps.filter fun x => !(decide (x.1 = [] ∧ x.2.1 = [] ∧ x.2.2 = []))

/-- **A stack on a leaf, cleaned**, is the stack without its empty strips. -/
theorem CTree.clean_ostack_leaf (k : ℕ) : ∀ ps : StripStack,
    (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k)).clean =
      SymPlGH.Decision.Even.Open.stackOn (cleanStack ps) (.leaf k)
  | [] => rfl
  | (W, a, b) :: ps => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [SymPlGH.Decision.Even.Open.stackOn, CTree.clean_strip_nil, CTree.clean_ostack_leaf k ps,
        cleanStack, List.filter_cons]
      simp
    · simp only [SymPlGH.Decision.Even.Open.stackOn, CTree.clean_strip _ h, CTree.clean_ostack_leaf k ps,
        cleanStack, List.filter_cons]
      simp [h, SymPlGH.Decision.Even.Open.stackOn]

theorem cleanStack_word : ∀ ps : StripStack,
    SymPlGH.Decision.Even.Open.stackWord (cleanStack ps) = SymPlGH.Decision.Even.Open.stackWord ps
  | [] => rfl
  | (W, a, b) :: ps => by
    have ih := cleanStack_word ps
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [cleanStack, List.filter_cons] at ih ⊢
      simp only [and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ⊢
      rw [ih]; simp [SymPlGH.Decision.Even.Open.stackWord]
    · simp only [cleanStack, List.filter_cons] at ih ⊢
      simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      simp only [SymPlGH.Decision.Even.Open.stackWord, List.map_cons, List.reverse_cons, List.flatten_append] at ih ⊢
      rw [ih]

theorem cleanStack_first : ∀ ps : StripStack,
    SymPlGH.Decision.Even.Open.stackFirst (cleanStack ps) = SymPlGH.Decision.Even.Open.stackFirst ps
  | [] => rfl
  | (W, a, b) :: ps => by
    have ih := cleanStack_first ps
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [cleanStack, List.filter_cons] at ih ⊢
      simp only [and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ⊢
      rw [ih]; simp [SymPlGH.Decision.Even.Open.stackFirst]
    · simp only [cleanStack, List.filter_cons] at ih ⊢
      simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      simp only [SymPlGH.Decision.Even.Open.stackFirst, List.map_cons, List.flatten_cons] at ih ⊢
      rw [ih]

theorem cleanStack_second : ∀ ps : StripStack,
    SymPlGH.Decision.Even.Open.stackSecond (cleanStack ps) = SymPlGH.Decision.Even.Open.stackSecond ps
  | [] => rfl
  | (W, a, b) :: ps => by
    have ih := cleanStack_second ps
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [cleanStack, List.filter_cons] at ih ⊢
      simp only [and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ⊢
      rw [ih]; simp [SymPlGH.Decision.Even.Open.stackSecond]
    · simp only [cleanStack, List.filter_cons] at ih ⊢
      simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      simp only [SymPlGH.Decision.Even.Open.stackSecond, List.map_cons, List.reverse_cons,
        List.flatten_append] at ih ⊢
      rw [ih]

theorem ostack_leaf_not_copy (k : ℕ) : ∀ ps : StripStack,
    ¬ CTree.IsCopy (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k))
  | [] => id
  | (_, _, _) :: _ => id

/-- **The first leg of the hub is the crossing by `U`**: the corner names agree and the stack is the crossing. -/
theorem hub_first_cross {ws : WordProgram} {nm : Naming} {U : Option (ℕ × ℕ × Bool)} {cz Pi : ℕ}
    {ps : StripStack} (h : CTree.Merged ((hubFirst U cz).toCTree ws nm)
      (SymPlGH.Decision.Even.Open.stackOn ps (.leaf Pi))) :
    Pi = cz ∧ StackIsCrossing ws nm ps U := by
  rw [ostackOn_eq] at h
  cases U with
  | none =>
    have e := merged_leaf_inv (show CTree.Merged (.leaf cz) _ from h)
    rcases ps with _ | ⟨⟨W, a, b⟩, ps⟩
    · simp only [stackOn, CTree.leaf.injEq] at e
      exact ⟨e, rfl, rfl, rfl⟩
    · simp [stackOn] at e
  | some u =>
    obtain ⟨k, p, inv⟩ := u
    obtain ⟨P, C, e, hW, ha, hb, -, -, hC⟩ := merged_strip_inv (show CTree.Merged
      (.strip (crossWord ws p inv) (names nm k nearSide 0 (crossWord ws p inv).length)
        (names nm k farSide 0 (crossWord ws p inv).length) (.leaf cz)) _ from h)
    rw [merged_leaf_inv hC] at e
    obtain ⟨rfl, hk⟩ := stackOn_leaf_inj e
    exact ⟨hk, by rw [ostackWord_eq]; exact hW.symm, by rw [stackFirst_eq]; exact ha.symm,
      by rw [stackSecond_eq]; exact hb.symm⟩

theorem StackIsCrossing.of_clean {ws : WordProgram} {nm : Naming} {ps : StripStack} {U : Option (ℕ × ℕ × Bool)}
    (h : StackIsCrossing ws nm (cleanStack ps) U) : StackIsCrossing ws nm ps U := by
  cases U with
  | none =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact ⟨(cleanStack_word ps) ▸ h₁, (cleanStack_first ps) ▸ h₂, (cleanStack_second ps) ▸ h₃⟩
  | some u =>
    obtain ⟨k, p, inv⟩ := u
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact ⟨(cleanStack_word ps) ▸ h₁, (cleanStack_first ps) ▸ h₂, (cleanStack_second ps) ▸ h₃⟩

end SymPlGH.Paper.Section14Record
