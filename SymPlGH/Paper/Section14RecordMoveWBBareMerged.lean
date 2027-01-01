module

public import SymPlGH.Paper.Section14RecordMoveWBRestack

/-!
# The cleared tree of a record and the normal form of the state's tree (Theorem 14.10, clearing)

The tree `t` of a record has the structure of the tree `T` of the state (`CTree.Merged`). Clearing the record tree
(`RTree.bare`) and taking the normal form of `T` below a stack (`Pushes`) give chains that match one by one
(`RTree.bareM_spec`): every chain of the record agrees with the chain of the state and has its structure, under a
naming that differs from the given one only at the fresh key of the chain; and this holds as well for the chain of the
state with its outer strips (those of the stack) replaced by others of the same number and string.

* `CTree.Merged.agrees`: merged trees agree at every strand.
* `mergedF_flatten`: the spliced COPY children of the state are flattened, up to the outer strips of the chains.
* Inversions of `Merged` at a leaf, an empty equality tensor, a crossing and a readout leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Merged trees agree -/

theorem forestApp_items : ∀ inner rest : CForest, (forestApp inner rest).items = inner.items ++ rest.items
  | .nil, _ => rfl
  | .cons t inner, rest => by simp [forestApp, CForest.items, forestApp_items inner rest]

theorem forestApp_word (K : StrandKit) :
    ∀ inner rest : CForest, (forestApp inner rest).word K = inner.word K ++ rest.word K
  | .nil, _ => rfl
  | .cons t inner, rest => by simp [forestApp, CForest.word, forestApp_word K inner rest]

theorem forestApp_val (K : StrandKit) (p : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ inner rest : CForest, (forestApp inner rest).val K p κ ℓ = inner.val K p κ ℓ * rest.val K p κ ℓ
  | .nil, _ => by simp [forestApp, CForest.val]
  | .cons t inner, rest => by simp [forestApp, CForest.val, forestApp_val K p κ ℓ inner rest, mul_assoc]

/-- Two forests agree at a strand. -/
def ForestAgrees (K : StrandKit) (cs cs' : CForest) : Prop :=
  cs.items = cs'.items ∧ cs.word K = cs'.word K ∧
    ∀ p, p < K.q → ∀ κ ℓ : ℕ → ℕ, CForest.val K cs p κ ℓ = CForest.val K cs' p κ ℓ

mutual
/-- **Merged trees agree**, at every strand. -/
theorem CTree.Merged.agrees (Kt : OpenKit) (s : Bool) : ∀ {t T : CTree}, CTree.Merged t T → CTree.Agrees Kt s T t
  | _, _, .leaf _ => CTree.Agrees.refl Kt s _
  | _, _, .decoder _ _ => CTree.Agrees.refl Kt s _
  | _, _, .strip ps _ C hne hs h =>
    ((agrees_strip_stack Kt s C ps hne hs).symm.trans ((CTree.Merged.agrees Kt s h).strip _ _ _))
  | _, _, .copy _ _ h => by
    obtain ⟨h₁, h₂, h₃⟩ := CForest.MergedF.agrees Kt s h
    exact ⟨by simp only [CTree.items, h₁], by simp only [CTree.word, h₂], fun p hp κ ℓ => by
      simp only [CTree.val, h₃ p hp κ ℓ]⟩

/-- Merged forests agree, at every strand. -/
theorem CForest.MergedF.agrees (Kt : OpenKit) (s : Bool) :
    ∀ {cs CS : CForest}, CForest.MergedF cs CS → ForestAgrees (Kt.strand s) CS cs
  | _, _, .nil => ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
  | _, _, .cons _ _ _ _ h hs => by
    obtain ⟨a₁, a₂, a₃⟩ := CTree.Merged.agrees Kt s h
    obtain ⟨b₁, b₂, b₃⟩ := CForest.MergedF.agrees Kt s hs
    exact ⟨by simp only [CForest.items, a₁, b₁], by simp only [CForest.word, a₂, b₂], fun p hp κ ℓ => by
      simp only [CForest.val, a₃ p hp κ ℓ, b₃ p hp κ ℓ]⟩
  | _, _, .splice _ inner rest _ h => by
    obtain ⟨a₁, a₂, a₃⟩ := CForest.MergedF.agrees Kt s h
    refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
    · rw [← a₁, forestApp_items]; rfl
    · rw [← a₂, forestApp_word]; rfl
    · rw [← a₃ p hp κ ℓ, forestApp_val]; rfl
end

/-! ## Inversions -/

theorem mergedF_nil_left_aux : ∀ {cs CS : CForest}, CForest.MergedF cs CS → cs = .nil → CS = .nil
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _ _ _ _ _, hc => by cases hc
  | _, _, .splice _ inner rest hne h, hc => by
    have := mergedF_nil_left_aux h hc
    cases inner with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [forestApp] at this

theorem mergedF_nil_left {CS : CForest} (h : CForest.MergedF .nil CS) : CS = .nil := mergedF_nil_left_aux h rfl

theorem merged_leaf_inv {k : ℕ} {T : CTree} (h : CTree.Merged (.leaf k) T) : T = .leaf k := by
  cases h
  rfl

theorem merged_nil_inv {T : CTree} (h : CTree.Merged (.copy .nil) T) : T = .copy .nil := by
  cases h with
  | copy _ CS h' => rw [mergedF_nil_left h']

theorem merged_copy_inv {cs : CForest} {T : CTree} (h : CTree.Merged (.copy cs) T) :
    ∃ CS, T = .copy CS ∧ CForest.MergedF cs CS := by
  cases h with
  | copy _ CS h' => exact ⟨CS, rfl, h'⟩

theorem merged_strip_inv {W : Word} {a b : List ℕ} {c T : CTree} (h : CTree.Merged (.strip W a b c) T) :
    ∃ (P : StripStack) (C : CTree), T = stackOn P C ∧ W = stackWord P ∧ a = stackA P ∧ b = stackB P ∧ P ≠ [] ∧
      SidesOK P ∧ CTree.Merged c C := by
  cases h with
  | strip P _ C hne hs h' => exact ⟨P, C, rfl, rfl, rfl, rfl, hne, hs, h'⟩

/-- A stack of strips over a decoder is merged only with a stack of strips over that decoder. -/
theorem merged_stack_decoder_inv {d : ℕ} {a : List ℕ} :
    ∀ (qs : StripStack) {T : CTree}, CTree.Merged (stackOn qs (.decoder d a)) T →
      ∃ qsT : StripStack, T = stackOn qsT (.decoder d a)
  | [], T, h => by
    cases h
    exact ⟨[], rfl⟩
  | (W, a', b') :: qs, T, h => by
    obtain ⟨P, C, rfl, -, -, -, -, -, h'⟩ := merged_strip_inv h
    obtain ⟨qsT, rfl⟩ := merged_stack_decoder_inv qs h'
    exact ⟨P ++ qsT, by rw [stackOn_append]⟩

/-- **A stack of strips on a tree is pushed into the stack.** -/
theorem pushes_stackOn_inv : ∀ (P : StripStack) {ps : StripStack} {C : CTree} {ch : List CTree}
    {cu : List (Word × List ℕ × List ℕ)}, Pushes ps (stackOn P C) ch cu → Pushes (ps ++ P) C ch cu
  | [], ps, C, ch, cu, h => by simpa [stackOn] using h
  | (W, a, b) :: P, ps, C, ch, cu, h => by
    cases h with
    | strip _ _ _ _ _ _ _ h' =>
      have := pushes_stackOn_inv P h'
      simpa using this

/-! ## Flattening the spliced children -/

/-- The children of two forests merged one by one, without splicing. -/
def MergedP (cs CS : CForest) : Prop := List.Forall₂ CTree.Merged cs.toList CS.toList

/-- **The spliced COPY children of the state flattened**: a forest merged with the children of a COPY vertex of the
state is merged one by one with a forest whose normal form has the chains of the old one, up to their outer
strips. -/
theorem mergedF_nil_right : ∀ {cs : CForest}, CForest.MergedF cs .nil → cs = .nil
  | _, .nil => rfl

theorem mergedF_ne_nil {cs CS : CForest} (h : CForest.MergedF cs CS) (hne : CS ≠ .nil) : cs ≠ .nil := by
  rintro rfl
  exact hne (mergedF_nil_left h)

theorem mergedP_cons {t T : CTree} {cs CS : CForest} (h : CTree.Merged t T) (hs : MergedP cs CS) :
    MergedP (.cons t cs) (.cons T CS) := .cons h hs

theorem mergedF_flatten :
    ∀ {cs CS : CForest}, CForest.MergedF cs CS → ∀ {ps : StripStack}, SidesOK ps →
      ∀ {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
      Pushes ps (.copy CS) ch cu → ∃ (CS₀ : CForest) (ch₀ : List CTree) (cu₀ : List (Word × List ℕ × List ℕ)),
        MergedP cs CS₀ ∧ Pushes ps (.copy CS₀) ch₀ cu₀ ∧ List.Forall₂ (SimilarAt ps.length (stackWord ps)) ch ch₀
  | _, _, .nil, ps, hs, ch, cu, h => ⟨.nil, ch, cu, .nil, h, forall₂_similar_refl (pushes_shape h hs)⟩
  | _, _, .cons t T ts .nil hT hts, ps, hs, ch, cu, h => by
    rw [mergedF_nil_right hts]
    exact ⟨.cons T .nil, ch, cu, .cons hT .nil, h, forall₂_similar_refl (pushes_shape h hs)⟩
  | _, _, .cons t T ts (.cons T₂ TS) hT hts, ps, hs, ch, cu, h => by
    cases h with
    | cons _ _ _ _ bl chA chB cuA cuB hbl hA hB =>
      have hlt := hbl.length_eq
      obtain ⟨TS₀, chB₀, cuB₀, hm, hp₀, hsim⟩ := mergedF_flatten hts (sidesOK_right hbl hs) hB
      rw [length_stackRight _ _ hlt, stackWord_right _ _ hlt] at hsim
      have hts₀ : TS₀ ≠ .nil := by
        rintro rfl
        have := hm.length_eq
        have hne := mergedF_ne_nil hts (by simp)
        cases ts with
        | nil => exact hne rfl
        | cons _ _ => simp [CForest.toList] at this
      obtain ⟨T₃, TS₃, rfl⟩ : ∃ T₃ TS₃, TS₀ = .cons T₃ TS₃ := by
        cases TS₀ with
        | nil => exact absurd rfl hts₀
        | cons a b => exact ⟨a, b, rfl⟩
      have hp : Pushes ps (.copy (.cons T (.cons T₃ TS₃))) (chA ++ chB₀) (cuA ++ cupBlock ps bl :: cuB₀) :=
        .cons ps T T₃ TS₃ bl chA chB₀ cuA cuB₀ hbl hA hp₀
      refine ⟨.cons T (.cons T₃ TS₃), chA ++ chB₀, _, .cons hT hm, hp, ?_⟩
      have hA' := pushes_shape hA (sidesOK_left hbl hs)
      rw [length_stackLeft _ _ hlt, stackWord_left _ _ hlt] at hA'
      exact forall₂_append' (forall₂_similar_refl hA') hsim
  | _, _, .splice cs inner rest hne h', ps, hs, ch, cu, h => by
    obtain ⟨ch', cu', hp', hsim⟩ := pushes_splice (forestLen inner) inner rest ps ch cu le_rfl hne hs h
    obtain ⟨CS₀, ch₀, cu₀, hm, hp₀, hsim₀⟩ := mergedF_flatten h' hs hp'
    exact ⟨CS₀, ch₀, cu₀, hm, hp₀, forall₂_similar_trans hsim hsim₀⟩

theorem mergedP_cons_inv {a : CTree} {as CS : CForest} (h : MergedP (.cons a as) CS) :
    ∃ B BS, CS = .cons B BS ∧ CTree.Merged a B ∧ MergedP as BS := by
  cases CS with
  | nil => simp [MergedP, CForest.toList] at h
  | cons B BS =>
    simp only [MergedP, CForest.toList] at h
    cases h with
    | cons h₁ h₂ => exact ⟨B, BS, rfl, h₁, h₂⟩

/-! ## Chains with outer strips replaced -/

theorem similarAt_zero {w : Word} {c c' : CTree} (h : SimilarAt 0 w c c') : c' = c := by
  obtain ⟨P, P', C, h₁, h₂, l₁, l₂, -⟩ := h
  rw [List.length_eq_zero_iff] at l₁ l₂
  subst l₁ l₂
  rw [h₁, h₂]

theorem similarAt_split {n : ℕ} {w : Word} {Q : StripStack} {C c' : CTree} (h : SimilarAt n w (stackOn Q C) c')
    (hl : Q.length = n) :
    ∃ Q', c' = stackOn Q' C ∧ Q'.length = n ∧ stackWord Q' = w ∧ SidesOK Q' := by
  obtain ⟨P, P', D, h₁, h₂, l₁, l₂, -, w₂, -, s₂⟩ := h
  obtain ⟨-, hCD⟩ := stackOn_inj h₁ (by omega)
  exact ⟨P', by rw [h₂, ← hCD], l₂, w₂, s₂⟩

/-- **Chains with their outer strips replaced, at a deeper level.** -/
theorem similarAt_extend {n m : ℕ} {w w' : Word} {c c' : CTree} (h : SimilarAt n w c c')
    (hc : SimilarAt m w' c c) (hnm : n ≤ m) : SimilarAt m w' c c' := by
  obtain ⟨Q, Q', C₀, e₁, e₂, l₁, l₂, w₁, w₂, s₁, s₂⟩ := h
  obtain ⟨R, -, D, f₁, -, m₁, -, v₁, -, t₁, -⟩ := hc
  have hR : R = R.take n ++ R.drop n := (List.take_append_drop n R).symm
  have f₂ : c = stackOn (R.take n) (stackOn (R.drop n) D) := by rw [f₁, ← stackOn_append, ← hR]
  obtain ⟨hQ, hC⟩ := stackOn_inj (e₁.symm.trans f₂) (by simp; omega)
  have t₂ : SidesOK (R.take n ++ R.drop n) := by rw [← hR]; exact t₁
  have hwR : stackWord R = stackWord (R.drop n) ++ w := by
    conv_lhs => rw [hR]
    rw [stackWord_append', ← hQ, w₁]
  refine ⟨Q ++ R.drop n, Q' ++ R.drop n, D, by rw [e₁, hC, stackOn_append], by rw [e₂, hC, stackOn_append],
    by simp; omega, by simp; omega, ?_, ?_, sidesOK_append s₁ (sidesOK_of_append_right t₂),
    sidesOK_append s₂ (sidesOK_of_append_right t₂)⟩
  · rw [stackWord_append', w₁, ← hwR, v₁]
  · rw [stackWord_append', w₂, ← hwR, v₁]

/-! ## Chains that match -/

/-- **A chain of the record matches a chain of the state**, at the strand `s`: under a naming that differs from `nm`
only at keys of the chain from `b` on, it agrees with the chain of the state and has its structure. -/
def ChainMatches (Kt : OpenKit) (s : Bool) (ws : WordProgram) (nm : Naming) (b : ℕ) (r : RTree) (c : CTree) :
    Prop :=
  ∃ g : Naming, (∀ κ, (κ ∉ r.keys ∨ κ < b) → g κ = nm κ) ∧ r.NodesBelow ws.length ∧
    CTree.Agrees Kt s c (r.toCTree ws g) ∧ CTree.Merged (r.toCTree ws g) c

theorem ChainMatches.append {Kt : OpenKit} {s : Bool} {ws : WordProgram} {nm : Naming} {b : ℕ} {r : RTree}
    {c : CTree} (hB : Backward ws) (h : ChainMatches Kt s ws nm b r c) (more : WordProgram) :
    ChainMatches Kt s (ws ++ more) nm b r c := by
  obtain ⟨g, hg, hn, ha, hm⟩ := h
  refine ⟨g, hg, RTree.nodesBelow_mono (by simp) r hn, ?_, ?_⟩ <;>
    rw [RTree.toCTree_append ws more hB g g r hn fun _ _ _ _ => rfl] <;> assumption

/-- The chain of the record matches the chain of the state and every chain with its outer strips replaced. -/
def RobustMatch (Kt : OpenKit) (s : Bool) (ws : WordProgram) (nm : Naming) (b : ℕ) (n : ℕ) (w : Word) (r : RTree)
    (c : CTree) : Prop :=
  ∀ c', SimilarAt n w c c' → ChainMatches Kt s ws nm b r c'

theorem RobustMatch.append {Kt : OpenKit} {s : Bool} {ws : WordProgram} {nm : Naming} {b n : ℕ} {w : Word}
    {r : RTree} {c : CTree} (hB : Backward ws) (h : RobustMatch Kt s ws nm b n w r c) (more : WordProgram) :
    RobustMatch Kt s (ws ++ more) nm b n w r c := fun c' hc' => (h c' hc').append hB more

/-- The matches of a crossing over a leaf below a nonempty stack. -/
theorem match_crossing (Kt : OpenKit) (s : Bool) (ws : WordProgram) (nm : Naming) (b κ P : ℕ) (e : RTree)
    (ps : StripStack) (hne : ps ≠ []) (hP : P < ws.length) (hw : ws.word P = stackWord ps) (hκ : b ≤ κ)
    (he : ∀ k ∈ e.keys, k < b) (hen : e.NodesBelow ws.length) (C : CTree) (hm : CTree.Merged (e.toCTree ws nm) C) :
    RobustMatch Kt s ws nm b ps.length (stackWord ps) (.crossing κ P false e) (stackOn ps C) := by
  intro c' hc'
  obtain ⟨Q', rfl, hl', hw', hs'⟩ := similarAt_split hc' rfl
  have hne' : Q' ≠ [] := by
    rintro rfl
    exact hne (List.length_eq_zero_iff.mp (by simp at hl'; omega))
  have hside := toCTree_sideNaming ws nm κ P Q' hs' (hw.trans hw'.symm) e fun k hk => by
    have := he k hk; omega
  have hmerged : CTree.Merged ((RTree.crossing κ P false e).toCTree ws (sideNaming nm κ (stackA Q') (stackB Q')))
      (stackOn Q' C) := by
    rw [hside]
    exact .strip Q' _ C hne' hs' hm
  refine ⟨sideNaming nm κ (stackA Q') (stackB Q'), fun k hk => ?_, ⟨hP, hen⟩, hmerged.agrees Kt s, hmerged⟩
  have hk' : k ≠ κ := by
    rcases hk with hk | hk
    · exact (by simpa [RTree.keys] using hk : ¬k = κ ∧ k ∉ e.keys).1
    · omega
  funext sd i
  simp [sideNaming, hk']

end SymPlGH.Paper.Section14Record
