module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# A node occurs only in the nodes above it, in the program of the expansion

`PlusCatalogue.FlatReach`: in the program of the expansion of a program that refers backwards, the node `q` has no
occurrence in the port of a node `p` unless `q` lies below `p` (`ProgReach`). At the datum this holds
(`plusCatalogue_flatReach`): the occurrences in a concatenation and in a dual are those in its children
(`PlusCatalogue.FlatCat`), and the flattened block of a letter or of the empty node refers only to its own nodes
(`spellD_kidsFrom`), none of which is the address of another node (`subOcc_nil_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **A node occurs only in the nodes above it** in the program of the expansion. -/
def FlatReach : Prop :=
  ∀ ws : WordProgram, Backward ws → ∀ p q, p < ws.length → q < ws.length → ¬ ProgReach ws p q →
    ∀ b, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, b) = []

end PlusCatalogue

/-- **The children of a node at the address `x` that lie before it lie from `s` on.** -/
def KidsFrom (s x : ℕ) (n : WordNode ℕ ℕ) : Prop :=
  (∀ a c, n = .cat a c → (a < x → s ≤ a) ∧ (c < x → s ≤ c)) ∧ ∀ a, n = .dual a → a < x → s ≤ a

/-- **A stretch of a program whose nodes refer only inside it** contains no occurrence of a node outside it. -/
theorem subOcc_nil_block (W : WordProgram) {s t Q : ℕ} (hQ : ∀ x, s ≤ x → x ≤ t → x ≠ Q)
    (hk : ∀ x, s ≤ x → x ≤ t → KidsFrom s x (W.getD x .empty)) :
    ∀ f x, s ≤ x → x ≤ t → subOcc W Q f x = []
  | 0, _, _, _ => rfl
  | f + 1, x, hs, ht => by
    have ih := subOcc_nil_block W hQ hk f
    obtain ⟨hc, hd⟩ := hk x hs ht
    simp only [subOcc, hQ x hs ht, ite_false, List.nil_append]
    cases h : W.getD x .empty with
    | cat a c =>
      obtain ⟨ha, hc'⟩ := hc a c h
      have e1 : (if a < x then subOcc W Q f a else []) = [] := by
        split
        · next hax => exact ih a (ha hax) (by omega)
        · rfl
      have e2 : (if c < x then (subOcc W Q f c).map
          (fun kd => (kd.1 + (if a < x then (W.word a).length else 0), kd.2)) else []) = [] := by
        split
        · next hcx => rw [ih c (hc' hcx) (by omega)]; rfl
        · rfl
      dsimp only; rw [e1, e2]; rfl
    | dual a =>
      dsimp only
      split
      · next hax => rw [ih a (hd a h hax) (by omega)]; rfl
      · rfl
    | empty => rfl
    | letter _ _ => rfl

/-- **The nodes of a spelled letter refer only inside its block.** -/
theorem spellD_kidsFrom (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word), ∀ n ∈ spellD L b w, ∀ x, KidsFrom b x (n.eraseAt x)
  | [], n, hn, x => by
    simp only [spellD, List.mem_singleton] at hn
    subst hn
    exact ⟨(fun a c h => by simp [DecoNode.eraseAt] at h), (fun a h => by simp [DecoNode.eraseAt] at h)⟩
  | y :: w, n, hn, x => by
    simp only [spellD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with hn | rfl | rfl | rfl
    · exact spellD_kidsFrom L b w n hn x
    · exact ⟨(fun a c h => by simp [DecoNode.eraseAt] at h), (fun a h => by simp [DecoNode.eraseAt] at h)⟩
    · refine ⟨fun a c h => ?_, fun a h => by cases h⟩
      simp only [DecoNode.eraseAt, WordNode.cat.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => by omega, fun h' => absurd h' (lt_irrefl _)⟩
    · refine ⟨fun a c h => ?_, fun a h => by cases h⟩
      simp only [DecoNode.eraseAt, WordNode.cat.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => by omega, fun _ => by omega⟩

section Flat

variable (wl : ℕ → Word)

/-- **The flattened block of a letter or of the empty node refers only inside it.** -/
theorem flatD_leaf_kids (ws : WordProgram) {i : ℕ} (hi : i < ws.length)
    (hn : (∀ a c, ws.getD i .empty ≠ .cat a c) ∧ ∀ a, ws.getD i .empty ≠ .dual a) {x : ℕ}
    (hx₁ : flatBlockStart wl ws i ≤ x) (hx₂ : x ≤ flatAddrD wl ws i) :
    KidsFrom (flatBlockStart wl ws i) x ((flatD wl ws).getD x .empty) := by
  have haddr := flatAddrD_eq wl ws hi
  have hpos := blockLen_pos wl (ws.getD i .empty)
  obtain ⟨k, rfl⟩ : ∃ k, x = flatBlockStart wl ws i + k := ⟨x - flatBlockStart wl ws i, by omega⟩
  have hk : k < blockLen wl (ws.getD i .empty) := by omega
  rw [flatD_getD_block wl ws hi hk]
  have hmem : (blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i
      (ws.getD i .empty)).getD k .empty ∈ blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i
      (ws.getD i .empty) := by
    have hk' : k < (blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i
        (ws.getD i .empty)).length := by rw [length_blockD]; exact hk
    rw [List.getD_eq_getElem _ _ hk']
    exact List.getElem_mem _
  generalize ((blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i
      (ws.getD i .empty)).getD k .empty) = n at hmem ⊢
  obtain ⟨hc, hd⟩ := hn
  cases h : ws.getD i .empty with
  | cat a c => exact absurd h (hc a c)
  | dual a => exact absurd h (hd a)
  | empty =>
    rw [h] at hmem
    simp only [blockD, List.mem_singleton] at hmem
    subst hmem
    exact ⟨fun a c h => by simp [DecoNode.eraseAt] at h, fun a h => by simp [DecoNode.eraseAt] at h⟩
  | letter c o =>
    rw [h] at hmem
    exact spellD_kidsFrom _ _ _ n hmem _

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The flattening by blocks puts a node only in the nodes above it.** -/
theorem flatReach_of_flatD (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws) :
    Cat.FlatReach := by
  have hFC := flatCat_of_flatD Cat wl hf ha
  intro ws hB p q hp hq hnr b
  have hnil : ∀ (Q P' : ℕ) (b : Bool), portOccs (Cat.plusProgram ws) Q (P', b) = [] ↔
      subOcc (Cat.plusProgram ws) Q (P' + 1) P' = [] := by
    intro Q P' b; unfold portOccs; simp only [List.map_eq_nil_iff]
  rw [hnil]
  induction p using Nat.strong_induction_on generalizing b with
  | _ p ih =>
    have hpq : p ≠ q := fun e => hnr (e ▸ .refl _)
    obtain ⟨hcat, hdual, -⟩ := hFC ws hB p hp q hq
    cases hn : ws.getD p .empty with
    | cat l r =>
      have hlr : l < p ∧ r < p := by
        have := hB p hp; rw [List.getD_eq_getElem _ _ hp] at hn; rw [hn] at this; exact this
      have e := hcat l r hn
      simp only [hpq, ite_false, List.nil_append] at e
      have hl := (hnil _ _ false).mpr (ih l hlr.1 (by omega) (fun h => hnr (.catL hn h)) false)
      have hr := (hnil _ _ false).mpr (ih r hlr.2 (by omega) (fun h => hnr (.catR hn h)) false)
      rw [hl, hr] at e
      exact (hnil _ _ false).mp (by simpa using e)
    | dual j =>
      have hj : j < p := by
        have := hB p hp; rw [List.getD_eq_getElem _ _ hp] at hn; rw [hn] at this; exact this
      have e := hdual j hn
      simp only [hpq, ite_false, List.nil_append] at e
      have hj' := (hnil _ _ true).mpr (ih j hj (by omega) (fun h => hnr (.dual hn h)) true)
      rw [hj'] at e
      exact (hnil _ _ false).mp (by simpa using e)
    | empty | letter _ _ =>
      have hleaf : (∀ a c, ws.getD p .empty ≠ .cat a c) ∧ ∀ a, ws.getD p .empty ≠ .dual a :=
        ⟨(fun a c h => by rw [hn] at h; cases h), (fun a h => by rw [hn] at h; cases h)⟩
      have hlen := flatAddrD_lt_flatD wl ws hp
      have hget : ∀ x, x < (flatD wl ws).length →
          (Cat.plusProgram ws).getD x .empty = (flatD wl ws).getD x .empty := by
        intro x hx
        unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0
        rw [hf]
        simp only [List.append_assoc]
        exact List.getD_append _ _ _ _ hx
      have hs := (blockStart_le_addr wl ws hp).1
      rw [ha]
      refine subOcc_nil_block (Cat.plusProgram ws) (s := flatBlockStart wl ws p) (t := flatAddrD wl ws p)
        (fun x hx₁ hx₂ => ?_) (fun x hx₁ hx₂ => ?_) _ _ hs (le_refl _)
      · rcases Nat.lt_or_ge x (flatAddrD wl ws p) with h | h
        · exact (flatAddrD_ne_inner wl ws hp hx₁ h hq).symm
        · have : x = flatAddrD wl ws p := by omega
          subst this
          exact fun e => hpq (flatAddrD_inj wl ws hp hq e)
      · rw [hget x (by omega)]
        exact flatD_leaf_kids wl ws hp hleaf hx₁ hx₂

end Flat

section Kit

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The catalogue of the expansion at the kit puts a node only in the nodes above it.** -/
theorem plusCatalogue_flatReach (B : KitBlocks X) (V : KitBanks B) : (plusCatalogue X B V).FlatReach :=
  flatReach_of_flatD B.wl _ (fun _ => rfl) (fun _ => rfl)

end Kit

end SymPlGH.Paper.Section14Record
