module

public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The words of the program of the expansion at the kit

The program of the expansion of a record (`PlusCatalogue.plusProgram`) is the program of its strings with their wire
types spelled out, the letters of the datum, their duals and the concatenations with the colour letters. At the kit
every spelled wire type is a word of old letters of the table (`plusCatalogue_oldWords`), and every word of the program
of the expansion is a word of letters of the names (`plusCatalogue_wordsListed`): the letters of a program are those of
its letter nodes, up to the dual (`words_mem_of_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## The letters of a program -/

theorem readsFrom_mem_of_letters {S : Letter → Prop} (hS : ∀ a, S a → S (a.1, !a.2)) :
    ∀ (ws : WordProgram) (acc : List Word), (∀ c o, WordNode.letter c o ∈ ws → S (c, o)) →
      (∀ w ∈ acc, ∀ a ∈ w, S a) → ∀ w ∈ WordProgram.readsFrom acc ws, ∀ a ∈ w, S a
  | [], _, _, hacc => hacc
  | n :: rest, acc, hl, hacc => by
      refine readsFrom_mem_of_letters hS rest _ (fun c o h => hl c o (List.mem_cons_of_mem _ h)) ?_
      have hget : ∀ i, ∀ a ∈ acc.getD i [], S a := by
        intro i a ha
        rw [List.getD_eq_getElem?_getD] at ha
        cases h : acc[i]? with
        | none => rw [h] at ha; exact absurd ha List.not_mem_nil
        | some w => rw [h] at ha; exact hacc w (List.mem_of_getElem? h) a ha
      intro w hw a ha
      rcases List.mem_append.mp hw with hw | hw
      · exact hacc w hw a ha
      · rw [List.mem_singleton.mp hw] at ha
        cases n with
        | empty => exact absurd ha List.not_mem_nil
        | letter c o =>
            rw [List.mem_singleton.mp ha]
            exact hl c o (List.mem_cons_self ..)
        | cat x y =>
            rcases List.mem_append.mp ha with ha | ha
            · exact hget x a ha
            · exact hget y a ha
        | dual x =>
            simp only [WordNode.read, WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
            obtain ⟨⟨b₁, b₂⟩, hb, rfl⟩ := ha
            exact hS _ (hget x _ hb)

/-- **The letters of the words of a program are those of its letter nodes**, up to the dual. -/
theorem words_mem_of_letters {S : Letter → Prop} (hS : ∀ a, S a → S (a.1, !a.2)) (ws : WordProgram)
    (hl : ∀ c o, WordNode.letter c o ∈ ws → S (c, o)) : ∀ i, ∀ a ∈ ws.word i, S a := by
  intro i a ha
  unfold WordProgram.word WordProgram.reads at ha
  rw [List.getD_eq_getElem?_getD] at ha
  cases h : (WordProgram.readsFrom [] ws)[i]? with
  | none => rw [h] at ha; exact absurd ha List.not_mem_nil
  | some w =>
      rw [h] at ha
      exact readsFrom_mem_of_letters hS ws [] hl (fun _ h => absurd h List.not_mem_nil) w
        (List.mem_of_getElem? h) a ha

/-! ## The letters of the program of the strings -/

theorem spellD_letters (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word) (n : DecoNode), n ∈ spellD L b w →
    ∀ p, n = .letter p → p.1 ∈ w
  | [], n, hn, p, hp => by
      simp only [spellD, List.mem_singleton] at hn
      rw [hn] at hp
      cases hp
  | x :: w, n, hn, p, hp => by
      rcases List.mem_append.mp hn with hn | hn
      · exact List.mem_cons_of_mem _ (spellD_letters L b w n hn p hp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · cases hp
          exact List.mem_cons_self ..
        · cases hp
        · cases hp

theorem blocksFrom_letters (wl : ℕ → Word) (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (ws : WordProgram) (b i : ℕ) (n : DecoNode), n ∈ blocksFrom wl lab A b i ws → ∀ p, n = .letter p →
      ∃ c o, WordNode.letter c o ∈ ws ∧ p.1 ∈ flatLetter wl (c, o)
  | [], _, _, n, hn, _, _ => absurd hn List.not_mem_nil
  | m :: rest, b, i, n, hn, p, hp => by
      rcases List.mem_append.mp hn with hn | hn
      · cases m with
        | empty =>
            simp only [blockD, List.mem_singleton] at hn
            rw [hn] at hp
            cases hp
        | letter c o =>
            exact ⟨c, o, List.mem_cons_self .., spellD_letters _ _ _ n hn p hp⟩
        | cat x y =>
            simp only [blockD, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl | rfl <;> cases hp
        | dual x =>
            simp only [blockD, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl <;> cases hp
      · obtain ⟨c, o, hm, hc⟩ := blocksFrom_letters wl lab A rest _ _ n hn p hp
        exact ⟨c, o, List.mem_cons_of_mem _ hm, hc⟩

/-- **The letters of the program of the strings are letters of the spelled wire types.** -/
theorem flatD_letters (wl : ℕ → Word) (ws : WordProgram) :
    ∀ (x : ℕ) (b : Bool), WordNode.letter x b ∈ flatD wl ws →
      ∃ c' o', WordNode.letter c' o' ∈ ws ∧ (x, b) ∈ flatLetter wl (c', o') := by
  intro x b h
  unfold flatD eraseDecorated at h
  obtain ⟨k, hk, he⟩ := List.mem_mapIdx.mp h
  set n := (decoFlat wl (fun _ _ => (0, 0)) ws)[k]
  have hn : n ∈ decoFlat wl (fun _ _ => (0, 0)) ws := List.getElem_mem hk
  cases hc : n with
  | empty => rw [hc] at he; cases he
  | cat _ _ => rw [hc] at he; cases he
  | dual _ => rw [hc] at he; cases he
  | deco _ _ => rw [hc] at he; cases he
  | letter p =>
      rw [hc] at he hn
      simp only [DecoNode.eraseAt, WordNode.letter.injEq] at he
      unfold decoFlat at hn
      rcases List.mem_cons.mp hn with hn | hn
      · cases hn
      · obtain ⟨c', o', hm, hp⟩ := blocksFrom_letters wl _ _ ws 1 0 _ hn p rfl
        refine ⟨c', o', hm, ?_⟩
        have : p.1 = (x, b) := Prod.ext he.1 he.2
        rw [← this]
        exact hp

/-! ## The program of the expansion at the kit -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

theorem plusCatalogue_oldNames_eq : (plusCatalogue X B V).oldNames = (routeTable X (routeTyping X)).oldLetters := rfl

theorem plusCatalogue_flat_eq (ws : WordProgram) : (plusCatalogue X B V).flat ws = flatD B.wl ws := rfl

/-- **The spelled strings of a program are words of old letters** at the kit. -/
theorem plusCatalogue_oldWords (ws : WordProgram) : (plusCatalogue X B V).OldWords ws := by
  intro i _ a ha
  rw [plusCatalogue_oldNames_eq]
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
  rw [plusCatalogue_wl_eq] at hb
  exact flatLetter_old X B b a hb

/-- **Every word of the program of the expansion is a word of letters of the names** at the kit. -/
theorem plusCatalogue_wordsListed (ws : WordProgram) : (plusCatalogue X B V).WordsListed ws := by
  have hS : ∀ a, a ∈ (plusCatalogue X B V).letters → (a.1, !a.2) ∈ (plusCatalogue X B V).letters :=
    (plusCatalogue X B V).letters_dual
  refine words_mem_of_letters hS _ fun c o h => ?_
  unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0 at h
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at h
  rcases h with ((((h | h) | ⟨a, ha, he⟩) | ⟨_, _, he⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
  · rw [plusCatalogue_flat_eq] at h
    obtain ⟨c', o', -, hx⟩ := flatD_letters B.wl ws c o h
    rw [plusCatalogue_letters_eq]
    exact mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (flatLetter_old X B _ _ hx))
  · cases h
  · cases he
    exact ha
  · cases he
  · unfold PlusCatalogue.catNodes at h
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨_, _, _, _, h | h⟩ := h <;> cases h
  · unfold PlusCatalogue.transNodes at h
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨_, _, _, _, h | h⟩ := h <;> cases h

end SymPlGH.Paper.Section14Record
