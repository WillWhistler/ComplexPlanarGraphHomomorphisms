module

public import SymPlGH.Even.Direct.DenInputsZ
public import SymPlGH.Even.Direct.Lifted.LiftedElimInv
public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge
public import SymPlGH.Even.Direct.Route.RouteBaseOracle

/-!
# The reader of the inputs of the transports at the typed datum

Lemmas 14.34 and 14.37 (the decorated input words of the transports, read from the left lift of the input of
the word node), at the typed datum of Lemmas 14.34 and 14.37. The lift of the input of the word node
at a key is the lift `inLiftsC` lists there (`getD_inLiftsC_wordLiftAtL`). The reader of the inputs types a value
from the left lift of the input of its word node and reads it at a typed reading (`typedInputReader`); the oracle of a
state read by it at a key is the typed value of the key read from the lift of the inputs there
(`nodeOL_typedInputReader`). The typed term of the oracle table of the route without leaf flags is the value typed
from the lift of its key (`mixSel_nil`). Two lists of slots the same off the rails, without a rail letter in the first,
are the same (`forall₂_sameSlot_of_off`). The
slots of a reference to a node without rail letters carry no rail letter (`slotDataM_ref_railFree`); a reference typed
at a lift is typed at the running lifts of its letters from it (`typedSelM_ref_runLifts`); and a list filtered to the
keys with a value reads at such a key its value (`lookup_filterMap_of_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section InLifts

variable {R₀ : RecordDatum L} {H : Type} [Group H] (inProgram outP : CExpr R₀.signature → H)

/-- **The lifts of the inputs at a key are the left lift of the input of its word node at its right lift.** -/
theorem getD_inLiftsC_wordLiftAtL : ∀ (ρ : H) (c : CExpr R₀.signature) (k : ℕ), k < nWord c →
    (inLiftsC inProgram outP ρ c).getD k [] = wordLiftAtL outP (fun ρ J => [permLift (inProgram J) ρ]) ρ c k
  | ρ, .comp f g, k, hk => by
      simp only [inLiftsC, wordLiftAtL]
      rw [List.getD_eq_getElem?_getD]
      by_cases hf : k < wordCount f
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_left (by rw [length_inLiftsC, nWord_eq_wordCount]; exact hf),
          ← List.getD_eq_getElem?_getD, getD_inLiftsC_wordLiftAtL ρ f k (by rw [nWord_eq_wordCount]; exact hf)]
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [length_inLiftsC, nWord_eq_wordCount]; omega),
          length_inLiftsC, ← List.getD_eq_getElem?_getD, ← nWord_eq_wordCount,
          getD_inLiftsC_wordLiftAtL ρ g _ (by have := nWord_eq_wordCount f; simp only [nWord] at hk; omega)]
  | ρ, .tensor f g, k, hk => by
      simp only [inLiftsC, wordLiftAtL]
      rw [List.getD_eq_getElem?_getD]
      by_cases hf : k < wordCount f
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_left (by rw [length_inLiftsC, nWord_eq_wordCount]; exact hf),
          ← List.getD_eq_getElem?_getD, getD_inLiftsC_wordLiftAtL _ f k (by rw [nWord_eq_wordCount]; exact hf)]
        rfl
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [length_inLiftsC, nWord_eq_wordCount]; omega),
          length_inLiftsC, ← List.getD_eq_getElem?_getD, ← nWord_eq_wordCount,
          getD_inLiftsC_wordLiftAtL ρ g _ (by have := nWord_eq_wordCount f; simp only [nWord] at hk; omega)]
  | _, .table _ _ _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .identity _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .cup _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .cap _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .occ _, _, hk => absurd hk (by simp [nWord])
  | _, .read _, _, hk => absurd hk (by simp [nWord])
  | _, .select _, _, hk => absurd hk (by simp [nWord])

end InLifts

section Reader

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P PT : DecoProgram) (DT : DecoReading RT) (inProgram : CExpr R₀.signature → H) (mr : MemberReading R₀ RT)
  (proj : mr.M → RT.Perms)

/-- **The reader of the inputs at the typed datum**: at a right lift and a word node, a value with its members read
through `proj`, typed from the left lift of the input of the word node and read at the typed reading. -/
def typedInputReader (ρ : H) (J : CExpr R₀.signature) (σ : DecoSel R₀ mr.M) : SelWord RT :=
  DecoSel.den PT DT (typedSelZ T lo hreaders P (σ.map proj) (permLift (inProgram J) ρ))

/-- **The oracle of a state read by the reader of the inputs** is, at every key of its expression, the typed value of
the key read from the lift of the inputs there. -/
theorem nodeOL_typedInputReader (outP : CExpr R₀.signature → H) (ρ : H) (leaf fr : ℕ → mr.M)
    (x : NodeWG R₀.signature R₀) (k : ℕ) (hk : k < nWord x.1) :
    nodeOL mr outP (typedInputReader T lo hreaders P PT DT inProgram mr proj) ρ leaf fr x k =
      DecoSel.den PT DT (typedSelZ T lo hreaders P ((nodeO leaf fr x k).map proj)
        (((inLiftsC inProgram outP ρ x.1).getD k []).headD 1)) := by
  rw [getD_inLiftsC_wordLiftAtL inProgram outP ρ x.1 k hk,
    wordLiftAtL_keyNodeL outP (fun ρ J => [permLift (inProgram J) ρ]) ρ x.1 k]
  unfold nodeOL
  rw [wordLiftAtL_keyNodeL outP (typedInputReader T lo hreaders P PT DT inProgram mr proj) ρ x.1 k]
  rfl

/-- **The typed term of the oracle table of the route without leaf flags is the value typed from the lift of its
key.** -/
theorem mixSel_nil (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (off : ℕ) :
    mixSel T lo hreaders P turns lifts [] off =
      typedSelZ T lo hreaders P ((turns.lookup off).getD (.lit [])) (lifts.getD off 1) := by
  simp only [mixSel, List.getD_nil, Bool.false_eq_true, ↓reduceIte]

end Reader

section Slots

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (lo : Letter → Fin R₀.letters) (rail : Letter → Bool)

omit [Fintype H] in
/-- **A slot the same as a second off the rails, not a rail letter itself, is the same slot.** -/
theorem sameSlot_of_off {a b : CutGraph.SlotDatum hτ} (h : CutGraph.SameSlotOff hτ lo rail a b)
    (hr : ∀ x, a = .inl x → rail x.1.1 = false) : CutGraph.SameSlot hτ lo a b := by
  cases a with
  | inl d =>
      cases b with
      | inl d' =>
          simp only [CutGraph.SameSlotOff] at h
          obtain ⟨h1, h2⟩ := h
          obtain ⟨h3, h4⟩ := h2 (hr d rfl)
          exact ⟨h1, h3, h4⟩
      | inr _ => exact h.elim
  | inr x =>
      cases b with
      | inl _ => exact h.elim
      | inr _ => exact h

omit [Fintype H] in
/-- **Two lists of slots the same off the rails, without a rail letter in the first, are the same.** -/
theorem forall₂_sameSlot_of_off : ∀ {as bs : List (CutGraph.SlotDatum hτ)},
    List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) as bs → (∀ x, Sum.inl x ∈ as → rail x.1.1 = false) →
      List.Forall₂ (CutGraph.SameSlot hτ lo) as bs
  | _, _, .nil, _ => .nil
  | _, _, .cons hab h, hA => .cons (sameSlot_of_off hτ lo rail hab fun x hx => hA x (by rw [hx]; exact
      List.mem_cons_self)) (forall₂_sameSlot_of_off h fun x hx => hA x (List.mem_cons_of_mem _ hx))

end Slots


section Pieces

variable {R₀ : RecordDatum L}

/-- **A list filtered to the keys with a value reads at such a key its value**, the keys of the list being distinct. -/
theorem lookup_filterMap_of_mem {β γ : Type} (f : β → Bool) (g : ℕ → Option γ) :
    ∀ (l : List (ℕ × β)) {k : ℕ} {o : β}, (l.map Prod.fst).Nodup → (k, o) ∈ l → f o = true →
      (l.filterMap fun t => if f t.2 then (g t.1).map fun σ => (t.1, σ) else none).lookup k = g k
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | (k', o') :: l, k, o, hnd, hm, hf => by
      rw [List.map_cons, List.nodup_cons] at hnd
      have hkeys : ∀ k₁, k₁ ∉ l.map Prod.fst →
          (l.filterMap fun t => if f t.2 then (g t.1).map fun σ => (t.1, σ) else none).lookup k₁ = none := by
        intro k₁ hk₁
        rw [List.lookup_eq_none_iff]
        intro u hu
        obtain ⟨t, ht, htu⟩ := List.mem_filterMap.mp hu
        rw [bne_iff_ne, ne_eq]
        intro hb
        refine hk₁ (List.mem_map.mpr ⟨t, ht, ?_⟩)
        split at htu
        · cases hgt : g t.1 with
          | none => rw [hgt] at htu; cases htu
          | some σ =>
              rw [hgt] at htu
              cases htu
              exact hb.symm
        · cases htu
      rcases List.mem_cons.mp hm with he | hm'
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [List.filterMap_cons]
        simp only [hf, ↓reduceIte]
        cases hg : g k with
        | none => exact hkeys k hnd.1
        | some σ => simp
      · have hk : k' ≠ k := by
          rintro rfl
          exact hnd.1 (List.mem_map.mpr ⟨_, hm', rfl⟩)
        have ih := lookup_filterMap_of_mem f g l hnd.2 hm' hf
        rw [List.filterMap_cons]
        by_cases hfo : f o' = true
        · cases hg : g k' with
          | none =>
              simp only [hfo, ↓reduceIte, Option.map_none]
              exact ih
          | some σ =>
              simp only [hfo, ↓reduceIte, Option.map_some, List.lookup, beq_false_of_ne (Ne.symm hk)]
              exact ih
        · simp only [hfo]
          exact ih

end Pieces

section RefSlots

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters}

omit [Fintype H] in
/-- **The slots of a reference to a node without rail letters carry no rail letter.** -/
theorem slotDataM_ref_railFree (P : DecoProgram) (rail : Letter → Bool) (j : ℕ)
    (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool) (h : ∀ t ∈ decoWordAt P j b, rail t.1 = false) :
    ∀ d, Sum.inl d ∈ CutGraph.slotDataM hτ pv P (.ref j x b) → rail d.1.1 = false := by
  intro d hd
  simp only [CutGraph.slotDataM, List.mem_map] at hd
  obtain ⟨t, ht, he⟩ := hd
  rw [← Sum.inl.inj he]
  exact h t ht

omit [Fintype H] in
/-- **A reference typed at a lift is typed at the running lifts of its letters from it.** -/
theorem typedSelM_ref_runLifts (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (j : ℕ)
    (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool) {ls : List H} {l : H} (hl : ls.headD 1 = l)
    (h : TypedSelM hτ pv lo P st (.ref j x b) ls) :
    TypedSelM hτ pv lo P st (.ref j x b) (runLifts l ((decoSelLetters lo P
      (DecoSel.ref (G := RT.Perms ⋊[actHom hτ.act hτ.mul] H) j x b)).map T.σ)) := by
  simp only [TypedSelM] at h ⊢
  intro hne
  have h' := h hne
  rw [hl] at h'
  have e : (runLifts l ((decoSelLetters lo P (DecoSel.ref (G := RT.Perms ⋊[actHom hτ.act hτ.mul] H) j x b)).map
      T.σ)).headD 1 = l := by
    rcases hw : decoWordAt P j b with _ | ⟨t, w⟩
    · rw [hw] at hne
      exact absurd rfl hne
    · simp [decoSelLetters, hw, runLifts]
  rw [e]
  exact h'

end RefSlots

end SymPlGH.Record.Direct
