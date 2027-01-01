module

public import SymPlGH.Even.Direct.TD.TDCarriedTyping

/-!
# The carried slots at the typed datum

Lemmas 14.34 and 14.36, read at the typed datum (Lemmas 14.24, 14.34 and 14.37).

At a key typed by the product of its lift and the twist of its member, every letter of a word read from the lift reads,
as a global slot, the image of the global slot of the start of its label under the list of the member times its
decorations (`globalSlot_tdKey`): the slot does not depend on which typing lift is read. So a typed carried entry reads
at the lift `tdCl` the slot of its own lift (`slotLinks_tdCl`), and a position carried in global slots holds the slot of
its letter at `tdCl` (`tdCarried_slot`, `carriedSlotsR_td`, `carriedPairsR_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Two global slots that are equal have equal slot values. -/
theorem val_eq_of_sigma_eq {S : Type} {f : S → ℕ} {s s' : S} {x : Fin (f s)} {x' : Fin (f s')}
    (h : (⟨s, x⟩ : Σ s, Fin (f s)) = ⟨s', x'⟩) : (x : ℕ) = x' := by
  cases h
  rfl

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- The typed decorated word of a word at a lift has at every position the letter of the word typed at the lift
after the letters before it, with its label and decorations. -/
theorem getElem?_typedDecoWordAt : ∀ (w : DecoWord) (l : H) (i : ℕ),
    (typedDecoWordAt T lo tl w l)[i]? =
      (w[i]?).map fun t => (tl t.1 ((𝓡).after l (((w.take i).map Prod.fst).map lo)), t.2)
  | [], _, _ => rfl
  | t :: w, l, 0 => rfl
  | t :: w, l, i + 1 => by
      simp only [typedDecoWordAt, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, MemberReading.after]
      exact getElem?_typedDecoWordAt w _ i

omit [Fintype H] in
/-- A port typed by some twist is typed by its twist at `κ`. -/
theorem typesPort_portTwist (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {j : ℕ} {b : Bool} {u : H}
    (h : TypesPort T lo st (fun h => (pv h).right) P (j, b) u) :
    TypesPort T lo st (fun h => (pv h).right) P (j, b) (portTwist T lo P κ (j, b)) := by
  cases b
  · simp only [TypesPort, portTwist, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [inv_mul_cancel_left]
    exact I.typed j _ h
  · simp only [TypesPort, portTwist, ↓reduceIte] at h ⊢
    exact I.typed j _ h

/-- **The global slot at a typed key** (Lemmas 14.34 and 14.37): at a port typed by the product of the
lift `l0` and the twist of the member `g`, the letter at `i` of the word of the port, read from `l0` under `g` at the
lift after the letters before it, reads as a principal global slot the image of the global slot of the start of its
label under the list of `g` times its decorations. -/
theorem globalSlot_tdKey [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (j : ℕ) (b : Bool) (l0 : H) (g : 𝕄)
    (i : ℕ) (t' : DecoLetter) (ht : (decoWordAt P j b)[i]? = some t')
    (h : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l0 * g.right)) :
    ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st t'.2.1).1 (st t'.2.1).2))),
      is.val = (D₀.start t'.2.1 (lo t'.1)).val ∧
      (⟨RT.letterSort ((𝓡).sel ((𝓡).after l0 ((((decoWordAt P j b).take i).map Prod.fst).map lo)) g t').1,
          RT.readerSlot ((𝓡).sel ((𝓡).after l0 ((((decoWordAt P j b).take i).map Prod.fst).map lo)) g t').1
            ((𝓡).sel ((𝓡).after l0 ((((decoWordAt P j b).take i).map Prod.fst).map lo)) g t').2⟩ :
        Σ s, Fin (RT.slots s)) = listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv t') ⟨_, is⟩ := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp ht
  have hRW := readWord_memberRef hτ pv I.pos I.lo_tl I.mate I.dual I.sortDual D₀ untyped hcount P κ st I.typed j b l0
    g h
  rw [den_memberRef] at hRW
  have hlenR : i < ((𝓡).readWord l0 g (decoWordAt P j b)).length :=
    lt_of_lt_of_eq hi ((𝓡).length_readWord l0 g (decoWordAt P j b)).symm
  have hlenT : i < (typedDecoPortWord T lo tl P j b l0).length := by
    have := congrArg List.length hRW
    rw [List.length_map] at this
    rw [← this]; exact hlenR
  have e1 : ((𝓡).readWord l0 g (decoWordAt P j b))[i]? =
      some ((𝓡).sel ((𝓡).after l0 ((((decoWordAt P j b).take i).map Prod.fst).map lo)) g t') := by
    rw [List.getElem?_eq_getElem hlenR, (𝓡).getElem_readWord l0 g (decoWordAt P j b) i hlenR]
    obtain ⟨_, hti⟩ := List.getElem?_eq_some_iff.mp ht
    rw [hti]
    rfl
  have e2 : ((𝓡).readWord l0 g (decoWordAt P j b))[i]? =
      some ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).selOf g.left
        ((typedDecoPortWord T lo tl P j b l0)[i]'hlenT)) := by
    rw [hRW, List.getElem?_map, List.getElem?_eq_getElem hlenT]
    rfl
  have hsel := Option.some.inj (e1.symm.trans e2)
  have hmap := congrArg (fun w => w[i]?) (map_decoPair_typedDecoPortWord hτ pv I.mate I.dual P j b l0)
  simp only [List.getElem?_map] at hmap
  rw [List.getElem?_eq_getElem hlenT, getElem?_typedDecoWordAt T lo tl loT hτ pv D₀ untyped hcount P κ, ht] at hmap
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
  obtain ⟨herase, hdeco⟩ := hmap
  simp only [DecoLetter.erase, Prod.mk.injEq] at herase
  obtain ⟨hletter, hlab⟩ := herase
  obtain ⟨is, his, hglob⟩ := selOf_typesPort_pair hτ st I.pos I.lo_tl I.dual I.sortDual D₀ untyped hcount P pv κ
    I.typed j b l0 g h _ (List.getElem_mem hlenT)
  rw [← hlab]
  refine ⟨is, ?_, ?_⟩
  · have hun : untyped (loT ((typedDecoPortWord T lo tl P j b l0)[i]'hlenT).1) = lo t'.1 := by
      rw [hletter]
      exact (congrArg untyped (I.lo_tl t'.1 _)).trans (I.untyped_lo _ _)
    rw [his]
    exact congrArg (fun a => (D₀.start _ a).val) hun
  · rw [hsel]
    rw [hdeco] at hglob
    exact hglob

/-- **Typed entries read their slots at `tdCl`** (Lemmas 14.34 and 14.36): a carried entry whose
lift is the running lift from a
lift typing its port with the twist of its member reads at the lift `tdCl` gives it the slot of its lift. -/
theorem slotLinks_tdCl [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (ev : AccTerm → 𝕄)
    (L : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H))
    (hL : ∀ p ∈ L, EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev p) :
    (𝓡).SlotLinks P (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ) ev L := by
  intro p hp t' ht'
  obtain ⟨l0, hl0, hty⟩ := hL p hp
  obtain ⟨is₁, his₁, h₁⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I _ _ l0 (ev p.1.1) _ t' ht'
    hty
  obtain ⟨is₂, his₂, h₂⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I _ _
    (portTwist T lo P κ (p.1.2.1.1, p.1.2.1.2.2) * (ev p.1.1).right⁻¹) (ev p.1.1) _ t' ht'
    (by rw [inv_mul_cancel_right]; exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I hty)
  have his : is₁ = is₂ := Fin.ext (his₁.trans his₂.symm)
  subst his
  have key := h₂.trans h₁.symm
  unfold tdCl
  rw [hl0]
  have k2 := val_eq_of_sigma_eq (f := RT.slots) key
  simpa only [RecordDatum.readerSlot_val] using k2

/-- **A position carried in global slots holds the slot of its letter at `tdCl`.** -/
theorem tdCarried_slot [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {d : ℕ} {c : CExpr RT.signature}
    {y : List (Fin d)} {t : ℕ × ℕ × Bool} {i : ℕ} {g : 𝕄} (h : TDCarried T lo hτ pv D₀ P st c y t i g) :
    ∃ t', (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' ∧
      slotVal y i = (((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').2 : ℕ) := by
  obtain ⟨⟨u, hu⟩, t', a, iv, is, ht', -, hy, his, hglob⟩ := h
  obtain ⟨is₂, his₂, h₂⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I t.1 t.2.2
    (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) g t.2.1 t' ht'
    (by rw [inv_mul_cancel_right]; exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I hu)
  have : is = is₂ := Fin.ext (his.trans his₂.symm)
  subst this
  refine ⟨t', ht', ?_⟩
  rw [hy]
  have k2 := val_eq_of_sigma_eq (f := RT.slots) (hglob.trans h₂.symm)
  simp only [RecordDatum.readerSlot_val] at k2
  exact k2

end TD

end SymPlGH.Record.Direct
