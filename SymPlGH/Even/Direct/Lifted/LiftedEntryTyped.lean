module

public import SymPlGH.Even.Direct.TD.TDCarriedTypedLists
public import SymPlGH.Even.Direct.TD.TDCarriedSlots
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeCarried

/-!
# The carried entries at the lifts are typed

Lemma 14.34, read at the typed datum (Lemmas 14.34 and 14.37).

A carried entry is typed (`EntryTyped`) when its lift is the running lift from a lift `l₀` that types its port with the
twist of its member. The global slot of a letter read at a typing lift does not depend on the typing lift
(`globalSlot_tdKey`), so a typed entry reads at the carried lift `tdCl` the sort of the typed letter and the slot it
reads at its own lift (`sort_tdCl_of_typed`, `slot_tdCl_of_typed`): no agreement of the twist of the port with the
twist of the run is needed. The carried positions of a recipe at a right lift (`passCarriedLL`) are typed when the
sides of its atoms are typed at the lifts their words are read from (`SidesTypedLL`, `passCarriedLL_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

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

/-! ## A typed entry read at the carried lift -/

/-- **The principal global slots of a letter read at a typing lift and at the carried lift agree**
(Lemmas 14.34 and 14.37): both are the image of the global slot of the start of its label under the list of the member
times its decorations. -/
theorem globalSlot_tdCl_of_typed [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (t : ℕ × ℕ × Bool) (g : 𝕄)
    (l₀ : H) (t' : DecoLetter) (ht' : (decoWordAt P t.1 t.2.2)[t.2.1]? = some t')
    (hT : TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) (l₀ * g.right)) :
    (⟨RT.letterSort ((𝓡).sel ((𝓡).after l₀ ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)) g t').1,
        RT.readerSlot ((𝓡).sel ((𝓡).after l₀ ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)) g t').1
          ((𝓡).sel ((𝓡).after l₀ ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)) g t').2⟩ :
      Σ s, Fin (RT.slots s)) =
      ⟨RT.letterSort ((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').1,
        RT.readerSlot ((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').1
          ((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').2⟩ := by
  obtain ⟨is₁, his₁, h₁⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I t.1 t.2.2 l₀ g t.2.1 t'
    ht' hT
  obtain ⟨is₂, his₂, h₂⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I t.1 t.2.2
    (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) g t.2.1 t' ht'
    (by rw [inv_mul_cancel_right]; exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I hT)
  have his : is₁ = is₂ := Fin.ext (his₁.trans his₂.symm)
  subst his
  exact h₁.trans h₂.symm

/-- **A typed entry reads at the carried lift the slot of its own lift.** -/
theorem slot_tdCl_of_typed [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (t : ℕ × ℕ × Bool)
    (g : 𝕄) (l₀ : H)
    (t' : DecoLetter) (ht' : (decoWordAt P t.1 t.2.2)[t.2.1]? = some t')
    (hT : TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) (l₀ * g.right)) :
    (((𝓡).sel ((𝓡).after l₀ ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)) g t').2 : ℕ) =
      ((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').2 := by
  have e := val_eq_of_sigma_eq (f := RT.slots)
    (globalSlot_tdCl_of_typed T lo tl loT hτ pv D₀ untyped hcount P κ st I t g l₀ t' ht' hT)
  simp only [RecordDatum.readerSlot_val] at e
  exact e

/-! ## The carried positions of a recipe at a right lift -/

variable (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (outP : CExpr R₀.signature → H)
  (pl : H → ℕ × Bool → H)

/-- **The sides of the atoms of a recipe are typed at a right lift**: every word of an atom read from the lift
`pl ρ` of its port at the right lift `ρ` of the atom, a composite at `ρ`, a tensor product its first arm at the left
lift of the output of the second. -/
def SidesTypedLL (ev : AccTerm → 𝕄) : H → Recipe → ℕ → ℕ → List AccTerm → Prop
  | ρ, .coupon l s t, offW, offV, ms =>
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev (pl ρ (ra s, false)) (segs (ra s)) ms ∧
        SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev (pl ρ (ra t, false)) (segs (ra t))
          (if NT.listOne l then cw (offW + inWords NT ws l (ra s) (ra t)) else cv offV)
  | _, .identity _, _, _, _ => True
  | _, .cup _, _, _, _ => True
  | ρ, .cap w, _, _, ms =>
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev (pl ρ (ra w, true)) (dualSegs (segs (ra w)))
          (ms.take (segs (ra w)).length) ∧
        SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev (pl ρ (ra w, false)) (segs (ra w))
          (ms.drop (segs (ra w)).length)
  | ρ, .comp f g, offW, offV, ms =>
      SidesTypedLL ev ρ f offW offV ms ∧
        SidesTypedLL ev ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      SidesTypedLL ev (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV
          (armIn NT ws ra cutsAt segs f g offV ms) ∧
        SidesTypedLL ev ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

variable (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (X : CompressedExpansion R₀.signature) (carries : Fin R₀.signature.coupons → Bool)

/-- **The carried positions of a recipe at a right lift are typed when the sides of its atoms are**
(Lemmas 14.34 and 14.37; as `passCarriedRL_typed`): at a recipe typed by segments, with the counts of its atoms, entered
with one member per source segment. -/
theorem passCarriedLL_typed
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop) (ev : AccTerm → 𝕄) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
      ms.length = (r.segSrc segs ra).length →
      SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP pl ev ρ r offW offV ms →
      ∀ p ∈ passCarriedLL NT ws ra cutsAt segs cw cv 𝓡 P outP pl ρ r offW offV ms,
        EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev p
  | ρ, .coupon l s t, offW, offV, ms, _, _, _, hS, p, hp => by
      obtain ⟨hSs, hSt⟩ := hS
      cases hL : NT.listOne l
      · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hSt
        simp only [passCarriedLL, hL, Bool.false_eq_true, ↓reduceIte] at hp
        cases hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | none => simp [hk] at hp
        | some k =>
            simp only [hk, List.mem_append] at hp
            rcases hp with hp | hp
            · exact entryTyped_carriedAtL T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ _ hSs p hp
            · cases hd : decoderLeg NT ws l (ra t) k with
              | none =>
                  simp only [hd] at hp
                  exact entryTyped_carriedAtL T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ _ hSt p hp
              | some _ =>
                  simp only [hd] at hp
                  refine entryTyped_carriedAtL T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ _ ?_ p hp
                  rw [List.dropLast_eq_take]
                  exact segsTyped_take T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ _ hSt
      · simp only [hL, ↓reduceIte] at hSt
        simp only [passCarriedLL, hL, ↓reduceIte, List.mem_append] at hp
        rcases hp with hp | hp
        · cases hi : inReadOf NT ws l (ra s) (ra t) with
          | none => simp [hi] at hp
          | some _ =>
              simp only [hi] at hp
              exact entryTyped_freshCarriedL T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ _ _ hSs p hp
        · exact entryTyped_freshCarriedL T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ _ _ hSt p hp
  | _, .identity _, _, _, _, _, _, _, _, p, hp => by simp [passCarriedLL] at hp
  | _, .cup _, _, _, _, _, _, _, _, p, hp => by simp [passCarriedLL] at hp
  | ρ, .cap w, offW, offV, ms, hW, _, hl, hS, p, hp => by
      have hSw := hS.2
      have hcut := hW.2
      simp only [passCarriedLL, List.mem_map] at hp
      obtain ⟨ci, hci, rfl⟩ := hp
      have hi := (hcut ci.1 (List.fst_mem_of_mem_zipIdx hci)).1
      have hn : ms.length = (segs (ra w)).length + (segs (ra w)).length := by
        simp [hl, Expr.segSrc, dualSegs]
      have hm : ci.1.1 < (ms.drop (segs (ra w)).length).length := by
        rw [List.length_drop]
        omega
      refine ⟨_, rfl, ?_⟩
      simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hm]
      exact typesPort_of_segsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ hSw ci.1.1 hi hm
  | ρ, .comp f g, offW, offV, ms, hW, hA, hl, hS, p, hp => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      simp only [passCarriedLL, List.mem_append] at hp
      rcases hp with hp | hp
      · exact passCarriedLL_typed TableOK ev ρ f offW offV ms hWf hA.1 hl hS.1 p hp
      · exact passCarriedLL_typed TableOK ev ρ g _ _ _ hWg hA.2
          (by rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries _ f offW offV ms hWf hA.1 hl,
            length_eq_of_key ht]) hS.2 p hp
  | ρ, .tensor f g, offW, offV, ms, hW, hA, hl, hS, p, hp => by
      simp only [Expr.segSrc, List.length_append] at hl
      simp only [passCarriedLL, List.mem_append] at hp
      rcases hp with hp | hp
      · exact passCarriedLL_typed TableOK ev _ f _ _ _ hW.1 hA.1 (by simp [armIn]; omega) hS.1 p hp
      · exact passCarriedLL_typed TableOK ev ρ g _ _ _ hW.2 hA.2 (by simp; omega) hS.2 p hp

end TD

end SymPlGH.Record.Direct
