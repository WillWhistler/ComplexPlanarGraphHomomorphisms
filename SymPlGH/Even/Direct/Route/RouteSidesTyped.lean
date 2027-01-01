module

public import SymPlGH.Even.Direct.Route.RouteAddrLifts
public import SymPlGH.Even.Direct.Lifted.LiftedEntryTyped
public import SymPlGH.Even.Direct.TD.TDLeafBridges
public import SymPlGH.Even.Direct.Elim.ElimOwnerSides

/-!
# The sides of the atoms of an owner at the lifts of the cap halves

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.24).

Read at the lifts of the cap halves (`capLiftR`: the dual half of a cap word at the lift of the cap, every other word at
its left lift), the sides of the atoms of a recipe typed at the typed datum (`SidesTypedLL`) are the sides typed at the
twists of the members (`SidesTypedH`), when the twist of every member is the member read at the leaves at twist one and
the frames at `ν` (`sidesTypedLL_of_sidesTypedH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Sides

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (outP : CExpr R₀.signature → H)

omit [Fintype H] in
/-- **The lift of the word of an address port**: the left lift of its word, by the permutations of the outputs. -/
theorem addrLiftR_false (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (ρ : H) (a : ℕ) :
    capLiftR outP ρ (a, false) = leftLift T.σ ((ws.word a).map X.letterOf) ρ := by
  simp only [capLiftR, addrLiftR, Bool.false_eq_true, ↓reduceIte, houtP, outLettersC, portWordAt]
  rfl

/-- **The sides of the atoms of a recipe are typed at the typed datum at the lifts of the cap
halves** (Lemmas 14.24 and 14.37) when they are typed at the twists of the members, the twist of
every member being the member read at
the twists `lf` of the leaves and `ν` of the frames. -/
theorem sidesTypedLL_of_sidesTypedH (hX : X.letterOf = lo)
    (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {lf ν : ℕ → H}
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (hev : ∀ m, (ev m).right = m.eval lf ν) :
    ∀ (r : Recipe) (ρ : H) (offW offV : ℕ) (ms : List AccTerm),
      SidesTypedH T lo st (fun h => (pv h).right) P X NT ws ra cutsAt segs cw cv (fun m => m.eval lf ν)
        ρ r offW offV ms →
      SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP (capLiftR outP) ev ρ
        r offW offV ms
  | .coupon l s t, ρ, offW, offV, ms, hS => by
      obtain ⟨hs, ht⟩ := hS
      subst hX
      refine ⟨?_, ?_⟩
      · rw [addrLiftR_false T X ws outP houtP]
        exact segsTyped_of_segTypedL T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev hev _ _ _ hs
      · rw [addrLiftR_false T X ws outP houtP]
        exact segsTyped_of_segTypedL T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev hev _ _ _ ht
  | .identity _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _ => trivial
  | .cap w, ρ, offW, offV, ms, hS => by
      obtain ⟨hd, hw⟩ := hS
      subst hX
      refine ⟨?_, ?_⟩
      · show SegsTyped T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev (capLiftR outP ρ (ra w, true)) _ _
        simp only [capLiftR, ↓reduceIte]
        exact segsTyped_of_segTypedL T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev hev _ _ _ hd
      · rw [addrLiftR_false T X ws outP houtP]
        exact segsTyped_of_segTypedL T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev hev _ _ _ hw
  | .comp f g, ρ, offW, offV, ms, hS =>
      ⟨sidesTypedLL_of_sidesTypedH hX houtP ev hev f ρ offW offV ms hS.1,
        sidesTypedLL_of_sidesTypedH hX houtP ev hev g ρ _ _ _ hS.2⟩
  | .tensor f g, ρ, offW, offV, ms, hS => by
      refine ⟨?_, sidesTypedLL_of_sidesTypedH hX houtP ev hev g ρ _ _ _ hS.2⟩
      have e : permLift (outP (recipeC NT ws ra cutsAt g)) ρ =
          leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ := by
        rw [houtP]
        rfl
      show SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP (capLiftR outP) ev
        (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV _
      rw [e]
      exact sidesTypedLL_of_sidesTypedH hX houtP ev hev f _ offW offV _ hS.1

/-- **The sides of a recipe at values of the typed datum** (Lemmas 14.24 and 14.37): typed at the lifts of the cap
halves when they are typed at the twists of the members read at the twists of the values. -/
theorem sidesTypedLL_at (hX : X.letterOf = lo) (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (r : Recipe) (ρ : H) (offW offV : ℕ) (ms : List AccTerm)
    (h : SidesTypedH T lo st (fun h => (pv h).right) P X NT ws ra cutsAt segs cw cv
      (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) ρ r offW offV ms) :
    SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP (capLiftR outP)
      (AccTerm.eval leaf fr) ρ r offW offV ms :=
  sidesTypedLL_of_sidesTypedH T lo tl loT hτ pv D₀ untyped hcount P κ st X NT ws ra cutsAt segs cw cv outP hX houtP
    (AccTerm.eval leaf fr) (fun m => right_eval_twists T hτ (fun _ => rfl) (fun _ => rfl) m) r ρ offW offV ms h

end Sides

end SymPlGH.Record.Direct
