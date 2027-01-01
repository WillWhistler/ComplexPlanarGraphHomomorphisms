module

public import SymPlGH.Paper.Section14PlusStringClasses
public import SymPlGH.Core.MalTsevCompactness

/-!
# The sets of the strings at the class `none` (proof of Lemma 14.36)

When every summand has a class (`F.cls ω = some _`), every string reaches a class (`StringReach.reach_isSome`): the
three rules only read classes of summands. So the set of the tuples whose string reaches `none` is empty
(`StringReach.stringSet_none`), and it is preserved by every operation (`StringReach.stringSet_none_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH

namespace StringReach

variable {D : RibbonDiagram} {Z Ω K G Nm Off : Type*} [Group G] [SMul G Nm]
  (F : StringReach D Z Ω (Option K) G Nm Off)

/-- **Every string reaches a class** when every summand has one. -/
theorem reach_isSome (hcls : ∀ ω, (F.cls ω).isSome) :
    ∀ (Y : ℕ) (a : G) (z : Z) (ς : Off) (ω : Ω), (F.reach Y a z ς ω).isSome := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro a z ς ω
    rw [reach]
    split
    · exact hcls _
    · exact hcls _
    · split
      · exact ih _ (by omega) _ _ _ _
      · split
        · exact ih _ (by omega) _ _ _ _
        · exact hcls _
    · split
      · split
        · rename_i hH
          obtain ⟨⟨ω', -, he⟩, -⟩ := Classical.choose_spec hH
          rw [← he]
          exact hcls _
        · exact hcls _
      · exact hcls _

/-- **No tuple reaches the class `none`** when every summand has a class. -/
theorem stringSet_none (hcls : ∀ ω, (F.cls ω).isSome) (Inv : Z → Prop) (Y : ℕ) (a : G) (ς : Off) (ω : Ω)
    (z : Z) : ¬ F.stringSet Inv Y a ς ω none z := fun ⟨_, h⟩ => by
  have := F.reach_isSome hcls Y a z ς ω
  rw [h] at this
  exact Bool.false_ne_true this

/-- **The set of the class `none` is preserved by every operation.** -/
theorem stringSet_none_preserved {d m : ℕ} (F : StringReach D (Fin m → Fin d) Ω (Option K) G Nm Off)
    (hcls : ∀ ω, (F.cls ω).isSome) (op : Fin d → Fin d → Fin d → Fin d) (Inv : (Fin m → Fin d) → Prop) (Y : ℕ) (a : G)
    (ς : Off) (ω : Ω) : PreservesRelation op (F.stringSet Inv Y a ς ω none) :=
  fun z₁ _ _ h₁ _ _ => absurd h₁ (F.stringSet_none hcls Inv Y a ς ω z₁)

end StringReach

end SymPlGH.Paper.Section14Record
