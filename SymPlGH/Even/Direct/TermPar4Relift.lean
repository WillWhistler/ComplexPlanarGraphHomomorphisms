module

public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Even.Direct.TermPar4Retype

/-!
# Four terms moved in the relifting algebra are keyed jointly

Lemmas 14.34, 14.36 and 14.37, at the typed datum, read at the lifts
(Lemmas 13.25, 13.27, 13.28 and 14.37).

A move of the relifting algebra (`liftSelReliftTD`) at a lift `l` carries the labels to the start lifts of the
references (`moveTyped`) and retypes the terms from `l` (`retypeRef`). Four terms keyed jointly at `μ` and moved by
labels `g j` at `l` are keyed jointly at `l` when the pairs `⟨g j, l⁻¹ μ⟩` lie in `Γ` and their lists commute
(`par4_relift`): the carried move keys them at `l` with the pairs `⟨g j, l⁻¹ μ⟩ · x j` (`par4_move`), and retyping from
`l` keeps the pairs that key them (`par4_retypeRef`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) (hS : T.ActsOnSorts readers hreaders act)

set_option quotPrecheck false in
local notation "AR4" j => liftSelReliftTD lo tl loT hτ P (D₀ j) untyped hcount (fun h => (pv j h).left) κ hun hunlo
  hlo hdual hmate hS

end Relift

end SymPlGH.Record.Direct
