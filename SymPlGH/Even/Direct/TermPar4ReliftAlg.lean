module

public import SymPlGH.Even.Direct.TermPar4Relift
public import SymPlGH.Even.Direct.TermPar4Walk

/-!
# The relifting typed terms keep four terms keyed jointly

Lemmas 14.34, 14.36 and 14.37, at the typed datum, read at the lifts
(Lemmas 13.25, 13.27, 13.28 and 14.37).

The relifting algebra (`liftSelReliftTD`) moves a term at a lift `l` by the move of the walk and retypes it from `l`.
Both commute with pruning (`pruneSel_moveTyped`, `pruneSel_retypeRef`), the move keeps four terms keyed jointly
(`par4_move`) and so does the retyping (`par4_retypeRef`); so the relifting algebra is a representation of the selected
words by typed terms whose moves keep four terms keyed jointly (`par4SelAlgRelift`, an instance of `par4SelAlgTyped`),
and the walk lemmas `par4_outOL` and `par4_rowVisitsAt` hold for it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Relifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  {ι : Type} (pv : ι → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : ι → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DZ" z => tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ

/-- **The relifting typed terms keep four terms keyed jointly** (`par4_move`, `par4_retypeRef`): the instance of
`Par4SelAlg` at the move of the walk followed by the retyping from the lift of the move, whose representations are the
relifting algebras (`par4SelAlg_relift_A`). -/
def par4SelAlgRelift : Par4SelAlg lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun :=
  par4SelAlgTyped lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hunlo
    (fun z g l τ' => retypeRef T readers hreaders untyped hun act PT (DZ z) lo P l
      (moveTyped T readers hreaders untyped hun act PT (DZ z) g l τ'))
    (fun z g l τ' h => noDupRef_retypeRef T readers hreaders untyped hun act PT (DZ z) lo P l _
      (noDupRef_moveTyped T readers hreaders untyped hun act PT (DZ z) g l τ' h))
    (fun z g l τ' h =>
      (untypeSel_den_retypeRef lo tl loT hτ P (D₀ z) untyped hcount (fun h => (pv z h).left) κ hun hunlo hlo hdual l _
        (noDupRef_moveTyped T readers hreaders untyped hun act PT (DZ z) g l τ' h)).trans
      (den_moveTyped T readers hreaders untyped hun act PT (DZ z) hS
        (refCons_typed T untyped lo tl P (DZ z) hmate hdual hlo hunlo) g τ' l h))
    (fun zs g μ l σ _ hP hg hc => by
      have e : (fun w => pruneSel PT (retypeRef T readers hreaders untyped hun act PT (DZ (zs w)) lo P l
          (moveTyped T readers hreaders untyped hun act PT (DZ (zs w)) (g w) l (σ w)))) =
          fun w => retypeRef T readers hreaders untyped hun act PT (DZ (zs w)) lo P l
            (moveTyped T readers hreaders untyped hun act PT (DZ (zs w)) (g w) l (pruneSel PT (σ w))) :=
        funext fun w => by
          rw [pruneSel_retypeRef (hmate := hmate) (hdual := hdual), pruneSel_moveTyped]
      rw [e]
      exact par4_retypeRef (hτ := hτ) (hmate := hmate) (hdual := hdual)
        (hrtD := fun w => untypeSel_den_retypeRef lo tl loT hτ P (D₀ (zs w)) untyped hcount
          (fun h => (pv (zs w) h).left) κ hun hunlo hlo hdual)
        (h := par4_move lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ hun hlo
          hdual hmate hunlo hinj g hP l hg hc) ..)

/-- The representations of `par4SelAlgRelift` are the relifting algebras. -/
theorem par4SelAlg_relift_A (z : ι) :
    (par4SelAlgRelift lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hinj hS).A z =
      liftSelReliftTD lo tl loT hτ P (D₀ z) untyped hcount (fun h => (pv z h).left) κ hun hunlo hlo hdual hmate hS :=
  rfl

end Relifts

end SymPlGH.Record.Direct
