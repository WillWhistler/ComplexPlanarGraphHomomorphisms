module

public import SymPlGH.Even.Direct.Replay.ReplayOracleLift
public import SymPlGH.Even.Direct.TD.TDCarriedSlots
public import SymPlGH.Even.Direct.Typed.TypedRecipePasses

/-!
# The steps of the elimination at the typed datum

Lemmas 14.34, 14.36 and 14.37, read at the typed datum (Lemma 14.24).

Through any reading whose words are read from their lifts (`WordLifts`), when the segments of every port decorate its
word, the runs of a port read the letters of its word (`runLettersR_of_wordLifts`) and lead from the lift of the port
to the lift of its other end (`portLiftsR_of_wordLifts`).

At the typed datum the admissible values (`TDAdm`) do not look at the expression, and the reading of the variables
(`TDReads`) and the carried positions in global slots (`TDCarried`) look at it only through the kinds of its variables.
A rotation and a cap keep the kinds of the variables (`varKinds_rotNode`, `varKinds_capNode`), and a tensor product
lists those of its arms one after the other, so the three pass to the parts of the steps of the elimination
(`tdReads_same`, `tdReads_tensor`, `tdCarried_same`, `tdCarried_tensorL`, `tdCarried_tensorR`). The top label is the
root list of the leaves, the leaves at the occurrence variables being labels (`inl_rootListAt`). With the laws of the
reading at the typed datum and its carried slots, these are the hypotheses of the steps over the typed word program,
the typed addresses and the segments of the addresses they copy (`stepHypsR_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The runs of the ports through a reading -/

section RunsR

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] (rd : MemberReading R₀ RT)
    (P : DecoProgram)
  {ws : WordProgram} {PW : ℕ → DecoWord} {X : CompressedExpansion RT.signature} {lw : ℕ × Bool → rd.Lift}
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)

/-- **A list of members is the list of the values of as many frames.** -/
theorem map_eval_frames {G : Type} [Group G] (ms : List G) :
    ((List.range ms.length).map AccTerm.frame).map (AccTerm.eval (fun _ => 1) fun j => ms.getD j 1) = ms := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [AccTerm.eval, h2]

end RunsR

/-! ## The root list of labels -/

section RootList

variable {n : ℕ} {S : CouponSignature n} {N G : Type} [Group N] [Group G] {φ : G →* MulAut N}

end RootList

/-! ## The steps at the typed datum -/

section TDSteps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
set_option quotPrecheck false in
local notation "𝓓" => tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ

variable (Fr : (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Prop) (ws : WordProgram)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (XT : CompressedExpansion RT.signature) (isLeaf : ℕ → Bool)

end TDSteps

end SymPlGH.Record.Direct
