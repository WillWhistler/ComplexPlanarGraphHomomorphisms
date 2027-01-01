module

public import SymPlGH.Even.Direct.LiftSelReliftWalk

/-!
# The output handles of the walk retyping their outputs

Lemma 14.37, at the typed datum, read in the labelled frame of Section 14.

In the relifting algebra the input of the second arm of a composite is retyped at the left lift of its untyped letters
(the move by `1` there), so the walk needs the outputs of its leaves retyped there already. An output handle `Hout`
retyping its output at the left lift of the untyped letters of the output where it is stale (`rtOut`, by `rtR`) keeps
the untyped selected word of `Hout` (`den_rtOut`), outputs the typed word of its untyped letters from their left lift
(`letters_rtOut`), and its output is kept by the retyping from the left lift of its output word (`retypeRef_rtOut`),
since retyping twice is retyping from the last lift. These are the premise `hleaf` of `retypeRef_outOL` and the law
`leafTypedO` of the walk at the handle `rtOut tdHoutLR`; with them the outputs of the first arms of the composites keep
the re-lift (`compRelifts_rtOut`, the premise `hone` of the walk) under the conditions of `retypeRef_outOL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Handle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T untyped lo tl P DT hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (lo x)) hunlo

include hτ in
/-- **An input retyped at a right lift where it is stale is kept by the retyping from the left lift of its untyped
letters.** -/
theorem retypeRef_rtR [RT.PrincipalReaders] (ρ : H) (σ : (ART).Sel) :
    retypeRef T readers hreaders untyped hun act PT DT lo P (leftLift T.σ (TSel.letters ((ART).den σ)) ρ)
        (rtR T readers hreaders untyped hun act PT DT hunlo hS HC lo P ρ σ).1 =
      (rtR T readers hreaders untyped hun act PT DT hunlo hS HC lo P ρ σ).1 := by
  have e := rtR_val T readers hreaders untyped hun act PT DT hunlo hS HC lo P (act_one_of hτ.act hτ.mul) ρ σ
  exact (congrArg (retypeRef T readers hreaders untyped hun act PT DT lo P _) e).trans
    ((retypeRef_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate _ _ σ.1 σ.2).trans e.symm)

variable {S : CouponSignature R₀.letters} {d : ℕ}

/-- **An output handle retyping its outputs** (Section 14): the output of `Hout` retyped at the left lift of
its untyped letters at the right lift where it is stale. -/
def rtOut [RT.PrincipalReaders]
    (Hout : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel) (s : CExpr S) (y : List (Fin d)) (off : ℕ)
    (ρ : H) (σ : (ART).Sel) : (ART).Sel :=
  rtR T readers hreaders untyped hun act PT DT hunlo hS HC lo P ρ (Hout s y off ρ σ)

include hτ in
/-- The retyping output handle keeps the untyped selected word of the handle. -/
theorem den_rtOut [RT.PrincipalReaders]
    (Hout : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel) (s : CExpr S) (y : List (Fin d))
    (off : ℕ) (ρ : H) (σ : (ART).Sel) :
    (ART).den (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout s y off ρ σ) =
      (ART).den (Hout s y off ρ σ) :=
  den_rtR T readers hreaders untyped hun act PT DT hunlo hS HC lo P (act_one_of hτ.act hτ.mul)
    (untypeSel_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual) ρ _

include hτ in
/-- **The output of the retyping output handle is kept by the retyping from the left lift of its output word** (the
premise `hleaf` of `retypeRef_outOL`), where the untyped letters of the output of the handle have the permutation
`p`. -/
theorem retypeRef_rtOut [RT.PrincipalReaders]
    (Hout : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel) (s : CExpr S)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel) {p : H}
    (hp : wordPerm T.σ (TSel.letters ((ART).den (Hout s y off ρ σ))) = p) :
    retypeRef T readers hreaders untyped hun act PT DT lo P (permLift p ρ)
        (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout s y off ρ σ).1 =
      (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout s y off ρ σ).1 := by
  rw [← hp, permLift_wordPerm]
  exact retypeRef_rtR lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS ρ _

variable (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr S → H) (ws : WordProgram)

include hτ in
/-- **At the handle retyping its outputs the outputs of the first arms of the composites keep the re-lift** (the
premise `hone` of the walk at `rtOut Hout`; Section 14), under the condition `OK` of `retypeRef_outOL`, where the
untyped letters of the outputs of `Hout` at the leaves have the permutations of their output words (`hperm`) and the
condition passed along the walk gives `OK` at the first arms with the input word of the second arm the output word of
the first (`hflow`). -/
theorem compRelifts_rtOut [RT.PrincipalReaders] (Hout : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (OK : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (hOKc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK (.comp f g) y off ρ σ →
      OK f (y.take (nVars f)) off ρ σ ∧
        OK g (y.drop (nVars f)) (off + nWord f) ρ
          (outOL code act inProgram outP ws (ART) (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS
            Hout) f (y.take (nVars f)) off ρ σ) ∧
        outP (.comp f g) = outP g)
    (hOKt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK (.tensor f g) y off ρ σ →
      OK f (y.take (nVars f)) off (permLift (outP g) ρ)
          ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            ((ART).take (inLen ws f) σ)) ∧
        OK g (y.drop (nVars f)) (off + nWord f) ρ ((ART).drop (inLen ws f) σ) ∧
        outP (.tensor f g) = outP g * outP f ∧
        selPerm T untyped (DecoSel.den PT DT (outOL code act inProgram outP ws (ART)
          (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout) f (y.take (nVars f)) off
          (permLift (outP g) ρ) ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((ART).take (inLen ws f) σ))).1) = outP f)
    (hperm : ∀ c : CExpr S, IsLeafC c → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK c y off ρ σ →
      wordPerm T.σ (TSel.letters ((ART).den (Hout c y off ρ σ))) = outP c)
    (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (Inv : (ART).Sel → Prop)
    (C : CExpr S → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (C' : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → Prop) (lift : Fin R₀.letters → H)
    (hflow : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H) (σ : (ART).Sel), Inv σ →
      isIslandC (.comp f g) = false → occReadNode carries f g = false →
      EvenProg.FlowIL code act inProgram outP ws (ART)
        (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout) carries isIslandC C C' lift
        (.comp f g) y off ρ h t σ →
        OK f (y.take (nVars f)) off ρ ((ART).move h (permLift (inProgram f) ρ) σ) ∧ inProgram g = outP f) :
    EvenProg.CompRelifts code act inProgram outP ws (ART)
      (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout) carries isIslandC Inv C C'
      lift :=
  compRelifts_relift lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS code inProgram outP ws
    (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout) OK hOKc hOKt
    (fun c hc y off ρ σ h => retypeRef_rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout
      c y off ρ σ (hperm c hc y off ρ σ h))
    carries isIslandC Inv C C' lift hflow

end Handle

end SymPlGH.Record.Direct
