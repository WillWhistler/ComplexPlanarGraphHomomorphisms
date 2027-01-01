module

public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL

/-!
# The outputs of the walk in the relifting algebra keep the re-lift

Lemma 14.37, at the typed datum, read in the labelled frame of Lemma 14.34 (the input of the second arm of a composite
is re-lifted at the lift of the output of the first).

In the relifting algebra (`liftSelReliftTD`) the move by `1` at a lift is the retyping from that lift. A term is kept
by the retyping from a lift where it is retyped there already. An input retyped at a right lift where it is stale
(`rtR`) is kept by the retyping from the left lift of its untyped letters (`retypeRef_rtR`), since retyping twice is
retyping from the last lift (`retypeRef_retypeRef`). The output handle of the walk that retypes its output so
(`tdHoutLRR`) keeps the untyped selected word of `tdHoutLR` (`den_tdHoutLRR`) and has the typed letters of its untyped
letters from their left lift (`letters_tdHoutLRR`). Where the outputs of the leaves are kept by the retyping from the
left lift of their output words, every output of the walk is (`retypeRef_outOL`): a composite outputs the output of its
second arm, and a tensor product the concatenation of the outputs of its arms, the second read from the lift after the
letters of the first. So at a composite the output of the first arm is kept by the re-lift of the input of the second
arm (`compRelifts_relift`, the premise `hone` of the walk).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Walk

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

/-! ## The re-lift of the outputs -/

include hτ hmate in
/-- **The outputs of the walk are kept by the retyping from the left lift of their output words** (Lemma 14.34), under a
condition `OK` passed from a composite to its arms (the second on the output of the first) and from a tensor product to
its arms on the parts of the input they read, where the outputs of the composites are those of their second arms, the
outputs of a tensor product are those of its first arm then its second, the output letters of the first arm of a tensor
product have the permutation of its output word, and the outputs of the leaves are kept by the retyping from the left
lift of their output words (`hleaf`). -/
theorem retypeRef_outOL [RT.PrincipalReaders] {S : CouponSignature R₀.letters} {d : ℕ} (code : RT.Perms ↪ Fin d)
    (inProgram outP : CExpr S → H) (ws : WordProgram) (HoutL : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (OK : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (hOKc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK (.comp f g) y off ρ σ →
      OK f (y.take (nVars f)) off ρ σ ∧
        OK g (y.drop (nVars f)) (off + nWord f) ρ
          (outOL code act inProgram outP ws (ART) HoutL f (y.take (nVars f)) off ρ σ) ∧
        outP (.comp f g) = outP g)
    (hOKt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK (.tensor f g) y off ρ σ →
      OK f (y.take (nVars f)) off (permLift (outP g) ρ)
          ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            ((ART).take (inLen ws f) σ)) ∧
        OK g (y.drop (nVars f)) (off + nWord f) ρ ((ART).drop (inLen ws f) σ) ∧
        outP (.tensor f g) = outP g * outP f ∧
        selPerm T untyped (DecoSel.den PT DT (outOL code act inProgram outP ws (ART) HoutL f (y.take (nVars f)) off
          (permLift (outP g) ρ) ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((ART).take (inLen ws f) σ))).1) = outP f)
    (hleaf : ∀ c : CExpr S, IsLeafC c → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK c y off ρ σ →
      retypeRef T readers hreaders untyped hun act PT DT lo P (permLift (outP c) ρ) (HoutL c y off ρ σ).1 =
        (HoutL c y off ρ σ).1) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK s y off ρ σ →
      retypeRef T readers hreaders untyped hun act PT DT lo P (permLift (outP s) ρ)
          (outOL code act inProgram outP ws (ART) HoutL s y off ρ σ).1 =
        (outOL code act inProgram outP ws (ART) HoutL s y off ρ σ).1 := by
  intro s
  induction s with
  | comp f g _ ihg =>
      intro y off ρ σ h
      obtain ⟨-, hg, ho⟩ := hOKc f g y off ρ σ h
      simp only [outOL]
      rw [ho]
      exact ihg _ _ _ _ hg
  | tensor f g ihf ihg =>
      intro y off ρ σ h
      obtain ⟨hf, hg, ho, hp⟩ := hOKt f g y off ρ σ h
      simp only [outOL]
      change retypeRef T readers hreaders untyped hun act PT DT lo P (permLift (outP (.tensor f g)) ρ) (.cat _ _) =
        .cat _ _
      simp only [retypeRef]
      rw [hp, ho, show permLift (outP g * outP f) ρ = permLift (outP f) (permLift (outP g) ρ) by
          simp only [permLift, mul_inv_rev, mul_assoc],
        show outP f * permLift (outP f) (permLift (outP g) ρ) = permLift (outP g) ρ by
          simp only [permLift, mul_inv_cancel_left],
        ihf _ _ _ _ hf, ihg _ _ _ _ hg]
  | occ k => exact hleaf _ trivial
  | read a => exact hleaf _ trivial
  | table l s t => exact hleaf _ trivial
  | identity w => exact hleaf _ trivial
  | cup w => exact hleaf _ trivial
  | cap w => exact hleaf _ trivial
  | select ls => exact hleaf _ trivial

include hτ hmate in
/-- **At a composite the output of the first arm keeps the re-lift of the input of the second** in the relifting
algebra (the premise `hone` of the walk; Lemma 14.34), where the condition passed along the walk gives at the first arm
of every composite visited by the walk the condition `OK` of `retypeRef_outOL` on its moved input, and the input word
of the second arm has the permutation of the output word of the first (`hflow`). -/
theorem compRelifts_relift [RT.PrincipalReaders] {S : CouponSignature R₀.letters} {d : ℕ} (code : RT.Perms ↪ Fin d)
    (inProgram outP : CExpr S → H) (ws : WordProgram) (HoutL : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (OK : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (hOKc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK (.comp f g) y off ρ σ →
      OK f (y.take (nVars f)) off ρ σ ∧
        OK g (y.drop (nVars f)) (off + nWord f) ρ
          (outOL code act inProgram outP ws (ART) HoutL f (y.take (nVars f)) off ρ σ) ∧
        outP (.comp f g) = outP g)
    (hOKt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK (.tensor f g) y off ρ σ →
      OK f (y.take (nVars f)) off (permLift (outP g) ρ)
          ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            ((ART).take (inLen ws f) σ)) ∧
        OK g (y.drop (nVars f)) (off + nWord f) ρ ((ART).drop (inLen ws f) σ) ∧
        outP (.tensor f g) = outP g * outP f ∧
        selPerm T untyped (DecoSel.den PT DT (outOL code act inProgram outP ws (ART) HoutL f (y.take (nVars f)) off
          (permLift (outP g) ρ) ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((ART).take (inLen ws f) σ))).1) = outP f)
    (hleaf : ∀ c : CExpr S, IsLeafC c → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel), OK c y off ρ σ →
      retypeRef T readers hreaders untyped hun act PT DT lo P (permLift (outP c) ρ) (HoutL c y off ρ σ).1 =
        (HoutL c y off ρ σ).1)
    (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (Inv : (ART).Sel → Prop)
    (C : CExpr S → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (C' : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → Prop) (lift : Fin R₀.letters → H)
    (hflow : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H) (σ : (ART).Sel), Inv σ →
      isIslandC (.comp f g) = false → occReadNode carries f g = false →
      EvenProg.FlowIL code act inProgram outP ws (ART) HoutL carries isIslandC C C' lift (.comp f g) y off ρ h t σ →
        OK f (y.take (nVars f)) off ρ ((ART).move h (permLift (inProgram f) ρ) σ) ∧ inProgram g = outP f) :
    EvenProg.CompRelifts code act inProgram outP ws (ART) HoutL carries isIslandC Inv C C' lift := by
  intro f g y off ρ h t σ hσ hI hO hF
  obtain ⟨hok, hio⟩ := hflow f g y off ρ h t σ hσ hI hO hF
  apply Subtype.ext
  rw [liftSelRelift_move_one_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ (act_mul_of hτ.act), hio]
  exact retypeRef_outOL lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS code inProgram outP ws HoutL OK
    hOKc hOKt hleaf f _ _ _ _ hok

end Walk

end SymPlGH.Record.Direct
