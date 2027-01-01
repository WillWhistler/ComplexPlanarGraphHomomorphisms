module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkCondsB

/-!
# The table blocks of the walk at the relift are transports

See Lemmas 14.34 and 14.37, at the lifts of the letters (Lemma 13.25).

The tables of core labels lie inside the island cores (`CExpr.CoreTablesIn`). When every table label other than the
transport label is a core label, a condition at every node holds outside the island cores with the table entries
there transports, so neither strip coupons (`nodesFitB_leafOK`); at the blocks of the walk at the relift where the
condition of the walk holds with that condition outside the island cores, the blocks are fit for the leaf programs
(`TDLeafOK`, `tdLeafOK_of_tdWalkC`: the hypothesis `hCk` of the walk at the relift).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)
  (island : CExpr S → Bool) {coreL stripL : ℕ → Bool} (trLabel : ℕ)

end Fit

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))
  {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram) (outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (stripL : ℕ → Bool) (trLabel : ℕ)

set_option quotPrecheck false in
/-- The relifting algebra. -/
local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

/-- **Under the condition of the walk at the relift with the table entries outside the island cores transports, a
block is fit for the leaf programs** (the hypothesis `hCk` of the walk at the relift). -/
theorem tdLeafOK_of_tdWalkC {Q Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} (s : CExpr S) (y : List (Fin d))
    (off : ℕ) (ρ : H) (h : RT.Perms) (t : H) (σ : (AR).Sel)
    (hC : TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC
      (fun s y off ρ => Q s y off ρ ∧ isStripT stripL trLabel s = false ∧ TDLeafOK trLabel s) Qb Qo s y off ρ h t σ) :
    TDLeafOK trLabel s :=
  (NodesFitB.here outP isIslandC s y off ρ hC.1).2.2

end Relift

end SymPlGH.Record.Direct
