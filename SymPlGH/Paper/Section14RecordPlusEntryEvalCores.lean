module

public import SymPlGH.Even.Direct.TD.TDWalkConds

/-!
# The expansion `D⁺` has no island cores (Section 14.10, proof of Lemma 14.23)

The walk of an entry of the table of `D⁺` asks a condition `Qo` at the nodes of the island cores. The expansion `D⁺`
has no island cores, so the condition is `False` (`noCoresQ`): no node fits it (`not_nodesFit_noCores`), the condition
of the walk along the output of an island core never holds (`not_tdWalkC'_noCores`), and every fact asked at the nodes
where it holds is vacuous (`expandsO_noCores`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The condition at the nodes of the island cores of `D⁺`**: there are none. -/
def noCoresQ {n : ℕ} {S : CouponSignature n} {d : ℕ} {H : Type} : CExpr S → List (Fin d) → ℕ → H → Prop :=
  fun _ _ _ _ => False

/-- **No node fits the condition of the island cores.** -/
theorem not_nodesFit_noCores {n : ℕ} {S : CouponSignature n} {d : ℕ} {H : Type} [Group H] (outP : CExpr S → H)
    (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) : ¬ NodesFit outP noCoresQ s y off ρ :=
  fun h => NodesFit.here outP s y off ρ h

/-- **Every node where the condition of the island cores holds expands**, vacuously. -/
theorem expandsO_noCores {n : ℕ} {S : CouponSignature n} {d : ℕ} {H : Type} (X : CompressedExpansion S)
    (ws : WordProgram) : ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), noCoresQ s y off ρ →
      ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps) :=
  fun _ _ _ _ h => h.elim

section Walk

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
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


variable {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram)
  (code : RT.Perms ↪ Fin d)
  (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **The condition of the walk along the output of an island core never holds on `D⁺`**: it asks the condition of
the island cores at the node itself. -/
theorem not_tdWalkC'_noCores (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (τ : (liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD).Sel) :
    ¬ TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP noCoresQ s y off ρ τ :=
  fun h => not_nodesFit_noCores outP s y off ρ h.1

end Walk

end SymPlGH.Paper.Section14Record
