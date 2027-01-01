module

public import SymPlGH.Evaluation.Odd.Record.UnionTabP

/-!
# The tables of the unions at the left outer identities at a twisted member, as a program

Section 12 (the decoration clause: the table of the node of the strip at the
member `k`), Section 14 (the reference edge `E_{a,b}` is where the two lifts of a coupon can
differ; at a completed occurrence the twist `α_g` becomes `α_{a⁻¹ g a} A_{t_f(ρ)}`), Lemma 14.38.

The left outer identity of a word subdivision reads the typed copy of the node of its key at the lift `π⁻¹ ρL` of the
copy in the orientation `true`, `π` the permutation of the node and `ρL` the left lift of the identity; the right key
reads it at `stripLift` of the right lift `ρ`. When the child of the subdivision is twisted the two lifts differ, and
the copy at the left lift is read with a member whose right part is the change of lift `stripTwistOf`
(`mul_stripTwistOf`). The program `unionTabSP` is `unionTabProgram` at the member moved by that change of lift
(`unionTabSP_run`, `unionTabSP_tabIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits liftTableBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg (getDP getDP_run)

section Twist

variable {H : Type} [Group H]

/-- **The change of lift at a left outer identity**: from the lift `π⁻¹ ρL` of the copy read at the left lift `ρL` to
the lift of the copy read at the right lift `ρ` in the orientation `b` (`π⁻¹ ρ` forward, `ρ` backward). -/
def stripTwistOf (π ρL ρ : H) (b : Bool) : H :=
  (π⁻¹ * ρL)⁻¹ * (if b then π⁻¹ * ρ else ρ)

/-- **The lift of the copy at the left lift moved by the change of lift is the lift of the copy at the right lift.** -/
theorem mul_stripTwistOf (π ρL ρ : H) (b : Bool) :
    π⁻¹ * ρL * stripTwistOf π ρL ρ b = if b then π⁻¹ * ρ else ρ := by
  unfold stripTwistOf
  group

end Twist

section Tables

variable {E Ctx : Type} {eE : BitEncoding E} {bits : BitEncoding Ctx} (ctxP : Program E Ctx eE bits)
  {H : Type} [Group H] [Fintype H]
  (wptP : Program Ctx (List (H × H)) bits (liftTableBits H)) (L0P : Program Ctx ℕ bits NB) (tw BC nG : ℕ)
  (ρLP : Program ((ℕ × H × (ℕ × Bool) × ℕ) × E) H (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
    (liftBits H))
  (shift : H → Fin nG → Fin nG)

/-- **The table of the union of a key at the table `t` and the member `m` moved by the change of lift, as a
program**: `unionTabProgram` at the member `shift r m`, `r` the change of lift `stripTwistOf` from the copy of the node of
the key at the left lift `ρL` to its copy at the right lift of the key, in the orientation of the key. -/
def unionTabSP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
    (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
      (prodBitEncoding NB (finBitEncoding nG))) NB :=
  let J := prodBitEncoding (prodBitEncoding (stripSiteBits (H := H) (prodBitEncoding NB BB)) eE)
    (prodBitEncoding NB (finBitEncoding nG))
  let aeP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ((ℕ × H × (ℕ × Bool) × ℕ) × E) J
    (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE) := projectFirst _ _
  let tP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ J NB :=
    (projectFirst _ _).comp (projectSecond _ _)
  let mP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) (Fin nG) J (finBitEncoding nG) :=
    (projectSecond _ _).comp (projectSecond _ _)
  let aP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) (ℕ × H × (ℕ × Bool) × ℕ) J
    (stripSiteBits (prodBitEncoding NB BB)) := (projectFirst _ _).comp aeP
  let cP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) Ctx J bits :=
    ctxP.comp ((projectSecond _ _).comp aeP)
  let jProgram : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ J NB :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp aP)))
  let bP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) Bool J BB :=
    (projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp aP)))
  let ρP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) H J (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp aP)
  let ρL : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) H J (liftBits H) := ρLP.comp aeP
  let permP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) H J (liftBits H) :=
    (projectFirst _ _).comp (getDP jProgram (wptP.comp cP) (1, 1))
  let sP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) (Fin nG) J (finBitEncoding nG) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
        (prodBitEncoding BB (finBitEncoding nG))))) (finBitEncoding nG)
      fun q : H × H × H × Bool × Fin nG => shift (stripTwistOf q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2).comp
      (permP.fanout (ρL.fanout (ρP.fanout (bP.fanout mP))))
  (unionTabProgram ctxP wptP L0P tw BC nG ρLP).comp (aeP.fanout (tP.fanout sP))

/-- Running the shifted union table program reads the table at the shifted index. -/
theorem unionTabSP_run (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (t : ℕ) (m : Fin nG) :
    (unionTabSP ctxP wptP L0P tw BC nG ρLP shift).run ((a, e), (t, m)) =
      (unionTabProgram ctxP wptP L0P tw BC nG ρLP).run ((a, e), (t, shift (stripTwistOf
        (((wptP.run (ctxP.run e)).getD a.2.2.1.1 (1, 1)).1) (ρLP.run (a, e)) a.2.1 a.2.2.1.2) m)) := by
  simp only [unionTabSP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, getDP_run]

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} (eG : G ≃ Fin nG)

/-- **The table of the union at the moved member is the word table of the typed copy at the key `(true, ρL, m')`**
(`tabIdx`), `m'` the member `m` moved by the change of lift, at the table `t = col · classes + K`. -/
theorem unionTabSP_tabIdx (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (m : Fin nG) (col : Fin M.blocks)
    (K : Fin VC.classes) (htw : tw = tabWidth VC (Fintype.card H) nG) (hBC : BC = M.blocks * VC.classes) :
    (unionTabSP ctxP wptP L0P tw BC nG ρLP shift).run ((a, e), (coreWtTOf col K, m)) =
      tabIdx VC (Fintype.equivFin H) eG (L0P.run (ctxP.run e))
        (1 + (a.2.2.1.1 * Fintype.card H + (Fintype.equivFin H
          ((((wptP.run (ctxP.run e)).getD a.2.2.1.1 (1, 1)).1)⁻¹ * ρLP.run (a, e)) : ℕ)))
        true (ρLP.run (a, e)) (eG.symm (shift (stripTwistOf (((wptP.run (ctxP.run e)).getD a.2.2.1.1 (1, 1)).1)
          (ρLP.run (a, e)) a.2.1 a.2.2.1.2) m)) col K := by
  rw [unionTabSP_run, unionTabProgram_tabIdx ctxP wptP L0P tw BC nG ρLP VC eG a e _ col K htw hBC]

end Tables

end SymPlGH.Evaluation.Odd.Record
