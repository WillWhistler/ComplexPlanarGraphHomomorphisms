module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtTabP

/-!
# The tables of the unions at the left outer identities, as a program

Lemma 14.36 (the decoration clause: the table of the node of the strip at the
member `k`), Theorem 14.1 and Section 14 (the programs of the record).

At a key of a word subdivision, with the left lift `ρL` of its left outer identity, the table of the union at the
table `t` and the member `m` is the word table of the typed copy of the node of the key at the lift of the copy in the
orientation `true`, at the key `(true, ρL, m)` and the column and class of `t` (`unionTabProgram`, `unionTabProgram_run`); that is
`tabIdx` at the typed address of the copy (`unionTabProgram_tabIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits liftTableBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (natMulProgram natMulProgram_run)
open EvenProg (addP addP_run getDP getDP_run)

section Tables

variable {E Ctx : Type} {eE : BitEncoding E} {bits : BitEncoding Ctx} (ctxP : Program E Ctx eE bits)
  {H : Type} [Group H] [Fintype H]
  (wptP : Program Ctx (List (H × H)) bits (liftTableBits H)) (L0P : Program Ctx ℕ bits NB) (tw BC nG : ℕ)
  (ρLP : Program ((ℕ × H × (ℕ × Bool) × ℕ) × E) H (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
    (liftBits H))

/-- **The table of the union of a key at the table `t` and the member `m`, as a program**: `L0 + addr · tw + key`,
`addr` the address of the typed copy of the node of the key at the lift of the copy from the left lift `ρL` in the
orientation `true`, and `key` the number of `(true, ρL, m)` at the table `t`. -/
def unionTabProgram : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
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
  let ρL : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) H J (liftBits H) := ρLP.comp aeP
  let permP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) H J (liftBits H) :=
    (projectFirst _ _).comp (getDP jProgram (wptP.comp cP) (1, 1))
  let lProgram : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) H J (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) fun q : H × H => q.1⁻¹ * q.2).comp
      (permP.fanout ρL)
  let hP : Program H ℕ (liftBits H) NB := ofFiniteDomain (liftBits H) NB fun h => ((Fintype.equivFin H h : Fin _) : ℕ)
  let addrProgram : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ J NB :=
    addP (constant _ NB 1) (addP (natMulProgram jProgram (constant _ NB (Fintype.card H))) (hP.comp lProgram))
  let keyP : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ J NB :=
    addP (natMulProgram (addP (natMulProgram (addP (constant _ NB (Fintype.card H)) (hP.comp ρL)) (constant _ NB nG))
      ((ofFiniteDomain (finBitEncoding nG) NB fun i => (i : ℕ)).comp mP)) (constant _ NB BC)) tP
  addP (L0P.comp cP) (addP (natMulProgram addrProgram (constant _ NB tw)) keyP)

/-- Running the union table program reads the table at the computed index. -/
theorem unionTabProgram_run (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (t : ℕ) (m : Fin nG) :
    (unionTabProgram ctxP wptP L0P tw BC nG ρLP).run ((a, e), (t, m)) =
      L0P.run (ctxP.run e) + ((1 + (a.2.2.1.1 * Fintype.card H + (Fintype.equivFin H
        ((((wptP.run (ctxP.run e)).getD a.2.2.1.1 (1, 1)).1)⁻¹ * ρLP.run (a, e)) : ℕ))) * tw +
        (((Fintype.card H + (Fintype.equivFin H (ρLP.run (a, e)) : ℕ)) * nG + m) * BC + t)) := by
  simp only [unionTabProgram, addP_run, natMulProgram_run, Program.comp_run, Program.fanout_run, constant_run, getDP_run,
    projectFirst_run, projectSecond_run, ofFiniteDomain_run]

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} (eG : G ≃ Fin nG)

/-- **The table of the union is the word table of the typed copy at the key `(true, ρL, m)`** (`tabIdx`), at the table
`t = col · classes + K`, when the width of a node is `tabWidth` and `BC` the number of the tables. -/
theorem unionTabProgram_tabIdx (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (m : Fin nG) (col : Fin M.blocks) (K : Fin VC.classes)
    (htw : tw = tabWidth VC (Fintype.card H) nG) (hBC : BC = M.blocks * VC.classes) :
    (unionTabProgram ctxP wptP L0P tw BC nG ρLP).run ((a, e), (coreWtTOf col K, m)) =
      tabIdx VC (Fintype.equivFin H) eG (L0P.run (ctxP.run e))
        (1 + (a.2.2.1.1 * Fintype.card H + (Fintype.equivFin H
          ((((wptP.run (ctxP.run e)).getD a.2.2.1.1 (1, 1)).1)⁻¹ * ρLP.run (a, e)) : ℕ)))
        true (ρLP.run (a, e)) (eG.symm m) col K := by
  rw [unionTabProgram_run, tabIdx, tabKeyEquiv_val, Equiv.apply_symm_apply, hBC, htw]
  simp only [coreWtTOf, Bool.toNat_true]
  ring

end Tables

end SymPlGH.Evaluation.Odd.Record
