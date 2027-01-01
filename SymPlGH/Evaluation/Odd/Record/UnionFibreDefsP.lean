module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtTabP
public import SymPlGH.Evaluation.Summation.UnionFibreDefs

/-!
# The unions of the fibres of tables at a list of keys, as a program

Lemma 14.36 (the decoration clause), Theorem 14.1 and Section 14 (the programs
of the record).

On an environment, the keys, the start, the tables of a key at a table and a member, and the label of a key are read
by programs; the unions of the fibres of the tables of every key at every table (`unionBlocks`) are then a program
(`unionBlocksProgram`, `unionBlocksProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run natMulProgram natMulProgram_run)
open EvenProg (addP addP_run getDP getDP_run appP appP_run singleProgram singleProgram_run)
open SymPlGH.Evaluation.Summation (FoldDef FoldDefs foldDefsBits foldDefBits fibreRefBits framePieceBits
  frameDefBits FramePiece unionFibreDefs unionBlocks)

/-- **A concatenation over the numbers below a product** is the concatenation over the rows of the concatenations
over the columns. -/
theorem flatMap_range_mul {α : Type} (f : ℕ → List α) (L nt : ℕ) :
    (List.range (L * nt)).flatMap f =
      (List.range L).flatMap fun i => (List.range nt).flatMap fun t => f (i * nt + t) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append,
        List.flatMap_map]
      simp

section Program

variable {E : Type} {eE : BitEncoding E} {κ : Type} {eκ : BitEncoding κ} {r : ℕ} (nG nt : ℕ)
  (keysProgram : Program E (List κ) eE (listBitEncoding eκ)) (sP : Program E ℕ eE NB)
  (tabP : Program ((κ × E) × (ℕ × Fin nG)) ℕ
    (prodBitEncoding (prodBitEncoding eκ eE) (prodBitEncoding NB (finBitEncoding nG))) NB)
  (ℓP : Program (κ × E) ℕ (prodBitEncoding eκ eE) NB) (code : Fin nG → Fin r) (dk : κ)

/-- The input of a block: a table, a key number and the environment. -/
abbrev ubBits (eE : BitEncoding E) : BitEncoding (ℕ × (ℕ × E)) := prodBitEncoding NB (prodBitEncoding NB eE)

/-- **The unions of the fibres of the tables of a key at a table, as a program** on `(t, (i, e))`. -/
def unionBlockProgram : Program (ℕ × (ℕ × E)) (FoldDefs r) (ubBits eE) (foldDefsBits r) :=
  let J := ubBits eE
  let tJ : Program (ℕ × (ℕ × E)) ℕ J NB := projectFirst _ _
  let iJ : Program (ℕ × (ℕ × E)) ℕ J NB := (projectFirst _ _).comp (projectSecond _ _)
  let eJ : Program (ℕ × (ℕ × E)) E J eE := (projectSecond _ _).comp (projectSecond _ _)
  let aJ : Program (ℕ × (ℕ × E)) κ J eκ := getDP iJ (keysProgram.comp eJ) dk
  let sJ : Program (ℕ × (ℕ × E)) ℕ J NB :=
    addP (sP.comp eJ) (natMulProgram (addP (natMulProgram iJ (constant _ NB nt)) tJ) (constant _ NB (nG + 1)))
  let M := prodBitEncoding (finBitEncoding nG) J
  let mM : Program (Fin nG × (ℕ × (ℕ × E))) (Fin nG) M (finBitEncoding nG) := projectFirst _ _
  let xM : Program (Fin nG × (ℕ × (ℕ × E))) (ℕ × (ℕ × E)) M J := projectSecond _ _
  let fibP : Program (Fin nG × (ℕ × (ℕ × E))) (FoldDef r) M (foldDefBits r) :=
    (constant _ frameDefBits []).fanout ((optionSome (fibreRefBits r)).comp
      ((tabP.comp (((aJ.comp xM).fanout (eJ.comp xM)).fanout ((tJ.comp xM).fanout mM))).fanout
        ((ℓP.comp ((aJ.comp xM).fanout (eJ.comp xM))).fanout
          ((ofFiniteDomain (finBitEncoding nG) (finBitEncoding r) code).comp mM))))
  let pcP : Program (Fin nG × (ℕ × (ℕ × E))) FramePiece M framePieceBits :=
    (constant _ (listBitEncoding NB) []).fanout (singleProgram (addP (sJ.comp xM)
      ((ofFiniteDomain (finBitEncoding nG) NB fun i => (i : ℕ)).comp mM)))
  let uP : Program (ℕ × (ℕ × E)) (FoldDef r) J (foldDefBits r) :=
    (mapWithProgram (constant J (listBitEncoding (finBitEncoding nG)) (List.finRange nG)) pcP).fanout
      (constant _ (optionBitEncoding (fibreRefBits r)) none)
  appP (mapWithProgram (constant J (listBitEncoding (finBitEncoding nG)) (List.finRange nG)) fibP) (singleProgram uP)

/-- Running the union block program computes the union block of the key. -/
theorem unionBlockProgram_run (t i : ℕ) (e : E) :
    (unionBlockProgram nG nt keysProgram sP tabP ℓP code dk).run (t, (i, e)) =
      unionFibreDefs nG (sP.run e + (i * nt + t) * (nG + 1))
        (fun m => tabP.run (((keysProgram.run e).getD i dk, e), (t, m))) (ℓP.run ((keysProgram.run e).getD i dk, e)) code := by
  simp only [unionBlockProgram, appP_run, singleProgram_run, mapWithProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    projectFirst_run, projectSecond_run, optionSome_run, getDP_run, addP_run, natMulProgram_run, ofFiniteDomain_run,
    unionFibreDefs, List.ofFn_eq_map]

/-- **The unions of the fibres of tables at the keys of an environment, as a program.** -/
def unionBlocksProgram : Program E (FoldDefs r) eE (foldDefsBits r) :=
  flatMapWithProgram (EvenProg.rangeOfProgram eκ |>.comp keysProgram)
    (flatMapWithProgram (constant _ (listBitEncoding NB) (List.range nt)) (unionBlockProgram nG nt keysProgram sP tabP ℓP code dk))

/-- **The program runs the unions** at the keys, the start, the tables and the labels read by the programs. -/
theorem unionBlocksProgram_run (e : E) :
    (unionBlocksProgram nG nt keysProgram sP tabP ℓP code dk).run e =
      unionBlocks nG nt (fun a t m => tabP.run ((a, e), (t, m))) (fun a => ℓP.run (a, e)) code dk (keysProgram.run e)
        (sP.run e) := by
  simp only [unionBlocksProgram, flatMapWithProgram_run, Program.comp_run, EvenProg.rangeOfProgram_run, constant_run,
    unionBlockProgram_run, unionBlocks, flatMap_range_mul]
  refine List.flatMap_congr fun i _ => List.flatMap_congr fun t ht => ?_
  have ht' : t < nt := List.mem_range.mp ht
  have hdiv : (i * nt + t) / nt = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht', Nat.zero_add]
  have hmod : (i * nt + t) % nt = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht']
  rw [hdiv, hmod]

end Program

end SymPlGH.Evaluation.Odd.Record
