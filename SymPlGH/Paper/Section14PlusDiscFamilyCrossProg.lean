module

public import SymPlGH.Paper.Section14PlusDiscFamilyCrossChi

/-! Printing all the crossings that wrap a detached subtree (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run dropP dropP_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}


variable (Cat) in
def crossPrefix (ws : WordProgram) (s : Bool) (D : List (ℕ × Bool)) (f0 : ℕ) : List (DTok P) :=
  (D.mapIdx fun n q => (n, q)).flatMap fun nq =>
    (2, [sDetPort Cat ws s, [nq.2]], none, [], f0 + 2 * sWLen Cat ws (D.drop nq.1)) ::
      Term.stoks (sChiTerm Cat ws s [nq.2])


variable (Cat) in
def crossFlat (ws : WordProgram) (rs : List (ℕ × Bool)) : List (ℕ × Bool) :=
  rs.map fun r => (Cat.flatAddr ws r.1, r.2)

theorem tdOf_crossWraps (ws : WordProgram) (s : Bool) (Δ : SDisc P) :
    ∀ (rs : List (ℕ × Bool)),
      tdOf Cat ws (sCrossWraps Cat ws s rs Δ) =
        (crossPrefix Cat ws s (crossFlat Cat ws rs) (tdOf Cat ws Δ).2 ++ (tdOf Cat ws Δ).1,
          (tdOf Cat ws Δ).2 + 2 * sWLen Cat ws (crossFlat Cat ws rs))
  | [] => by simp [sCrossWraps, crossFlat, crossPrefix, sWLen, spellW]

  | r :: rs => by
    let q := (Cat.flatAddr ws r.1,r.2)
    have h : sCrossWraps Cat ws s (r :: rs) Δ =
        .wrap (sDetPort Cat ws s) [q] (sChiTerm Cat ws s [q]) (sCrossWraps Cat ws s rs Δ) := rfl
    have he : crossFlat Cat ws (r :: rs) = q :: crossFlat Cat ws rs := rfl
    rw [h, tdOf_wrap, tdOf_crossWraps ws s Δ rs, he]
    simp only [wrapT, crossPrefix, sMapIdx_pair_cons, List.flatMap_cons, List.flatMap_map, List.drop_zero,
      List.drop_succ_cons, sWLen_cons ws q (crossFlat Cat ws rs), List.cons_append, List.append_assoc, Prod.mk.injEq]
    constructor
    · congr 1
      · congr 1; ring_nf
    · ring

variable (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
  (plensP : Program Y (List ℕ) eY (listBitEncoding NB))
  (side : Program Y Bool eY BB)
  (DP : Program Y (List (ℕ × Bool)) eY RB) (tdP : Program Y (TD P) eY (TDB P))

def detWrapOneP : Program ((ℕ × (ℕ × Bool)) × Y) (List (DTok P)) (prodBitEncoding NQB eY) (dtoksBits P) :=
  let q := (projectSecond NB PB).comp (entProgram (eI := eY) NQB)
  let n := (projectFirst NB PB).comp (entProgram (eI := eY) NQB)
  let f0 := (projectSecond (dtoksBits P) NB).comp (inProgram tdP)
  let rest := sWLenP (inProgram plensP) (dropP n (inProgram DP))
  consP (sdtokP (constant _ NB 2) (consP (sDetPortP CP (inProgram wsP) (inProgram side)) (singleProgram (singleProgram q)))
      (constant _ _ none) (constant _ _ []) (addP f0 (addP rest rest)))
    (sChiTermTP CP (inProgram wsP) (inProgram side) q)

/-- **The wraps by a list of ports**, on tokens with the length of the front, as a program. -/
def detWrapsTP : Program Y (TD P) eY (TDB P) :=
  let tot := sWLenP plensP DP
  (appP (flatMapWithProgram (enumProgram DP) (detWrapOneP CP wsP plensP side DP tdP))
    ((projectFirst (dtoksBits P) NB).comp tdP)).fanout
    (addP ((projectSecond (dtoksBits P) NB).comp tdP) (addP tot tot))

theorem detWrapsTP_run (y : Y) (hl : plensP.run y = wordLens (Cat.plusProgram (wsP.run y))) :
    (detWrapsTP CP wsP plensP side DP tdP).run y =
      (crossPrefix Cat (wsP.run y) (side.run y) (DP.run y) (tdP.run y).2 ++ (tdP.run y).1,
       (tdP.run y).2 + 2 * sWLen Cat (wsP.run y) (DP.run y)) := by
  simp only [detWrapsTP, Program.fanout_run, appP_run, flatMapWithProgram_run, enumProgram_run, addP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, sWLenP_run (wsP.run y) plensP DP y hl, Prod.mk.injEq]
  refine ⟨?_, by ring⟩
  congr 1
  unfold crossPrefix
  apply List.flatMap_congr
  intro nq _
  simp only [detWrapOneP, consP_run, sdtokP_run, singleProgram_run, constant_run, addP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, sDetPortP_run, dropP_run,
    sWLenP_run (wsP.run y) (inProgram plensP) (dropP _ (inProgram DP)) (nq, y) hl, sChiTermTP_run]
  simp only [two_mul]


def crossFlatP : Program Y (List (ℕ × Bool)) eY RB :=
  mapWithProgram DP ((flatAddrP CP (inProgram wsP)
    ((projectFirst NB BB).comp (entProgram PB))).fanout ((projectSecond NB BB).comp (entProgram PB)))

theorem crossFlatP_run (y : Y) :
    (crossFlatP CP wsP DP).run y = crossFlat Cat (wsP.run y) (DP.run y) := by
  simp only [crossFlatP, mapWithProgram_run, Program.fanout_run, flatAddrP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, inProgram_run, entProgram_run, crossFlat]

/-- The wraps at a crossing, on the raw output of the reference program. -/
def sCrossWrapsTP : Program Y (TD P) eY (TDB P) :=
  detWrapsTP CP wsP plensP side (crossFlatP CP wsP DP) tdP

theorem sCrossWrapsTP_run (y : Y) (hl : plensP.run y = wordLens (Cat.plusProgram (wsP.run y)))
    (Δ : SDisc P) (ht : tdP.run y = tdOf Cat (wsP.run y) Δ) :
    (sCrossWrapsTP CP wsP plensP side DP tdP).run y =
      tdOf Cat (wsP.run y) (sCrossWraps Cat (wsP.run y) (side.run y) (DP.run y) Δ) := by
  rw [sCrossWrapsTP, detWrapsTP_run CP wsP plensP side _ tdP y hl, crossFlatP_run, ht, tdOf_crossWraps]


end SymPlGH.Paper.Section14Record
