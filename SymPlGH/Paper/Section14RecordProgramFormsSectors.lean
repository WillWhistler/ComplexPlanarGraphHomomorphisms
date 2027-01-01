module

public import SymPlGH.Paper.Section14RecordProgramFormsPTree
public import SymPlGH.Paper.Section14RecordProgramFormsChain

/-!
# The sectors and pairs of sectors with their forms, read by machines (proof of Lemma 14.21)

From the tables of the input, the sector of an unshaded dart and the pair of sectors at two darts, with their forms,
are trees of steps (`tSectorF`, `tPairF`); on the tables of an instance they are those of the record of `D₀`
(`tSectorF_seed`, `tPairF_seed`). Machines read them (`sectorPFT`, `pairPFT`), with the word of each rotated node:
the dual of a class wire of the site.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run addP addP_run subP subP_run isNatProgram isNatProgram_run
  ltP ltP_run)

/-! ## The trees from the tables -/

section Tables

variable (C : EntranceCodes) (B : EntranceBoxData) (w : Bool → List ℕ → ℕ → ℕ) (b : BoardIn)

/-- The incidence leg of the sector of a dart. -/
def tDartKeepDual (d : ℕ) : ℕ := keepDual (tSite b d).2.2.length (tOffset b (tSiteIdx b d)) (tSector b d)

/-- The sector of an unshaded dart with its form, as a tree of steps. -/
def tSectorF (d : ℕ) : FTree :=
  sectorF C B (tSite b d).1 (tWeight w (tSite b d)) (tSite b d).2.2.length (tOffset b (tSiteIdx b d)) (tSector b d)

/-- The pair of sectors at two darts with its form, as a tree of steps. -/
def tPairF (dR dL : ℕ) : FTree :=
  pairFN C B (tDartKeep b dR) (tDartKeep b dL) (tDartKeepDual b dR) (tDartKeepDual b dL) (tSectorF C B w b dR)
    (tSectorF C B w b dL) (tItems b dR).length

end Tables

section Seed

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (B : EntranceBoxData) (x : Input D) (w : Bool → List ℕ → ℕ → ℕ)

theorem tDartKeepDual_seed (d : Fin (board D x).dartCount) : tDartKeepDual (seedTables x) d.val = dartKeepDual x d := by
  simp only [tDartKeepDual, tSite_seed, tSiteIdx_seed, tOffset_seed, tSector_seed, dartKeepDual, halfDegree]

theorem tSectorF_seed (d : Fin (board D x).dartCount) :
    tSectorF C B w (seedTables x) d.val = dartF C x (siteWeight x w) B d := by
  simp only [tSectorF, tSite_seed, tSiteIdx_seed, tOffset_seed, tSector_seed, dartF, tWeight_seed, halfDegree]

theorem tPairF_seed (dR dL : Fin (board D x).dartCount) :
    tPairF C B w (seedTables x) dR.val dL.val = pairF C x (siteWeight x w) B dR dL := by
  simp only [tPairF, pairF, tSectorF_seed, tDartKeep_seed, tDartKeepDual_seed, tItems_seed]

end Seed

/-! ## The machines -/

section Machines

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B)

/-- The word of one inverse letter. -/
def dualLetterProgram {J : Type} {eJ : BitEncoding J} (c : Program J ℕ eJ NB) : Program J Word eJ wordBits :=
  singleProgram (c.fanout (constant _ BB true))

@[simp] theorem dualLetterProgram_run {J : Type} {eJ : BitEncoding J} (c : Program J ℕ eJ NB) (j : J) :
    (dualLetterProgram c).run j = [(c.run j, true)] := rfl

/-- The class wire `W_{s,j}` of the site of a dart. -/
def dartClassP (j : Program DartIn ℕ dartInBits NB) : Program DartIn ℕ dartInBits NB :=
  M.classWire.comp ((shoreOfP siteP).fanout (dartHalfP.fanout j))

@[simp] theorem dartClassP_run (j : Program DartIn ℕ dartInBits NB) (a : DartIn) :
    (dartClassP M j).run a = C.classWire (tSite a.2 a.1).1 (tSite a.2 a.1).2.2.length (j.run a) := by
  simp [dartClassP, M.classWire_run, siteP_run]

/-- **The sector of an unshaded dart with its form, read by machines** (`sectorF`). -/
def sectorPFT : PFTree DartIn dartInBits :=
  let s := shoreOfP siteP
  let m := dartHalfP
  let o := dartOffsetP
  let k := sectorP
  let kd := keepDualP m o k
  let key := dartKeyP M.toEntranceMachines
  let smj (j : Program DartIn ℕ dartInBits NB) : Program DartIn (Bool × ℕ × ℕ) dartInBits bnnBits :=
    s.fanout (m.fanout j)
  let wb (g : Program DartIn (List ℕ) dartInBits LNB) : PFTree DartIn dartInBits :=
    .box (M.wR.comp key) (M.wL.comp key) (M.wTag.comp key) (M.wbox.comp key) g
  let sb (j : Program DartIn ℕ dartInBits NB) (g : Program DartIn (List ℕ) dartInBits LNB) : PFTree DartIn dartInBits :=
    .box (M.sR.comp (smj j)) (M.sL.comp (smj j)) (M.sTag.comp (smj j)) (M.split.comp (s.fanout j)) g
  let k1 := addP k (natProgram 1)
  .ite (isNatProgram m 1) (wb (twoP (addP o (natProgram 2)) o))
    (.ite (isNatProgram k 0) (.cup kd)
      (.ite (ltP k1 m)
        (.rot (sb k1 (threeP (addP (addP o k) (natProgram 1)) kd (addP (addP o m) k))) (addP (addP o m) k1) (natProgram 1)
          (dualLetterProgram (dartClassP M k1)))
        (.close (.juxt (.rot (sb m (threeP (addP o m) kd (subP (addP o (natMulProgram (natProgram 2) m)) (natProgram 1))))
            (addP o (natMulProgram (natProgram 2) m)) (natProgram 1) (dualLetterProgram (dartClassP M m)))
          (wb (twoP (addP o (natMulProgram (natProgram 2) m)) o))) (natProgram 2) (addP o m))))

theorem sectorPFT_eval (a : DartIn) : (sectorPFT M).eval a = tSectorF C B w a.2 a.1 := by
  rcases a with ⟨d, b⟩
  simp only [sectorPFT, PFTree.eval, isNatProgram_run, ltP_run, dartHalfP_run, dartOffsetP_run, sectorP_run,
    keepDualP_run, Program.comp_run, Function.comp_apply, Program.fanout_run, shoreOfP_run, siteP_run, dartKeyP,
    weightP_run, M.wbox_run, M.split_run, M.wR_run, M.wL_run, M.wTag_run, M.sR_run, M.sL_run, M.sTag_run,
    twoP_run, threeP_run, addP_run, natProgram_run, natMulProgram_run, subP_run, constant_run, tSectorF, sectorF]
  by_cases h1 : (tSite b d).2.2.length = 1
  · simp [h1]
  by_cases h2 : tSector b d = 0
  · simp [h1, h2]
  by_cases h3 : tSector b d + 1 < (tSite b d).2.2.length
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

/-- The wire `W_{s,1}` kept in the sector of a dart (the class wire of the second corner at the first corner). -/
def keepWireP : Program DartIn ℕ dartInBits NB :=
  ifProgram (isNatProgram sectorP 0) (dartClassP M (natProgram 1)) (M.classWire.comp ((shoreOfP siteP).fanout ((natProgram 1).fanout (natProgram 1))))

theorem keepWireP_run (a : DartIn) : (keepWireP M).run a =
    if tSector a.2 a.1 = 0 then C.classWire (tSite a.2 a.1).1 (tSite a.2 a.1).2.2.length 1
    else C.classWire (tSite a.2 a.1).1 1 1 := by
  simp [keepWireP, sectorP_run, M.classWire_run, siteP_run]

/-- The incidence leg of the sector of a dart. -/
def dartKeepDualP : Program DartIn ℕ dartInBits NB := keepDualP dartHalfP dartOffsetP sectorP

@[simp] theorem dartKeepDualP_run (a : DartIn) : dartKeepDualP.run a = tDartKeepDual a.2 a.1 := by
  simp [dartKeepDualP, sectorP_run, tDartKeepDual]

/-- **The pair of sectors at two darts with its form, read by machines** (`pairFN`). -/
def pairPFT : PFTree PairIn pairInBits :=
  let nR := dartKeepP.comp pairRP
  let nL := dartKeepP.comp pairLP
  .close (.juxt (.rot (.close (.juxt (.rot (.box (constant _ _ B.eR) (constant _ _ B.eL) (natProgram B.eTag)
        (natProgram C.edgeBox) (twoP nR nL)) (dartKeepDualP.comp pairRP) (natProgram 1) (dualLetterProgram ((keepWireP M).comp pairRP)))
      ((sectorPFT M).comap pairRP)) (natProgram 1) nR) (dartKeepDualP.comp pairLP) (natProgram 1)
      (dualLetterProgram ((keepWireP M).comp pairLP))) ((sectorPFT M).comap pairLP))
    (lengthProgram (itemsP.comp pairRP)) nL

theorem pairPFT_eval (p : PairIn) : (pairPFT M).eval p = tPairF C B w p.2 p.1.1 p.1.2 := by
  simp only [pairPFT, PFTree.eval, PFTree.eval_comap, sectorPFT_eval, constant_run, natProgram_run, twoP_run,
    Program.comp_run, Function.comp_apply, dartKeepP_run, pairRP_run, pairLP_run, dartKeepDualP_run, lengthProgram_run,
    itemsP_run, tPairF, pairFN]

end Machines

end SymPlGH.Paper.Section14Record

