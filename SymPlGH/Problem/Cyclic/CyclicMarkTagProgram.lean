module

public import SymPlGH.Problem.Cyclic.CyclicTaggedEncoding
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentProgram
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# Writing the full-period marks of a local row

The program reads the degree and the old finite mark labels. It
takes the least local representatives on the tail and adjusts the
head to balance the full degree. The empty word uses the unit label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge.FiniteNetworkCyclicSmith (fixedNaturalModuloProgram fixedNaturalModuloProgram_run)

abbrev N_cyclicMarkTagProgram := natBitEncoding
abbrev CyclicMarkTagProgram.WordBits (size : ℕ) := listBitEncoding (finBitEncoding size)
open CyclicMarkTagProgram
abbrev TaggedWordBits (size period : ℕ) := listBitEncoding (cyclicMarkEntryBits size period)

def degreeTag {period : ℕ} (positive : 0 < period) (degree : ℕ) : Fin period :=
  ⟨degree % period,Nat.mod_lt _ positive⟩

def degreeTagProgram {period : ℕ} (positive : 0 < period) :
    Program ℕ (Fin period) N_cyclicMarkTagProgram (finBitEncoding period) :=
  Program.ofPolytime _ _ (degreeTag positive) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (fixedNaturalModuloProgram period).polytime)
    · intro _; rfl
    · intro degree
      rw [fixedNaturalModuloProgram_run]
      rfl)

@[simp] theorem degreeTagProgram_run {period : ℕ} (positive : 0 < period) (degree : ℕ) :
    (degreeTagProgram positive).run degree = degreeTag positive degree := rfl

/-- Write one full-period tag at every mark occurrence, preserving the word product. -/
def cyclicTaggedWordProgram {size order period : ℕ} (grade : Fin size → ℕ) (unit : Fin size)
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period) :
    Program (List (Fin size) × ℕ) (List (Fin size × Fin period)) (prodBitEncoding (WordBits size) N_cyclicMarkTagProgram)
      (TaggedWordBits size period) := by
  let I := prodBitEncoding (WordBits size) N_cyclicMarkTagProgram
  let S := finBitEncoding size
  let E := cyclicMarkEntryBits size period
  let old := projectFirst (WordBits size) N_cyclicMarkTagProgram
  let degree := projectSecond (WordBits size) N_cyclicMarkTagProgram
  let head := (selectFramedListGetD S unit).comp ((constant I N_cyclicMarkTagProgram 0).fanout old)
  let least (mark : Fin size) : Fin size × Fin period :=
    (mark,⟨grade mark % order,(Nat.mod_lt _ localPositive).trans_le
      (Nat.le_of_dvd positive divides)⟩)
  let tail := (mapFramedList (ofFiniteDomain S E least)).comp ((dropFirstFramedList S).comp old)
  let masses := (mapFramedList (ofFiniteDomain E N_cyclicMarkTagProgram (fun pair => pair.2.val))).comp tail
  let remainder := (fixedNaturalModuloProgram period).comp (naturalListSum.comp masses)
  let raised := add.comp (degree.fanout (constant I N_cyclicMarkTagProgram period))
  let frontTag := (degreeTagProgram positive).comp (subtract.comp (raised.fanout remainder))
  let front := (singletonFramedList E).comp (head.fanout frontTag)
  exact (appendFramedList E).comp (front.fanout tail)

/-- Running `cyclicTaggedWordProgram` on `(row,degree)` returns `cyclicTaggedWord grade unit
    positive localPositive divides degree row`. -/
theorem cyclicTaggedWordProgram_run {size order period : ℕ} (grade : Fin size → ℕ) (unit : Fin size)
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (row : List (Fin size)) (degree : ℕ) :
    (cyclicTaggedWordProgram grade unit positive localPositive divides).run (row,degree) =
      cyclicTaggedWord grade unit positive localPositive divides degree row := by
  simp only [cyclicTaggedWordProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,appendFramedList_run,singletonFramedList_run,selectFramedListGetD_run,
    constant_run,degreeTagProgram_run,subtract_run,add_run,fixedNaturalModuloProgram_run,
    naturalListSum_run,mapFramedList_run,dropFirstFramedList_run]
  cases row <;> rfl

abbrev CyclicMarkTagProgram.RowsBits (size : ℕ) := listBitEncoding (WordBits size)

/-- Tag every row using its own degree, in the original vertex order. -/
def cyclicTaggedRowsProgram {size order period : ℕ} (grade : Fin size → ℕ) (unit : Fin size)
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period) :
    Program (List (List (Fin size)) × List ℕ) (CyclicMarkRows size period)
      (prodBitEncoding (RowsBits size) (listBitEncoding N_cyclicMarkTagProgram)) (cyclicMarkRowsBits size period) :=
  (mapFramedList (cyclicTaggedWordProgram grade unit positive localPositive divides)).comp
    (zipFramedListsWithDefault (WordBits size) N_cyclicMarkTagProgram 0)

/-- On the lists of rows and degrees, the program returns for each vertex `v` the cyclic tagged
    word of `rows v` with degree `degree v`. -/
theorem cyclicTaggedRowsProgram_run {size order period vertices : ℕ}
    (grade : Fin size → ℕ) (unit : Fin size)
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (rows : Fin vertices → List (Fin size)) (degree : Fin vertices → ℕ) :
    (cyclicTaggedRowsProgram grade unit positive localPositive divides).run
      (List.ofFn rows,List.ofFn degree) =
      List.ofFn (fun v => cyclicTaggedWord grade unit positive localPositive divides (degree v) (rows v)) := by
  rw [cyclicTaggedRowsProgram,Program.comp_run,
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp),
    SymPlGH.Problem.CSP.zip_ofFn_pair]
  simp only [mapFramedList_run,List.map_ofFn,Function.comp_def,cyclicTaggedWordProgram_run]

end SymPlGH.TwoSorted
