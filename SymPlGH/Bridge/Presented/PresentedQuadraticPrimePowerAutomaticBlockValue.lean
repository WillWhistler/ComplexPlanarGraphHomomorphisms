module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurDetBridge
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticStep
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurSymmetryMatrix
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticCappedFold
public import SymPlGH.Bridge.Presented.PresentedQuadraticCyclicBlockDirectSum
public import SymPlGH.Bridge.Presented.PresentedQuadraticPairBlockDirectSum

/-!
# Paid block value at an automatic homogeneous pivot

The same selected cyclic or pair block that the Gram step removes
has a direct fixed-size sum in the presented field. This program
reads its normalized generator phases and polarization entries from
the physical current state, then invokes the cyclic or pair
direct-sum evaluator. It does not require a primitive `2m`-th root
in the field. A trace and global sum-factor proof are subsequent
interfaces.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerAutomaticBlockValue := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerAutomaticBlockValue := listBitEncoding N_presentedQuadraticPrimePowerAutomaticBlockValue
abbrev NLL_presentedQuadraticPrimePowerAutomaticBlockValue := listBitEncoding NL_presentedQuadraticPrimePowerAutomaticBlockValue
abbrev Pair_presentedQuadraticPrimePowerAutomaticBlockValue := prodBitEncoding N_presentedQuadraticPrimePowerAutomaticBlockValue N_presentedQuadraticPrimePowerAutomaticBlockValue
abbrev Tag_presentedQuadraticPrimePowerAutomaticBlockValue := prodBitEncoding boolBitEncoding Pair_presentedQuadraticPrimePowerAutomaticBlockValue
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockValue.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerAutomaticBlockValue
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockValue.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockValue.ELL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockValue.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerAutomaticBlockValue (EL P)

/-- Standard-TM2 block-value printer for the selected one- or
two-generator pivot of a fixed homogeneous prime-power layer. -/
noncomputable def Presentation.quadraticAutomaticBlockValueProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program (List (List ℕ) × List P.K) P.K
      (State P) (E P) := by
  let input := State P
  let gram : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerAutomaticBlockValue :=
    projectFirst NLL_presentedQuadraticPrimePowerAutomaticBlockValue (EL P)
  let phases : Program _ (List P.K) input (EL P) :=
    projectSecond NLL_presentedQuadraticPrimePowerAutomaticBlockValue (EL P)
  let tag : Program _ (Bool × (ℕ × ℕ)) input Tag_presentedQuadraticPrimePowerAutomaticBlockValue :=
    (primePowerAutomaticPivotProgram p a hp ha).comp gram
  let pairFlag : Program _ Bool input boolBitEncoding :=
    (projectFirst boolBitEncoding Pair_presentedQuadraticPrimePowerAutomaticBlockValue).comp tag
  let positions : Program _ (ℕ × ℕ) input Pair_presentedQuadraticPrimePowerAutomaticBlockValue :=
    (projectSecond boolBitEncoding Pair_presentedQuadraticPrimePowerAutomaticBlockValue).comp tag
  let first : Program _ ℕ input N_presentedQuadraticPrimePowerAutomaticBlockValue :=
    (projectFirst N_presentedQuadraticPrimePowerAutomaticBlockValue N_presentedQuadraticPrimePowerAutomaticBlockValue).comp positions
  let second : Program _ ℕ input N_presentedQuadraticPrimePowerAutomaticBlockValue :=
    (projectSecond N_presentedQuadraticPrimePowerAutomaticBlockValue N_presentedQuadraticPrimePowerAutomaticBlockValue).comp positions
  let qx : Program _ P.K input (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (first.fanout phases)
  let qy : Program _ P.K input (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (second.fanout phases)
  let polarRows : Program _ (List (List P.K))
      input (ELL P) :=
    (P.quadraticSchurPolarRowsProgram p a root).comp gram
  let firstPolarRow : Program _ (List P.K)
      input (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (first.fanout polarRows)
  let secondPolarRow : Program _ (List P.K)
      input (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (second.fanout polarRows)
  let bxx : Program _ P.K input (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (first.fanout firstPolarRow)
  let byy : Program _ P.K input (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (second.fanout secondPolarRow)
  let bxy : Program _ P.K input (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (second.fanout firstPolarRow)
  let cyclic : Program _ P.K input (E P) :=
    (P.quadraticCyclicBlockDirectSumProgram
      (p ^ a)).comp (qx.fanout bxx)
  let pair : Program _ P.K input (E P) :=
    (P.quadraticPairBlockDirectSumProgram
      (p ^ a)).comp
        ((qx.fanout (qy.fanout bxx)).fanout
          (byy.fanout bxy))
  exact (selectByBool (E P)).comp
    (pairFlag.fanout (pair.fanout cyclic))

/-- The block value program computes the value of an automatic pivot block. -/
@[simp] theorem Presentation.quadraticAutomaticBlockValueProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K) :
    (P.quadraticAutomaticBlockValueProgram
      p a hp ha root).run (gram, phases) =
      let tag :=
        (primePowerAutomaticPivotProgram
          p a hp ha).run gram
      let first := tag.2.1
      let second := tag.2.2
      let qx := phases[first]?.getD 1
      let qy := phases[second]?.getD 1
      let polar :=
        (P.quadraticSchurPolarRowsProgram
          p a root).run gram
      let bxx :=
        ((polar[first]?.getD [])[first]?.getD 1)
      let byy :=
        ((polar[second]?.getD [])[second]?.getD 1)
      let bxy :=
        ((polar[first]?.getD [])[second]?.getD 1)
      if tag.1 then
        (P.quadraticPairBlockDirectSumProgram
          (p ^ a)).run
            ((qx, (qy, bxx)), (byy, bxy))
      else
        (P.quadraticCyclicBlockDirectSumProgram
          (p ^ a)).run (qx, bxx) := by
  simp [Presentation.quadraticAutomaticBlockValueProgram]

/-- Every in-bounds polarization read consumed by the block-value
printer is the fixed root raised to the physical Gram residue. -/
theorem Presentation.quadraticAutomaticPolarRead_canonical
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (root : P.K)
    (gram : List (List ℕ))
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (row column : ℕ)
    (hrow : row < width)
    (hcolumn : column < width) :
    (((P.quadraticSchurPolarRowsProgram
      p a root).run gram)[row]?.getD [])[column]?.getD 1 =
      root ^ primePowerGramRead gram row column := by
  have hr : row < gram.length := by
    rw [hgram.1]
    exact hrow
  have hc : column < gram[row].length := by
    rw [(hgram.2 gram[row]
      (List.getElem_mem hr)).1]
    exact hcolumn
  have hbounds : ∀ r ∈ gram,
      ∀ entry ∈ r, entry < p ^ a := by
    intro r hr entry he
    exact (hgram.2 r hr).2 entry he
  rw [P.quadraticSchurPolarRowsProgram_canonical
    p a root gram hbounds]
  simp [primePowerGramRead,
    List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem hc]

/-- In the selected cyclic branch, the paid value printer calls the
direct fixed-field cyclic block sum with the exact printed phase and
self-polarization. -/
theorem Presentation.quadraticAutomaticBlockValueProgram_cyclic
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (pivot second : ℕ) (hpivot : pivot < width)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run gram = (false, (pivot, second))) :
    (P.quadraticAutomaticBlockValueProgram
      p a hp ha root).run (gram, phases) =
      (P.quadraticCyclicBlockDirectSumProgram
        (p ^ a)).run
          (phases[pivot]?.getD 1,
            root ^ primePowerGramRead gram pivot pivot) := by
  rw [P.quadraticAutomaticBlockValueProgram_run, htag]
  change (P.quadraticCyclicBlockDirectSumProgram
    (p ^ a)).run
      (phases[pivot]?.getD 1,
        (((P.quadraticSchurPolarRowsProgram
          p a root).run gram)[pivot]?.getD [])[pivot]?.getD 1) = _
  rw [P.quadraticAutomaticPolarRead_canonical
    p a width root gram hgram pivot pivot hpivot hpivot]

/-- In the selected pair branch, the paid value printer calls the
direct fixed-field two-generator block sum with both normalized
phases and all three polarizations. -/
theorem Presentation.quadraticAutomaticBlockValueProgram_pair
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (first second : ℕ)
    (hfirst : first < width) (hsecond : second < width)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run gram = (true, (first, second))) :
    (P.quadraticAutomaticBlockValueProgram
      p a hp ha root).run (gram, phases) =
      (P.quadraticPairBlockDirectSumProgram
        (p ^ a)).run
          ((phases[first]?.getD 1,
              (phases[second]?.getD 1,
                root ^ primePowerGramRead gram first first)),
            (root ^ primePowerGramRead gram second second,
              root ^ primePowerGramRead gram first second)) := by
  rw [P.quadraticAutomaticBlockValueProgram_run, htag]
  change (P.quadraticPairBlockDirectSumProgram
    (p ^ a)).run
      ((phases[first]?.getD 1,
          (phases[second]?.getD 1,
            (((P.quadraticSchurPolarRowsProgram
              p a root).run gram)[first]?.getD [])[first]?.getD 1)),
        ((((P.quadraticSchurPolarRowsProgram
              p a root).run gram)[second]?.getD [])[second]?.getD 1,
          (((P.quadraticSchurPolarRowsProgram
              p a root).run gram)[first]?.getD [])[second]?.getD 1)) = _
  rw [P.quadraticAutomaticPolarRead_canonical
    p a width root gram hgram first first hfirst hfirst,
    P.quadraticAutomaticPolarRead_canonical
      p a width root gram hgram second second hsecond hsecond,
    P.quadraticAutomaticPolarRead_canonical
      p a width root gram hgram first second hfirst hsecond]

end SymPlGH.Statement
