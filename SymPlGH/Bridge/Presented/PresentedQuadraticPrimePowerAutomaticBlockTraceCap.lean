module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticBlockTrace

/-!
# Quadratic physical size cap for homogeneous block traces

For a fixed prime power, every numeric Gram cell is a bounded residue.
If every normalized generator phase and printed block value has a
uniform field-encoding bound, the complete physical trace has an
explicit quadratic size bound in the initial coordinate width.
This isolates the remaining source obligation: prove those two
uniform field bounds from the fixed palette and semantic phase data.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_presentedQuadraticPrimePowerAutomaticBlockTraceCap := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerAutomaticBlockTraceCap := listBitEncoding N_presentedQuadraticPrimePowerAutomaticBlockTraceCap
abbrev NLL_presentedQuadraticPrimePowerAutomaticBlockTraceCap := listBitEncoding NL_presentedQuadraticPrimePowerAutomaticBlockTraceCap
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTraceCap.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerAutomaticBlockTraceCap
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTraceCap.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTraceCap.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerAutomaticBlockTraceCap (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTraceCap.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)

/-- An explicit quadratic bit cap for a homogeneous state and its
ordered block-value trace. The fixed prime-power residue bound is
built into `numericBound`; the other two bounds concern field entries. -/
def Presentation.quadraticAutomaticBlockTraceCap
    {d : ℕ} (_P : Presentation d)
    (p a sourceWidth phaseBound blockBound : ℕ) : ℕ :=
  let numericBound := N_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size (p ^ a)
  let rowBound :=
    2 * (sourceWidth * (numericBound + 1) + 1)
  let gramBound :=
    2 * (sourceWidth * (rowBound + 1) + 1)
  let phaseListBound :=
    2 * (sourceWidth * (phaseBound + 1) + 1)
  let blockListBound :=
    2 * (sourceWidth * (blockBound + 1) + 1)
  2 * (2 * gramBound + 1 + phaseListBound) + 1 +
    blockListBound

/-- A canonical current Gram with at most `sourceWidth` rows and
uniformly bounded field entries fits the explicit trace cap. -/
theorem Presentation.quadraticAutomaticBlockTrace_size_le_cap
    {d : ℕ} (P : Presentation d)
    (p a sourceWidth phaseBound blockBound : ℕ)
    (gram : List (List ℕ))
    (phases blocks : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) gram.length gram)
    (hwidth : gram.length ≤ sourceWidth)
    (hphases : phases.length = gram.length)
    (hphaseBound : ∀ q ∈ phases,
      (E P).size q ≤ phaseBound)
    (hblocks : blocks.length ≤ sourceWidth)
    (hblockBound : ∀ value ∈ blocks,
      (E P).size value ≤ blockBound) :
    (Trace P).size ((gram, phases), blocks) ≤
      P.quadraticAutomaticBlockTraceCap
        p a sourceWidth phaseBound blockBound := by
  let numericBound := N_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size (p ^ a)
  let rowBound :=
    2 * (sourceWidth * (numericBound + 1) + 1)
  let gramBound :=
    2 * (sourceWidth * (rowBound + 1) + 1)
  let phaseListBound :=
    2 * (sourceWidth * (phaseBound + 1) + 1)
  let blockListBound :=
    2 * (sourceWidth * (blockBound + 1) + 1)
  have hrow (row : List ℕ) (hr : row ∈ gram) :
      NL_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size row ≤ rowBound := by
    have hrowData := hgram.2 row hr
    have hentry (value : ℕ) (hv : value ∈ row) :
        N_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size value ≤ numericBound :=
      natBitEncoding_size_mono
        (Nat.le_of_lt (hrowData.2 value hv))
    have hlist := listBitEncoding_size_le
      N_presentedQuadraticPrimePowerAutomaticBlockTraceCap row numericBound hentry
    have hlist' : NL_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size row ≤
        2 * (row.length * (numericBound + 1) + 1) :=
      hlist
    rw [hrowData.1] at hlist'
    have hmul := Nat.mul_le_mul_right
      (numericBound + 1) hwidth
    dsimp only [rowBound]
    omega
  have hgramSize : NLL_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size gram ≤ gramBound := by
    have hlist := listBitEncoding_size_le
      NL_presentedQuadraticPrimePowerAutomaticBlockTraceCap gram rowBound hrow
    have hlist' : NLL_presentedQuadraticPrimePowerAutomaticBlockTraceCap.size gram ≤
        2 * (gram.length * (rowBound + 1) + 1) :=
      hlist
    have hmul := Nat.mul_le_mul_right
      (rowBound + 1) hwidth
    dsimp only [gramBound]
    omega
  have hphaseSize : (EL P).size phases ≤
      phaseListBound := by
    have hlist := listBitEncoding_size_le
      (E P) phases phaseBound hphaseBound
    have hlist' : (EL P).size phases ≤
        2 * (phases.length * (phaseBound + 1) + 1) :=
      hlist
    rw [hphases] at hlist'
    have hmul := Nat.mul_le_mul_right
      (phaseBound + 1) hwidth
    dsimp only [phaseListBound]
    omega
  have hblockSize : (EL P).size blocks ≤
      blockListBound := by
    have hlist := listBitEncoding_size_le
      (E P) blocks blockBound hblockBound
    have hlist' : (EL P).size blocks ≤
        2 * (blocks.length * (blockBound + 1) + 1) :=
      hlist
    have hmul := Nat.mul_le_mul_right
      (blockBound + 1) hblocks
    dsimp only [blockListBound]
    omega
  simp only [Trace, State, prodBitEncoding_size,
    Presentation.quadraticAutomaticBlockTraceCap]
  dsimp only [numericBound, rowBound,
    gramBound, phaseListBound, blockListBound] at *
  omega

end SymPlGH.Statement
