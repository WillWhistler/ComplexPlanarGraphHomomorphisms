module

public import SymPlGH.Problem.Native.NativeBankPathPacket

/-!
# A current of the right bank on a source path between two sources

Lemma 14.13 and Section 14. A selected current of `Bank_R`, with
its opposite passage read between the mirrors of two original sources `a` and `b`, is a marked source packet on
the global path `a → b`: the mirror crossing at a source is the adjoint of the original one (Lemma 14.13), so the
cube between the mirrors gives the cube between the originals with the two passages exchanged.

* `SelectedBankPathPacket.onRight`.
* `SelectedBankPathPacket.onRight_left`: its passage of `A_L` is the opposite passage of the current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.SelectedBankPathPacket

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}

/-- **A current of `Bank_R` on the source path `a → b`** (Lemma 14.13): the passage of `A_L` is the opposite
passage of the current between the mirror crossings at `a` and `b`, the passage of `A_R` its own passage. -/
def onRight {x : DR.Label} {a b : U}
    (B : DR.SelectedBankPathPacket x ((source a).mirrorSource DL.control) ((source b).mirrorSource DL.control)) :
    NativeMarkedSourcePacket source a b (neutralChannelWord true) 0 (Fin N.split.blockCount) where
  cut := DR.labelPacketCut x
  left := B.opposite
  right := B.own
  cube := by
    have mirrorA : checkerboardSourceCrossing ((source a).mirrorSource DL.control).matrix =
        (checkerboardSourceCrossing (source a).matrix)ᴴ :=
      checkerboardSourceCrossing_conjTranspose (source a).matrix
    have mirrorB : checkerboardSourceCrossing ((source b).mirrorSource DL.control).matrix =
        (checkerboardSourceCrossing (source b).matrix)ᴴ :=
      checkerboardSourceCrossing_conjTranspose (source b).matrix
    have cube := B.cube
    rw [mirrorA, mirrorB] at cube
    have unitaryA := checkerboardSourceCrossing_unitary (source a).hadamard
    have unitaryB := checkerboardSourceCrossing_unitary (source b).hadamard
    have reflected := cube.adjoint_sources
      (by rw [Matrix.conjTranspose_conjTranspose]; exact unitaryA.1)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact unitaryB.2)
    simpa only [Matrix.conjTranspose_conjTranspose] using reflected

end SymPlGH.TwoSorted.NativeBankShoreData.SelectedBankPathPacket
