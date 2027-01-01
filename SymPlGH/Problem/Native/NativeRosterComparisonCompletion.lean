module

public import SymPlGH.Problem.NativePacket.NativePacketMate
public import SymPlGH.Problem.Native.NativeSignedOwnerRoster
public import SymPlGH.Problem.NativePacket.NativePacketJointCompletion

/-!
# Complete a literal source-one comparison on its bent boundary

The target word comes first, and the old input word returns through
its genuine marked dual. The two reader slots restore the original
comparison, including when the two printed incidences coincide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)

local notation "LAtom" => Fin L.split.blockCount
local notation "RAtom" => Fin N.split.blockCount
local notation "Id" => (1 : Matrix I I ℂ)
local notation "compare[" i "," j "," same "]" => NativeSourceOneRoster.comparison roster i j same

/-- The two exact ends of the printed comparison, with its input
cut turned to the genuine signed dual. -/
def comparisonPacket (i j : Slot) (same : kind i = kind j) :
    let E := roster.encoding i
    let F := (compare[i,j,same]).1
    NativeMarkedSourcePacket source one one
      (Fin.append F.word (E.word ∘ Fin.rev)) (Fin.append F.currents (fun k => -E.currents k.rev))
      (F.Index × E.Index) :=
  ((compare[i,j,same]).1.encoded).successive DL.control DR.control (roster.encoding i).encoded.dual

end SymPlGH.TwoSorted.NativeSourceOneRoster
