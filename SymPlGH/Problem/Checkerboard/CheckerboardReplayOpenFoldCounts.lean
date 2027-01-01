module

public import SymPlGH.Problem.FramedNumberedRootReplay
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldNextRoot
public import SymPlGH.Problem.Terminal.TerminalFieldedFringeWords
/-!
# Count the newly allocated rows of the paid open fold

The original root roster loses live slots. The saved passage,
its two archive rows, the fresh fringe and the receipt each
use one new index.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right

attribute [local irreducible] checkerboardOpenFoldBankProgram checkerboardOpenFoldSuccessorProgram
  checkerboardOpenFoldStateProgram foldedWhiteRootLayoutsProgram checkerboardOpenFoldHostProgram

section Signed

set_option quotPrecheck false

variable {n m : ℕ} (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Decoder[" side "]" => NativeHostFringeAt (sources := sources) (one := one)
  (nativeFringeControl L V (side))
local notation "Catalogue" => ((f : ArchivedHostFringe) → Decoder[f.2.1])

end Signed

end SymPlGH.Record
