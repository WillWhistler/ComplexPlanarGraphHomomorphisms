module

public import SymPlGH.Evaluation.Frames.KinWords

/-!
# The frame word of the code and its generated algebra

See Lemma 13.19. The frame of a
code on `m` slots is the right-nested word of `m` code letters (`frameLetters m`); its copy
coordinates are the tuples `Fin m → Fin k` (`frameLettersEquiv`). The physical maps of a word to
itself whose image in the pair words is generated form a subalgebra of the matrices in copy
coordinates (`physGenAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "L[" w "]" => Word.Index (fun _ : Bool => B.k) w

end CopyCoordinates

/-- **The frame word on `m` slots**: `m` code letters, right-nested, closed by the empty word. -/
def frameLetters : ℕ → Word Bool
  | 0 => .empty
  | m + 1 => .tensor (.letter true) (frameLetters m)

/-- The copy coordinates of the frame word are the tuples of copy coordinates. -/
def frameLettersEquiv (k : ℕ) : (m : ℕ) → Word.Index (fun _ : Bool => k) (frameLetters m) ≃ (Fin m → Fin k)
  | 0 => ⟨fun _ => Fin.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim0⟩
  | m + 1 => ((Equiv.refl (Fin k)).prodCongr (frameLettersEquiv k m)).trans (Fin.consEquiv fun _ => Fin k)

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
