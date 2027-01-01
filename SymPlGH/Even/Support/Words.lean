module

public import SymPlGH.Even.Support.Classes
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend

/-!
# Words of native objects

See Theorem 42.2. The unit object is the empty cut (`NativeObject.unitObj`, the name `H_0` of
Section 42). The word `M_{b₁} ⋯ M_{bₖ}` of native objects is `NativeObject.wordObj M [b₁, …, bₖ]`, nested to the
right and closed by the unit object. The native endomorphisms of an object form a subalgebra of matrices
(`NativeObject.endAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

variable (R) in
/-- **The unit object** (Section 42, `H_0 = ℂ`): the empty cut, with the chart of the empty packet. -/
abbrev unitObj : NativeObject R where
  n := 0
  word := Fin.elim0
  cur := 0
  X := Unit
  chart := (NativePacketCut.empty R P.field.complexEmbedding).chart
  iso := (NativePacketCut.empty R P.field.complexEmbedding).isometry
  proj := (ofCut (NativePacketCut.empty R P.field.complexEmbedding)).proj

/-- **A word of native objects** `M_{b₁} (M_{b₂} (⋯ (M_{bₖ} 1)))`. -/
@[reducible] def wordObj {β : Type} (M : β → NativeObject R) : List β → NativeObject R
  | [] => unitObj R
  | b :: w => (M b).tensor (wordObj M w)

/-- **The native endomorphisms of an object form a subalgebra of matrices.** -/
def endAlgebra (Y : NativeObject R) : Subalgebra ℂ (Matrix Y.X Y.X ℂ) where
  carrier := Y.Hom Y
  mul_mem' := fun ha hb => comp_mem hb ha
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c Y.one_mem

end NativeObject

end SymPlGH.Even.Support
