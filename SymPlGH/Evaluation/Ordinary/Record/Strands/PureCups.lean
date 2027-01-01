module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TransitionFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterBends

/-!
# The pure cups of the letters

See Lemmas 17.19 and 17.27: the mutually dual fibre bases are identified by the standard pairing. The
dual basis serves as the basis on a reversed wire, and two independently labelled copies on a wire agree or their
product vanishes, with mate labels used at bends.

The cup of a letter `x` in the fibre, the letter bend `LetterBends.cupF`, pairs a coordinate of `x` of grade `h` with
a coordinate of the dual letter `x*` of grade `h⁻¹`. Read on strands it is a **pure cup** (`pureCupMat`): over a
support `S x h` of index tuples at each transition `h`, it pairs the strand coordinate of `x` at the transition `h`
with the index tuple `ι` and the strand coordinate of `x*` at the transition `h⁻¹` with the reversed tuple (a reversed
wire carries the strands in the reverse order, `cupRevIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix BigOperators

namespace Ribbon

section Pure

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))

/-- **The strands of a reversed wire**: the strand `j` of the dual letter `x*` is the strand `s - 1 - j` of `x`. -/
def cupRevIdx (x : CompiledLetter N) : Fin (s (ρ.letter (CompiledLetter.dualL x))) → Fin (s (ρ.letter x)) :=
  fun j => ⟨s (ρ.letter x) - 1 - j, by have h1 := j.isLt; have h2 := hsd x; omega⟩

/-- The reversed cup index of `j` has value `s (ρ.letter x) - 1 - j`. -/
theorem cupRevIdx_val (x : CompiledLetter N) (j : Fin (s (ρ.letter (CompiledLetter.dualL x)))) :
    (cupRevIdx ρ s hsd x j).val = s (ρ.letter x) - 1 - j.val := rfl

variable {G : Type} [_root_.Group G] {k : ℕ}

variable (S : ∀ x : CompiledLetter N, G → (Fin (s (ρ.letter x)) → Fin k) → Prop)
  [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {K : Type} [CommRing K]

open Classical in
/-- **The pure cup of a letter** over the support `S`: the entry `1` at the coordinate of `x*` at the transition `h⁻¹`
with the reversed tuple and the coordinate of `x` at the transition `h` with the tuple `ι`, for `ι` in `S x h`, and
`0` elsewhere. -/
def pureCupMat (x : CompiledLetter N) :
    Matrix (WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))) K :=
  fun y _ => if ∃ h ι, S x h ι ∧ y.2.1 = trCoord crd h ι ∧
    y.1 = trCoord crd h⁻¹ (ι ∘ cupRevIdx ρ s hsd x) then 1 else 0

variable {ρ s hsd S crd}

/-- **The shape of a nonzero entry of the pure cup.** -/
theorem pureCupMat_ne_zero {x : CompiledLetter N}
    {y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x]}
    {c : WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))}
    (h : pureCupMat ρ s hsd S crd (K := K) x y c ≠ 0) :
    ∃ g ι, S x g ι ∧ y.2.1 = trCoord crd g ι ∧ y.1 = trCoord crd g⁻¹ (ι ∘ cupRevIdx ρ s hsd x) := by
  classical
  unfold pureCupMat at h
  split_ifs at h with hy
  · exact hy
  · exact absurd rfl h

end Pure

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
