module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestLabels

/-!
# The steps of the support witness

Theorem 15.22 (at `j=0` the support is the conjunction of bounded nonzero-block
relations, so Section 12 builds its witness using variable identifications, and at each step `j`
the cap rule gives the next witness), Lemmas 12.7 and 12.8.

The witness of the support of the records of an overlap input `x` starts from the frame of the
ket blocks that survive their corners (`KetLive`, a product over the blocks), then runs one step
per bra block (keeping the labels at which that block survives, `BlockLive`; the classes are the
labels on the block) and one cap step per position `j` (keeping `u_{j+1} ≠ 0`; the classes are
the reduced operators on the site `j`, compared by the kernel test). `Pass x i` and `Same x i` are
the predicates decided by the two complete-tuple tests at step `i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- A block survives its corners at the labels `z`: its compressed spinor is not zero. -/
def BlockLive (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (β : Block spinors.size)
    (z : Fin x.val.1.length → Fin (labelCount m)) : Prop :=
  ∃ ℓ', (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).coeff
    (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) β).1 ℓ' ≠ 0

/-- Every ket block survives its corners. -/
def KetLive (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (z : Fin x.val.1.length → Fin (labelCount m)) : Prop :=
  ∀ β ∈ x.val.2.1, BlockLive K spinors c0 x β z

/-- The norm test at `j` is defined and nonzero. -/
def NormLive (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (j : ℕ) (z : Fin x.val.1.length → Fin (labelCount m)) : Prop :=
  ∃ valid : OverlapValid ((twistSpinors spinors).map K.ι) (normRaw spinors x.val j),
    normRecord K spinors c0 x j valid z ≠ 0

/-- The kernel test at `j` is defined and nonzero, with agreeing points at `j`. -/
def KernLive (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (j : ℕ) (z z' : Fin x.val.1.length → Fin (labelCount m)) :
    Prop :=
  ∃ hj : j < x.val.1.length, PointAgree x.val.1 ⟨j, hj⟩ rfl z z' ∧
    ∃ valid : OverlapValid ((twistSpinors spinors).map K.ι) (kernRaw spinors x.val x.val j),
      kernRecord K spinors c0 x j valid z z' ≠ 0

/-- **The test of step `i`**: a bra-block filter for `i` below the number of bra blocks, then the
next norm of the cap step at `j = i - #bra`. -/
def Pass (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (z : Fin x.val.1.length → Fin (labelCount m)) : Prop :=
  if h : i < x.val.2.2.length then BlockLive K spinors c0 x x.val.2.2[i] z
  else NormLive K spinors c0 x (i - x.val.2.2.length + 1) z

/-- **The comparison of step `i`**: equal labels on the bra block, then the kernel test. -/
def Same (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (z z' : Fin x.val.1.length → Fin (labelCount m)) :
    Prop :=
  if h : i < x.val.2.2.length then
    ∀ p ∈ x.val.2.2[i].2, ∀ hp : p < x.val.1.length, z ⟨p, hp⟩ = z' ⟨p, hp⟩
  else KernLive K spinors c0 x (i - x.val.2.2.length) z z'

end Tests

end SymPlGH.Evaluation.Odd.Overlap
