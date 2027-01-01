module

public import SymPlGH.Paper.NoMirrorAccess
public import SymPlGH.Paper.IsingFamiliesBothSettings

/-!
# Ising families on a cube, under the hypothesis on an Ising product (Theorem 21.8)

Theorem 21.8 of the paper: let `F` be a signature set on `𝔽₂ᵉ` such that
`Pl-#CSP(F)` is not `#P`-hard and the closure of its binary gadget values
contains an Ising product `∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` with algebraic numbers `0 < rⱼ < 1`.
Then there is a partition of the bits into groups such that the component `𝒴`
through the all-ones matrix is the tied Ising family of the groups; every
limit of binary gadget values with nonzero trace lies in `𝒴`, every member of
`𝒴` is symmetric, and the couplings of the given Ising product are equal on
each group.

The signature set is a list of signatures over an exact field `F`, read on the
cube colours (`atomTensors`); no closure under conjugate mirrors and no
conjugation-closed field is assumed. Its gadgets are those of `Pl-#CSP(F)`
(`NoMirror.GenPal`), and the closure of the binary gadget values is
`NoMirror.frameZero`, the Zariski closure of their exact coordinates. The
Ising product is a point of this closure with exact entries; its couplings are
then algebraic.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor)
open SymPlGH SymPlGH.Structure.Frame
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.Standalone.CSPHard
open scoped Classical Matrix

/-- **Theorem 21.8** (Ising families on `𝔽₂ᵉ`), under the hypothesis on an
Ising product only: for a signature set `atoms` on `𝔽₂ᵉ` over an exact field
whose planar `#CSP` is not `#P`-hard, and a member `T` of the closure of its
binary gadget values whose complex reading is `∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` with
`0 < rⱼ < 1`, there are groups of the bits and a tied binary frame on them
whose matrices are that closure (the component through the all-ones matrix is
the tied Ising family of the groups); every member of the closure with
nonzero trace lies in that component; every member of the component is
symmetric; and the `rⱼ` are equal on each group. -/
theorem isingFamilies_of_isingProduct (F : PlanarCounting.Statement.ExactFieldPresentation)
    {e d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (T : CubeMatrix e F.K) (member : T ∈ NoMirror.frameZero F (atomTensors F cube atoms))
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧
      frame.matrices = NoMirror.frameZero F (atomTensors F cube atoms) ∧
      (∀ Z ∈ frame.matrices, Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent frame.matrices frame.ones) ∧
      (∀ Z ∈ matrixAllOnesComponent frame.matrices frame.ones, Zᵀ = Z) ∧
      (∀ i j, grp i = grp j → r i = r j) := by
  have : CharZero F.K := F.charZero
  let pal := atomTensors F cube atoms
  have hpal : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n →
      ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F := fun hf =>
    atomTensors_val F cube atoms hf
  have half := NoMirror.uniformHalf_mem_frameZero F pal T member r strict read
  obtain ⟨m, grp, frame, surj, hframe⟩ :=
    NoMirror.exists_frame_of_half (cspPresentation F atoms) notHard F pal cube
      (NoMirror.csp_atom_access F cube atoms) hpal half
  exact ⟨m, grp, frame, surj, hframe,
    TiedBinaryFrame.moreover F frame T (hframe ▸ member) r strict read⟩

end SymPlGH.Paper.IsingFamilies
