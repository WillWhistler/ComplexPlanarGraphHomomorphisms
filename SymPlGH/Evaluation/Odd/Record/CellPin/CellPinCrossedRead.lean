module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossed law with the leg open read at the pins of the cell (Lemma 15.17)

Lemma 15.17 (the reading at the pair of slots),
Lemma 13.19 (the tensor rules).

At the cell of a support pair, let a host word `H` act on a word `P` by `A : H ⊗ P ⟶ P`, the legs `Lv` of a code act
on `P` by `O : Lv ⊗ P ⟶ P`, `Λ` be an endomorphism of `Lv` and `Π : H ⊗ Lv ⟶ Lv ⊗ H` a passage, all actual maps of
words of the letters `W`, `Wᵛ`. The crossed law of `Λ` with the leg open,
`(H ◁ ((Λ ▷ P) ≫ O)) ≫ A = α⁻¹ ≫ (((H ◁ Λ) ≫ Π) ▷ P) ≫ α ≫ (Lv ◁ A) ≫ O`, reads at every pin `p` of the pair of slots
as an identity of the blocks of the readings (`pinCrossed_of_chain`): the host acting after the legs cut by `Λ`,
whiskered by the pin kernels of the host word, equals the passage read at `p` followed by the host acting after the
legs, whiskered by the pin kernels of the leg word. This is the premise `hcross` of
`Codes.pinImage_crossed_comm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X I J K : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]

/-- **A product with a pin-diagonal left factor, at a pin**: only the block at that pin contributes. -/
theorem mul_apply_pinDiag (M : Matrix (X × I) (X × J) ℂ) (N : Matrix (X × J) (X × K) ℂ)
    (hM : ∀ x x' u w, x ≠ x' → M (x, u) (x', w) = 0) (p p' : X) (i : I) (k : K) :
    (M * N) (p, i) (p', k) = ∑ j, M (p, i) (p, j) * N (p, j) (p', k) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · intro x _ hx
    exact Finset.sum_eq_zero fun j _ => by rw [hM p x i j (Ne.symm hx), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X Hc Vc Yc T₁ T₂ T₃ : Type} [Fintype X] [DecidableEq X] [Fintype Hc] [DecidableEq Hc] [Fintype Vc]
  [DecidableEq Vc] [Fintype Yc] [DecidableEq Yc] [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
  [Fintype T₃] [DecidableEq T₃]

variable {Tlh Thl Tlhp Thlp Tlhp' Thlp' : Type} [Fintype Tlh] [DecidableEq Tlh] [Fintype Thl] [DecidableEq Thl]
  [Fintype Tlhp] [DecidableEq Tlhp] [Fintype Thlp] [DecidableEq Thlp] [Fintype Tlhp'] [DecidableEq Tlhp']
  [Fintype Thlp'] [DecidableEq Thlp']

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY

/-- The block at the pin `p` of a map out of `U ⊗ V`, at the coordinate `v` of `U`, as a matrix on `V`. -/
def pinBlockAt {U V W : Detectors.Alpha.AWords (LObjY)} (f : U ⊗ V ⟶ W) (p : oneSlotPt S)
    (u : Fine.wordTy (YB) ((CBaseY) U)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) V)) ℂ :=
  fun w v => pairReadAll Y f (p, w) (p, (cellAppendEquiv Y U V).symm (u, v))

/-- The pair reading of an actual map is pin-diagonal. -/
theorem pairReadAll_pinDiag' {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    ∀ x x' u w, x ≠ x' → pairReadAll Y g (x, u) (x', w) = 0 :=
  fun _ _ u w h => pairReadAll_pinDiag Y hg (Ne.symm (Ne.symm h)) u w

variable {H Lv Pw : Detectors.Alpha.AWords (LObjY)} (hH : cellWireWords Y H) (hL : cellWireWords Y Lv)
  (hP : cellWireWords Y Pw)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
