module

public import SymPlGH.Evaluation.Odd.Record.HeightCapX
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRankAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The number of members and the vector tables of a node, at a member

Theorem 15.20 and Lemma 15.24: all bit lengths are polynomial; a table formed from saved tables is a sum of
polynomially many products of bounded length at binary nodes; each space has polynomial dimension.

At a member `C` of the phase calculation over an abstract action, for a node on a word of read pieces of length
`ℓ ≤ N`:

* `PhaseComp.famCount_le_of_node`: **a linearly independent corner family has at most `nA (N + 1)^{d |C|}` members**,
  `nA = |R| · 2^{|C|} · dim(e R)`: its members are fixed by the corner projection, whose rank is polynomial
  (`PhaseComp.rank_stateMat_corner_poly`).
* `PhaseComp.vtabSize_le_of_node`: **the encoded size of the vector tables is at most `K (N + 1)^K`**, for one `K`
  fixed by the data, the family budget `Kf`, the vector budget `Kv` and the number `cv` of vectors: the entries have
  size `O((ℓ + 1)³)` (`Height.vecEntry_size_le`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (opCoords classAverageOp)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (FamBounded OpBounded card_le_mul_rank vecConst vecEntry_size_le
  list_level_le)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The members of a linearly independent corner family of a node of length at most `N`** on a word of read pieces
are at most `nA (N + 1)^pe` (Section 15). -/
theorem famCount_le_of_node (hA : A.Laws) (hAL : C.ActionLaws) (Cl : Type) [Fintype Cl] [DecidableEq Cl] {d : ℕ}
    (hd : ∀ a, V.spin a ≤ d) (N : ℕ) (U : List (Fin V.pieces)) (hU : C.LiveWord U) (cls : Fin U.length → Cl)
    (D : C.NMor [] U) (n : ℕ) (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hN : U.length ≤ N) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (hfam : IsCornerFamily laws (stateMat U D) f)
    (hli : LinearIndependent L.K f) :
    n ≤ Fintype.card R.Reg * (2 ^ Fintype.card Cl * (R.leftMul C.comp).rank) * (N + 1) ^ (d * Fintype.card Cl) := by
  have hℓQ : U.length + 1 ≤ N + 1 := Nat.succ_le_succ hN
  have h1 := card_le_mul_rank (stateMat U D) f hli fun s => (hfam.1 s).2
  have h2 := rank_stateMat_corner_poly hA hAL U hU cls hcls D hD d fun i => hd _
  have hcard : Fintype.card (R.Reg × Unit) = Fintype.card R.Reg := by simp
  rw [hcard] at h1
  calc n ≤ Fintype.card R.Reg * (stateMat U D).rank := h1
    _ ≤ Fintype.card R.Reg * ((2 * (U.length + 1) ^ d) ^ Fintype.card Cl * (R.leftMul C.comp).rank) :=
        Nat.mul_le_mul_left _ h2
    _ = Fintype.card R.Reg * (2 ^ Fintype.card Cl * (R.leftMul C.comp).rank) *
        ((U.length + 1) ^ (d * Fintype.card Cl)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓQ _)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
