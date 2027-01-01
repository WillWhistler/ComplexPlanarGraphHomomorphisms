module

public import SymPlGH.Decision.Compile.Bal.OrdinaryReplica
public import SymPlGH.Decision.Compile.Bal.DetectorBranchC

/-!
# The ordinary branch at a central unit component

Section 43 (restriction to simple unit components may be used to verify the
sharpness identities, with the answers reassembled before closure; the bounds are given directly over the full
frame), Section 41, Theorem 45.2, Lemma 6.7 (the normal form) and Lemma 43.6 (the pair criterion,
possibly component by component).

`ordinary_branchCompleteC_of_rows_rep`: the bounded completeness of the ordinary branch follows from the bounded
pair theorem without a simple unit (`PairShapeDataC`) and, at every normal form of every sheet of the branch at
FRT, detector data at a central unit component of `Tc` with the listed data of the branch (`DetectorSupplyC` at the
integers `ordParams`). The normal form is that of `ordinary_branchCompleteB_of_rows_rep`: an edge scale `s ≠ 0` and
a lift of the scaled matrix with scale one and core diagonal one, the scaled matrix at FRT, its entries `l`-th roots
of unity (`OrdPal.exists_codeNormalLift`, `ordinaryFRT_smul`). In Section 43 the ambient is the concrete category over
the pointed regular frame of the code `replicaKin Lf _ _ _ (ordDigits c Lf _ _ _)` of the mixed replica.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary SymPlGH.Decision.ReplicaDatum
open SymPlGH.GHStatement

universe u v

/-- **Bounded completeness of the ordinary branch at central unit components** (for Theorem 43.9).
At every code of the branch denoting a sheet at FRT, for every normal form of the
sheet (an edge scale `s ≠ 0` and a lift `Lf` of the scaled matrix with scale one and core diagonal one, the scaled
matrix at FRT, its entries `l`-th roots of unity), detector data at a central unit component of `Tc` with the listed
data of the branch at the integers `ordParams (ints c)` (`DetectorSupplyC`), together with the bounded pair theorem
without a simple unit, give the bounded completeness of the branch with the size `ordSize pnorm ints`. -/
theorem ordinary_branchCompleteC_of_rows_repAt {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (hpnorm : Computable pnorm) (ints : SheetCode → OrdInts)
    (hints : Computable ints)
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (ordSize pnorm ints)
      (ordSize_computable hpnorm hints))
    (hB : PairShapeDataC.{max u v, v} pnorm bnd)
    (hrows : ∀ (c : SheetCode) {q : ℕ} (P : Presentation q) (L : List ℝ), branchOf c = .ordinaryOdd →
      Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → (EdgeProblem.ordinary P).FRT →
      Described c (.ordinary P) L →
      ∀ (s : P.field.K) (_ : s ≠ 0)
        (Lf : OrdinaryLift fun x y => P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y)),
        (∀ a, Lf.core a a = 1) → Lf.scale = 1 → OrdinaryFRT (s • Matrix.of P.interaction.table) →
        (∀ x y, P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) ^ OrdPal.ordLAt pf c = 1) →
        DetectorSupplyC.{u, v} sps .ordinaryOdd bnd (ordParams (ints c)) c L) :
    BranchCompleteB spec .ordinaryOdd := by
  refine detector_branchCompleteC (sps := sps) .ordinaryOdd pnorm bnd (fun c => ordParams (ints c))
    (ordSize_computable hpnorm hints) he hB fun c S L hb hd hS hF hL => ?_
  cases S with
  | sorted F B => exact absurd (hd.1.symm.trans (ordinary_of_branchOf hb)) (by simp [EdgeProblem.isOrdinary])
  | ordinary P =>
    have h1 := OrdPal.exists_codeNormalLiftAt pf P hS hd
    obtain ⟨s, hs, Lf, hdiag, scale, hroot⟩ := h1
    exact hrows c P L hb hd hS hF hL s hs Lf hdiag scale (ordinaryFRT_smul _ hs hF) hroot

end SymPlGH.Decision.Compile.Bal
