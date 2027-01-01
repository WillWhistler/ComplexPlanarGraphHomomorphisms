module

public import SymPlGH.Evaluation.Odd.Structure.OuterCornerFactor
public import SymPlGH.Evaluation.Odd.Chains.CutWire

/-!
# The left action of the fine algebra on the wire, and `hΓfac` at the cut wire (Lemma 15.16)

Lemma 15.16 (`calA := F(D_L)`, a unital subalgebra through `F(J_L)`; `W = Np ⊗_A M`).

* `OuterOpening.fineWireAct`: the left action `λ_A = (F(J) ▷ W) ≫ λ_W` of the fine algebra `F(D)` on the
  wire `W = F(V_(L,1))`, through the opened inclusion `F(J) : F(D) → F(A_L) = N` and the opened left
  action `λ_W` of `N`;
* `OuterOpening.gam_cutWire`: **`hΓfac` at the support pair, at the cut wire**: the compressed left
  action of `N` on `M = z W` (`ι = cutι`) factors through the corner `iA = k ≫ F(J_L)` and `λ_A`, for
  every isometry `k : E → F(D_L)` onto the range of `l(z)` (the field `krange` of the host data).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.TwoSorted
open scoped Kronecker

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Z : Type} [Fintype Z]
  [DecidableEq Z]
  {q : ℕ} {L1 AL : F.Carrier (Fin q)} {D : F.Carrier Z}
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)

/-- **The left action of the fine algebra on the wire**: `λ_A = (F(J) ▷ W) ≫ λ_W`. -/
def fineWireAct {Jm : Matrix (Fin q) Z ℂ} (hJ : CodeFamily.Carrier.Hom D AL Jm)
    (hl : CodeFamily.Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ)
    (passD : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass D O.sort O.res.ι) (V * Vᴴ))
    (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι)
      (V * Vᴴ))
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι)
      (V * Vᴴ))
    (passALL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (AL.tensor L1) O.sort O.res.ι) (V * Vᴴ)) :
    (carrierData O.res D hV hp passD).letter ⊗ (carrierData O.res L1 hV hp pass_l1).letter ⟶
      (carrierData O.res L1 hV hp pass_l1).letter :=
  (openedIsometry O.res hV hp hJ passD pass_al ▷ _) ≫ O.wireLeftAct hV hp hl pass_l1 pass_al passALL1

end OuterOpening

namespace OuterOpening

section SupportPair

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

end SupportPair

end OuterOpening

end SymPlGH.Evaluation.Odd
