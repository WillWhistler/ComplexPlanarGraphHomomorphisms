module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellVacua
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip

/-!
# The passages of the whole host vacuum at the cell (Lemmas 15.16 and 15.17)

Lemma 15.17 (the bundles have actual half-passages through `V` and `Vᵛ`; `F_R(X_)` is the sum over `c` of `X^c`,
the `c` summand the whole transported `X^c` over `R` with its passage, its
`z_c` cut the matching corner), Lemma 15.16 (the vacuum `C_0 = D_0 ⊗_τ A_0`, the vacuum of the mirror probe first;
`P_B` passes the S-host).

At the cell `c₀ = (l₀, r₀)` the vacuum of the host `Q ⊗ P`, in the order of Lemma 15.16 and of the twisted product of
the two probes (the mirror probe `Q` first), without the cut by the position of the cell (`cellHostVacU`), is a
self-adjoint idempotent; its range `cellVacObjU` (with inclusion `cellVacιU`) is the whole lift at the slots of the
cell. The host passes the wire and its dual by the cables of the chains and of their genuine mates of the two probes,
the mirror probe passing first (`cellHostPassW`, `cellHostPassWd`, the passages `S ⊗ R` and `Sᵛ ⊗ Rᵛ` of the joint
side); the vacua of the two probes are natural for them (`cellVacL_chain`, `cellVacR_chain`, `cellVacL_mate`,
`cellVacR_mate`), hence so is the vacuum of the host (`cellHostVacU_naturalW`, `cellHostVacU_naturalWd`), and the host
passages restrict to the whole lift (`cellVacPassW`, `cellVacPassWd`), through the words of the wire and its dual by
cabling (`cellVacPassWWd`, `cellVacPassWdW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false)) (r₀ : Fin (M.outerFamily.slotCount O.sort true))

/-- **The vacuum of the host at the cell without the cut** (Lemma 15.17: the whole lift at the slots of the cell;
Lemma 15.16): the product of the vacua of the two probes, the vacuum of the mirror probe first. -/
abbrev cellHostVacU :
    M.rightSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ⊗
        M.leftSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) ⟶
      M.rightSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ⊗
        M.leftSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) :=
  M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ⊗ₘ
    M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)

/-- **The vacuum of the host without the cut is idempotent.** -/
theorem cellHostVacU_idem :
    cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ ≫
        cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ =
      cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ :=
  (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun f g => f ⊗ₘ g)
    (M.rightSide.probeVac_idem (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _)
    (M.leftSide.probeVac_idem (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _))

/-- **The vacuum of the host without the cut is self-adjoint.** -/
theorem cellHostVacU_adjoint :
    BimCat.adj (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) =
      cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ :=
  (BimCat.adj_tensorHom_bim _ _).trans (congrArg₂ (fun f g => f ⊗ₘ g)
    (M.rightSide.probeVac_adjoint (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _)
    (M.leftSide.probeVac_adjoint (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _))

/-- **The whole lift at the slots of the cell**: the range of the vacuum of the host without the cut. -/
abbrev cellVacObjU : BimCat (cornerRefFrobenius hV) :=
  BimCat.rangeObj (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
    (cellHostVacU_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
    (cellHostVacU_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)

/-- The inclusion of the whole lift into the host. -/
abbrev cellVacιU : cellVacObjU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ ⟶
    M.rightSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ⊗
      M.leftSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) :=
  BimCat.rangeι (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
    (cellHostVacU_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
    (cellHostVacU_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)

/-- **The passage of the host through the wire** (Section 15): the cable of the chains of the two probes, the
mirror probe passing first. -/
abbrev cellHostPassW :
    Structure.Passage BimCat.bimMonoidalDagger
      (M.rightSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ⊗
        M.leftSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.W) :=
  ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S.chainPassage.tensorLeft
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.chainPassage

/-- **The passage of the host through the dual of the wire**: the cable of the genuine mates of the chains, the mirror
probe passing first. -/
abbrev cellHostPassWd :
    Structure.Passage BimCat.bimMonoidalDagger
      (M.rightSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ⊗
        M.leftSide.shoreProbeObj O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.Wd) :=
  ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S.matePassage.tensorLeft
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.matePassage

/-- **The vacuum of the host without the cut is natural for the passage through the wire**
(Lemma 15.16: `P_B` passes the
S-host): the vacua of the two probes are natural for their chains. -/
theorem cellHostVacU_naturalW :
    Detectors.ObjNatural (cellHostPassW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
      (cellHostPassW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
      (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) :=
  Detectors.ObjNatural.tensor (cellVacR_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
    (cellVacL_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)

/-- **The vacuum of the host without the cut is natural for the passage through the dual of the wire.** -/
theorem cellHostVacU_naturalWd :
    Detectors.ObjNatural (cellHostPassWd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
      (cellHostPassWd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
      (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) :=
  Detectors.ObjNatural.tensor (cellVacR_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
    (cellVacL_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)

/-- **The half-passage of the whole lift through the wire** (Lemma 15.17): the passage of the host restricted to the
range of its vacuum. -/
def cellVacPassW :
    Structure.Passage BimCat.bimMonoidalDagger (cellVacObjU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.W) :=
  (cellHostPassW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).restrict
    (cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) (BimCat.rangeι_iso _ _ _) (by
      have e := BimCat.rangeι_range (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
        (cellHostVacU_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
        (cellHostVacU_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
      change ((BimCat.adj (cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) ≫
          cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) ▷ _) ≫ _ =
        _ ≫ (_ ◁ (BimCat.adj (cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) ≫
          cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀))
      rw [e]
      exact cellHostVacU_naturalW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)

/-- **The half-passage of the whole lift through the dual of the wire** (Lemma 15.17). -/
def cellVacPassWd :
    Structure.Passage BimCat.bimMonoidalDagger (cellVacObjU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.Wd) :=
  (cellHostPassWd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).restrict
    (cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) (BimCat.rangeι_iso _ _ _) (by
      have e := BimCat.rangeι_range (cellHostVacU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
        (cellHostVacU_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
        (cellHostVacU_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)
      change ((BimCat.adj (cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) ≫
          cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) ▷ _) ≫ _ =
        _ ≫ (_ ◁ (BimCat.adj (cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀) ≫
          cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀))
      rw [e]
      exact cellHostVacU_naturalWd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀)

end SymPlGH.Evaluation.Odd.Record
