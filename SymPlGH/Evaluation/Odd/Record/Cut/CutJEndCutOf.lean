module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutFlatTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of an end cut, and their descent to any carrier map it opens (Section 15)

See Section 15.

At a cut with crossings and a vacuum `W`, an endomorphism `D` of the host letter has **the laws of an end cut**
(`CutVacuumCentre.EndCutLaws`) when it is a self-adjoint idempotent commuting on both letters with the range `J′` and
the total-zero projection, fixing the pair of host units, and the range `J = (D ⊗ D) J′` (`jCutRangeW`) carries the
product with its support, Frobenius identity, partial trace and the count of a scalar Gram. The end cut by block
units has these laws (`EndCutUnits.endCutLaws`).

At a fine cut, for an end cut `D` with these laws and **any** natural map `Dc` of the host carrier that it opens, the
carrier facts descend from the component; no state of the carrier is read by a block unit:

* `cEndCutW_proj`, `cEndCutPairW_comm`, `cEndCutPairW_totalZero_comm`, `cUnitPairW_endCutPair`, `cJCutRangeW_proj`;
* `cJCutRangeW_close`, `cJCutRangeW_frobenius`: the product on the carrier cut range `(Dc ⊗ Dc) J′`;
* `cJCutRangeW_partialTrace_of_gram`, `cJCutRangeW_trace_of_gram`, `cJCutGramW_count`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric

universe u v

section Component

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The range `J` with an end cut `D` on both letters**: `(D ⊗ D) J′`. -/
def jCutRangeW (Dw : K.hostObj ⟶ K.hostObj) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (Dw ⊗ₘ Dw) ≫ W.jUncutRange

/-- **The laws of an end cut** (Lemma 15.17): a self-adjoint idempotent of the host letter commuting on both
letters with `J′` and with the total-zero projection, fixing the pair of host units, whose range `J = (D ⊗ D) J′` is a
self-adjoint idempotent carrying the product with its support, the Frobenius identity and the partial trace of
`J` as the Gram on the pair of units, and on which a scalar Gram `ρ J` of the product counts:
`(d_B k²)² ρ` is a natural number at most the number of grades. -/
structure EndCutLaws (Dw : K.hostObj ⟶ K.hostObj) : Prop where
  idem : Dw ≫ Dw = Dw
  adjoint : D.adjoint Dw = Dw
  pair_comm : (Dw ⊗ₘ Dw) ≫ W.jUncutRange = W.jUncutRange ≫ (Dw ⊗ₘ Dw)
  totalZero_comm : (Dw ⊗ₘ Dw) ≫ K.totalZero = K.totalZero ≫ (Dw ⊗ₘ Dw)
  unitPair : K.unitPair ≫ (Dw ⊗ₘ Dw) = K.unitPair
  range_idem : W.jCutRangeW Dw ≫ W.jCutRangeW Dw = W.jCutRangeW Dw
  range_adjoint : D.adjoint (W.jCutRangeW Dw) = W.jCutRangeW Dw
  mul_supp : (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw =
    (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw
  frobenius : (W.jCutRangeW Dw ⊗ₘ
      D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw)) ≫
      ((W.jCutRangeW Dw ⊗ₘ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw)) ≫
        (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).inv) ≫
      (((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ⊗ₘ W.jCutRangeW Dw) =
    ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw)
  partialTrace : pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) =
    K.unitPair ≫ D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw
  gram_count : ∀ ρ : ℂ,
    D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw = ρ • W.jCutRangeW Dw →
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n

variable {W}

/-- **The end cut by block units has the laws of an end cut** (Lemma 15.17), when the end cut passes
the crossings, the pairs pass, the centre facts hold and the pair of host units is nonzero. -/
theorem EndCutUnits.endCutLaws {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ C ⟶ K.hostObj)}
    (hp : W.EndCutUnits p) (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hX : W.EndCutPasses p)
    (hu : K.unitPair ≠ 0) : W.EndCutLaws (W.endCut p) where
  idem := hp.endCut_idem
  adjoint := hp.endCut_adjoint
  pair_comm := hp.endCutPair_comm
  totalZero_comm := hp.endCutPair_totalZero_comm
  unitPair := hp.unitPair_endCutPair
  range_idem := hp.jCutRange_idem
  range_adjoint := hp.jCutRange_adjoint
  mul_supp := hp.jCutRange_pairMul_supp hP hX
  frobenius := hp.jCutRangeMul_frobenius hP hX
  partialTrace := hp.jCutRange_partialTrace_gram hP hX
  gram_count _ h := hp.jCutGram_count_adj hZ hP hX (hp.jCutRange_ne_zero hu) h

end CutVacuumCentre

end Component

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The range `J` with a carrier end cut on both letters**: `(D_c ⊗ D_c) J′`. -/
def cJCutRangeW (Dc : c.cHost ⟶ c.cHost) : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost :=
  (Dc ⊗ₘ Dc) ≫ c.cJRange

variable {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}

/-- **The range `J` with an end cut opens the carrier range with the carrier map it opens.** -/
theorem opens_jCutRangeW (hg : c.Op Dw Dc) : c.Op (c.vacuum.jCutRangeW Dw) (c.cJCutRangeW Dc) := by
  unfold CutVacuumCentre.jCutRangeW cJCutRangeW
  have hh := (hg.tensor hg).comp c.opens_jUncutRange
  exact hh

variable (hl : c.vacuum.EndCutLaws Dw) (hg : c.Op Dw Dc)
include hl hg

/-- **The carrier end cut is an orthogonal projection** (descent from the component). -/
theorem cEndCutW_proj : Dc ≫ Dc = Dc ∧ PassedCarrier.adj Dc = Dc :=
  Opens.proj_of_proj c.r_pos hg hl.idem hl.adjoint

/-- **The carrier end cuts on both letters commute with the range `J′`.** -/
theorem cEndCutPairW_comm : (Dc ⊗ₘ Dc) ≫ c.cJRange = c.cJRange ≫ (Dc ⊗ₘ Dc) :=
  Opens.comm_of_comm c.r_pos (hg.tensor hg) c.opens_jUncutRange hl.pair_comm

/-- **The range `J` with the carrier end cuts is a natural projection.** -/
theorem cJCutRangeW_proj :
    c.cJCutRangeW Dc ≫ c.cJCutRangeW Dc = c.cJCutRangeW Dc ∧ PassedCarrier.adj (c.cJCutRangeW Dc) = c.cJCutRangeW Dc :=
  Opens.proj_of_proj c.r_pos (c.opens_jCutRangeW hg) hl.range_idem hl.range_adjoint

/-- **The carrier end cuts on both letters commute with the total-zero projection of the carriers.** -/
theorem cEndCutPairW_totalZero_comm : (Dc ⊗ₘ Dc) ≫ c.cTotalZero = c.cTotalZero ≫ (Dc ⊗ₘ Dc) :=
  Opens.comm_of_comm c.r_pos (hg.tensor hg) c.opens_totalZero hl.totalZero_comm

/-- **The carrier end cuts on both letters fix the pair of host units of the carriers.** -/
theorem cUnitPairW_endCutPair : c.cUnitPair ≫ (Dc ⊗ₘ Dc) = c.cUnitPair :=
  Opens.eq c.r_pos (c.opens_unitPair.comp (hg.tensor hg)) c.opens_unitPair hl.unitPair

omit hl hg in
/-- The carrier cut range lies in `J′`. -/
theorem cJCutRangeW_range : c.cJCutRangeW Dc ≫ c.cJRange = c.cJCutRangeW Dc := by
  unfold cJCutRangeW
  rw [Category.assoc, c.cJRange_idem]

omit hl hg in
/-- On the carrier cut range the product may be taken with the total-zero cable. -/
theorem cJCutRangeW_pairMulRawT :
    (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRawT =
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw := by
  have e : c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc =
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ (c.cJRange ⊗ₘ c.cJRange) := by
    rw [tensorHom_comp_tensorHom, c.cJCutRangeW_range]
  rw [e, Category.assoc, c.cJRange_pairMulRawT, ← Category.assoc, ← e]

/-- **The product of the carriers on the cut range is supported on the cut range**, descended from the
component. -/
theorem cJCutRangeW_pairMul_supp :
    (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc =
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw := by
  have h1 := ((c.opens_jCutRangeW hg).tensor (c.opens_jCutRangeW hg)).comp
    (c.opens_pairMulRaw.comp (c.opens_jCutRangeW hg))
  have h2 := ((c.opens_jCutRangeW hg).tensor (c.opens_jCutRangeW hg)).comp c.opens_pairMulRaw
  exact Opens.eq c.r_pos h1 h2 hl.mul_supp

/-- **The carrier cut range is closed under the product**, in the form read at the cell. -/
theorem cJCutRangeW_close :
    ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRawT) ≫ c.cJCutRangeW Dc =
      ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRawT) ≫ c.cJRange := by
  have key := congrArg (· ≫ c.cJRange) (c.cJCutRangeW_pairMul_supp hl hg)
  simp only [Category.assoc, c.cJCutRangeW_range] at key
  rw [c.cJCutRangeW_pairMulRawT, Category.assoc, Category.assoc]
  exact key

/-- **The product of the carriers between the cut ranges satisfies the Frobenius identity on the cut range**
(Lemma 15.17), descended from the component. -/
theorem cJCutRangeW_frobenius :
    (c.cJCutRangeW Dc ⊗ₘ
        PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc)) ≫
        ((c.cJCutRangeW Dc ⊗ₘ (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc)) ≫ (α_ _ _ _).inv) ≫
        (((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ⊗ₘ c.cJCutRangeW Dc) =
      ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
        PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) := by
  have hJ := c.opens_jCutRangeW hg
  have hV := (hJ.tensor hJ).comp (c.opens_pairMulRaw.comp hJ)
  have hL := (hJ.tensor hV.adjoint).comp (((hJ.tensor (hJ.tensor hJ)).comp (Opens.associator_inv _ _ _)).comp
    (hV.tensor hJ))
  have hR := hV.comp hV.adjoint
  exact Opens.eq c.r_pos hL hR hl.frobenius

/-- **On the carriers the partial trace of `J` through two host cups is the Gram of the product on `J` applied to the
pair of host units** (Lemma 15.17). -/
theorem cJCutRangeW_partialTrace :
    pairPartialTrace c.cHostCup c.cHostMul (c.cJCutRangeW Dc) =
      c.cUnitPair ≫ PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
        (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc := by
  have hJ := c.opens_jCutRangeW hg
  have hV := (hJ.tensor hJ).comp (c.opens_pairMulRaw.comp hJ)
  have hL := c.opens_pairPartialTrace c.opens_hostCup c.opens_hostMul hJ
  have hR := c.opens_unitPair.comp (hV.adjoint.comp hV)
  exact Opens.eq c.r_pos hL hR hl.partialTrace

/-- The carrier cut range fixes the pair of host units. -/
theorem cUnitPair_cJCutRangeW : c.cUnitPair ≫ c.cJCutRangeW Dc = c.cUnitPair := by
  unfold cJCutRangeW
  rw [← Category.assoc, c.cUnitPairW_endCutPair hl hg, c.cUnitPair_range]

/-- **On the carriers the partial trace of `J` is `ρ` times the pair of host units when the Gram of the product on `J`
is `ρ J`.** -/
theorem cJCutRangeW_partialTrace_of_gram {ρ : ℂ}
    (hgram : PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc = ρ • c.cJCutRangeW Dc) :
    pairPartialTrace c.cHostCup c.cHostMul (c.cJCutRangeW Dc) = ρ • c.cUnitPair := by
  rw [c.cJCutRangeW_partialTrace hl hg, hgram, Linear.comp_smul, c.cUnitPair_cJCutRangeW hl hg]

/-- **The dimension of the cut comparison code on the carriers** (Lemma 15.17): when the Gram of the product on the
cut range `J` is `ρ J`, the trace of `J` is `ρ` times the square of the dimension of the host. -/
theorem cJCutRangeW_trace_of_gram {ρ : ℂ}
    (hgram : PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc = ρ • c.cJCutRangeW Dc) :
    (PassedCarrier.mat (c.cJCutRangeW Dc)).trace = ρ * (Fintype.card c.cHost.Y : ℂ) ^ 2 := by
  rw [← c.pairClosure_trace, c.cJCutRangeW_partialTrace_of_gram hl hg hgram]
  have hn := c.cHostUnit_normSq
  unfold cUnitPair
  erw [PassedCarrier.mat_comp, PassedCarrier.mat_comp, PassedCarrier.mat_smul, PassedCarrier.mat_comp,
    PassedCarrier.mat_tensorHom, PassedCarrier.mat_tensorHom, PassedCarrier.mat_adj, PassedCarrier.mat_leftUnitor_hom,
    PassedCarrier.mat_leftUnitor_inv]
  refine (PassedCarrier.unitPair_closure_entry (PassedCarrier.mat c.cHostUnit) ρ).trans ?_
  exact congrArg (fun t => ρ * t ^ 2) hn

/-- **The Gram of the product on the carrier cut range counts** (Lemma 15.17): if it is `ρ J`, then `(d_B k²)² ρ`
is a natural number at most `q²`. -/
theorem cJCutGramW_count {ρ : ℂ}
    (h : PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc = ρ • c.cJCutRangeW Dc) :
    ∃ n : ℕ, n ≤ q ^ 2 ∧ (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  have hv := ((c.opens_jCutRangeW hg).tensor (c.opens_jCutRangeW hg)).comp
    (c.opens_pairMulRaw.comp (c.opens_jCutRangeW hg))
  have hgr := c.op_eq_of_eq (hv.adjoint.comp hv) ((c.opens_jCutRangeW hg).smul ρ) h
  obtain ⟨n, hn, e⟩ := hl.gram_count ρ hgr
  exact ⟨n, hn.trans c.card_grades_le, e⟩

end FineCut

end SymPlGH.Evaluation.Odd.Fine
