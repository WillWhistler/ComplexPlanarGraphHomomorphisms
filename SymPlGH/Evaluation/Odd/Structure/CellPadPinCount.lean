module

public import SymPlGH.Evaluation.Odd.Structure.CellPadRep
public import SymPlGH.Evaluation.Odd.Record.FineCutGrades
public import SymPlGH.Evaluation.Odd.Selection.CutRestrict
public import SymPlGH.Evaluation.Odd.Selection.CutSheetExchange
public import SymPlGH.Evaluation.Odd.Selection.PinSupportCount

/-!
# The blocks met by a pin of a sheet of the pad of a cell (Lemma 15.17)

See Lemma 15.17.

* `hostMatchingCut_finrank_C`: the span of the left multiplications of the flat host is all of them,
  `dim C = |ι|` (the Gram scalar is `1 / |G|`, `MatchingCutAlgebra.finrank_C_eq`);
* `FineCut.card_cutAlg_G`: the number of grades of the matching cut of a fine cut is `s_R s_L`;
* `ShoreMatrices.cellPadCut_finrank_C`: on the pad of a cell, at a scalar corner, `dim C = |S| |T|`;
* `ShoreMatrices.cellPadSheet_pinSupport_inputs`: **on a sheet `J` of the pad, for pin blocks of trace `|S| |T| / q`
  commuting with the grades read on the sheet, and any family of block units of the sheet, the blocks `S_o` met by a
  pin `Q_o` and the order `n` of their common stabilizer have `|S_o| n = s_R s_L`**, with the block units commuting with
  `Q_o` and killed by `Q_o` off `S_o`. No single orbit of the blocks is assumed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace Fine

section HostFlat

open SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **The span of the left multiplications of the flat host is all of them**: `dim C = |ι|`. -/
theorem hostMatchingCut_finrank_C (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) :
    Module.finrank ℂ (hostMatchingCut Hs laws hstd).C = Fintype.card Hs.H.bo.bim.ι := by
  have h := (hostMatchingCut Hs laws hstd).finrank_C_eq
  rw [hostMatchingCut_gramScalar] at h
  have hG : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : (Module.finrank ℂ (hostMatchingCut Hs laws hstd).C : ℂ) = (Fintype.card Hs.H.bo.bim.ι : ℂ) := by
    rw [h]
    change (Fintype.card Γ : ℂ) * ((((Fintype.card Γ : ℝ))⁻¹ : ℝ) * (Fintype.card Hs.H.bo.bim.ι : ℂ)) = _
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul]
  exact_mod_cast e

end HostFlat

namespace FineCut

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

attribute [local instance] StrandComponent.positionGroup

/-- **The number of grades of the matching cut of a fine cut is `s_R s_L`.** -/
theorem card_cutAlg_G : Fintype.card c.cutAlg.G = c.strands.KR.s * c.strands.KL.s :=
  c.strands.card_grades

/-- **The span of the grades of the matching cut of a fine cut is all left multiplications of its host.** -/
theorem cutAlg_finrank_C : Module.finrank ℂ c.cutAlg.C = Fintype.card c.cutAlg.ι :=
  hostMatchingCut_finrank_C _ c.laws c.std

end FineCut

end Fine

namespace OddSupportPair.ShoreMatrices

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  {d : FineCodeData M.X charts.right charts.left} {c₀ : FineCut d}
  (hcard : Fintype.card (M.cutHostι d c₀) = Fintype.card (pair.leftSupport × pair.rightSupport))
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)
  (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (pLv : CPass O.res V M.Lv) (hk : 0 < (cornerRefFrobenius hV).k)

include hcard in
/-- **On the pad of a cell, at a scalar corner, the span of the grades has dimension `|S| |T|`.** -/
theorem cellPadCut_finrank_C :
    Module.finrank ℂ (M.cellPadCut hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).C =
      Fintype.card (pair.leftSupport × pair.rightSupport) :=
  ((M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).finrank_transport_C.trans
    c₀.cutAlg_finrank_C).trans hcard

section Sheet

variable {κ' : Type} [Fintype κ'] [DecidableEq κ']
  (J : Matrix (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
    (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.ι κ' ℂ)
  (hJ : Jᴴ * J = 1)
  (hE : ∀ {g : c₀.cutAlg.G} {x : Matrix c₀.cutAlg.ι c₀.cutAlg.ι ℂ}, x ∈ c₀.cutAlg.part g →
    J * Jᴴ * (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x =
      (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x * (J * Jᴴ))
  {cJ : ℝ} (hcJ : 0 < cJ) (htrJ : ∀ {g : c₀.cutAlg.G} {x : Matrix c₀.cutAlg.ι c₀.cutAlg.ι ℂ}, x ∈ c₀.cutAlg.part g →
    (Jᴴ * (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x * J).trace =
      (cJ : ℂ) * ((M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x).trace)

/-- **The matching cut of a scalar-corner fine cut read on one sheet of the pad of a cell.** -/
abbrev cellPadSheetCut : Selection.MatchingCutAlgebra :=
  c₀.cutAlg.transport ((M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).restrict J hJ hE hcJ htrJ)

theorem cellPadSheetCut_finrank_C :
    Module.finrank ℂ (M.cellPadSheetCut hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ).C =
      Fintype.card (pair.leftSupport × pair.rightSupport) :=
  ((((M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).restrict J hJ hE hcJ
    htrJ).finrank_transport_C).trans c₀.cutAlg_finrank_C).trans hcard

theorem cellPadSheetCut_card_G :
    Fintype.card (M.cellPadSheetCut hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ).G =
      c₀.strands.KR.s * c₀.strands.KL.s :=
  c₀.card_cutAlg_G

end Sheet

/-- **The blocks met by a pin of a sheet of the pad of a cell** (Lemma 15.17): for a sheet `J`
of the pad identified with `ℂ^q`, pin blocks `Q_t` of trace `|S| |T| / q` commuting with the grades read on the sheet,
and a family of block units `Z` of the sheet, there is `n` with: the block units are orthogonal idempotents summing to
`1` and commuting with `Q_o`; `Q_o` kills every block outside the blocks `S_o` it meets; every block of `S_o` has a
stabilizer of order `n`; and **`|S_o| n = s_R s_L`**. -/
theorem cellPadSheet_pinSupport_inputs
    (J : Matrix (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.ι (Fin q) ℂ)
    (hJ : Jᴴ * J = 1)
    (hE : ∀ {g : c₀.cutAlg.G} {x : Matrix c₀.cutAlg.ι c₀.cutAlg.ι ℂ}, x ∈ c₀.cutAlg.part g →
      J * Jᴴ * (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x =
        (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x * (J * Jᴴ))
    {cJ : ℝ} (hcJ : 0 < cJ)
    (htrJ : ∀ {g : c₀.cutAlg.G} {x : Matrix c₀.cutAlg.ι c₀.cutAlg.ι ℂ}, x ∈ c₀.cutAlg.part g →
      (Jᴴ * (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x * J).trace =
        (cJ : ℂ) * ((M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).ρ x).trace)
    (Z : Selection.CentralBlocks
      (M.cellPadSheetCut hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ))
    {Tp : Type} [Fintype Tp] [DecidableEq Tp] (Q : Tp → Matrix (Fin q) (Fin q) ℂ) (hherm : ∀ t, (Q t)ᴴ = Q t)
    (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0) (hsum : ∑ t, Q t = 1)
    (hQ : ∀ t g, ∀ x ∈ (M.cellPadSheetCut hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ).part g,
      Q t * x = x * Q t)
    (htr : ∀ t, (Q t).trace = (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹)
    (o : Tp) (hQo : Q o ≠ 0) :
    ∃ n : ℕ, (∑ a, Z.p a = 1) ∧ (∀ a b, Z.p a * Z.p b = if a = b then Z.p a else 0) ∧
      (∀ a, Q o * Z.p a = Z.p a * Q o) ∧ (∀ a, a ∉ Z.pinSupport (Q o) → Q o * Z.p a = 0) ∧
      (∀ a ∈ Z.pinSupport (Q o), Fintype.card {g : c₀.cutAlg.G // Z.move g a = a} = n) ∧
      ((Z.pinSupport (Q o)).card : ℂ) * (n : ℂ) = (c₀.strands.KR.s : ℂ) * (c₀.strands.KL.s : ℂ) := by
  have hq : (q : ℂ) ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by exact_mod_cast h0
    subst hq0
    exact hQo (Matrix.ext fun i => Fin.elim0 i)
  have hdim : (Module.finrank ℂ
      (M.cellPadSheetCut hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ).C : ℂ) =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (Fintype.card (Fin q) : ℂ) := by
    rw [M.cellPadSheetCut_finrank_C hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, mul_assoc, inv_mul_cancel₀ hq,
      mul_one]
    push_cast
    ring
  exact Z.pinSupport_inputs_of_traces Q hherm horth hsum hQ _ htr hdim o hQo
    (M.cellPadSheetCut_card_G hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk J hJ hE hcJ htrJ)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
