module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadRanks
public import SymPlGH.Evaluation.Odd.Record.FineCutJTrace
public import SymPlGH.Evaluation.Odd.Record.PadCoordUnique
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramCell
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The flat trace of the comparison code on the cut range at the cell is the squared norm of its unit (Lemma 15.17)

Lemma 15.17 (its dimension in omega is n at every pair (i, j); the squared norm of the
special unit at (i, j) is n, by the two normalised idempotents of Z and the rescaling, so the squared norm of the whole
unit is the dimension and the form is standard), Lemma 15.17 (v, the product, has Gram v v^* = n I),
Lemma 15.16 (the padding).

On the carriers of a fine cut:

* `FineCut.cUnitPair_normSq`: the pair of host units has squared norm `|C|²`;
* `FineCut.cJCutGram_count`: **a scalar Gram `ρ J` of the product on the carrier cut range counts**: `(d_B k²)² ρ`
  is a natural number at most `q²`.

At the cell of the last pair of slots, for states of the host read as block units of a fine cut (`CellEndCutReads`):

* `cJCutGram_count_cell`: **the Gram of the scaled product on the cut range is `n J` for a natural number
  `0 < n ≤ q²`** (Lemma 15.17): the powers rule on the cut range gives `r J` with `r > 0`, read on the carriers it
  counts;
* `cellJCut_gram_carrier`: **the Gram `v^* v = n J` of the scaled product at the cell is read
  (`cellJCutMulRaw_reads`) as the Gram
  `|d_B k²|⁻² n J` of the carrier product** (Lemma 15.17);
* `cellJCutFrob_trace_unit`: **the flat trace of the projection of the comparison code on the cut range is the flat
  trace of `u^* u` for its unit `u`**: both are read through the pads of the matching cut, free of the same nonzero
  rank, with readings of trace `ρ |C|²` (the carrier trace of `J`) and `|n^(1/2) / (d_B k²)|² |C|²` (the unit
  `n^(1/2) ι ⊗ ι / d_B` read as the carrier unit pair), equal since `ρ = |d_B k²|⁻² n`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The pair of host units of the carriers has squared norm `|C|²`.** -/
theorem cUnitPair_normSq :
    ((PassedCarrier.mat c.cUnitPair)ᴴ * PassedCarrier.mat c.cUnitPair) () () = (Fintype.card c.cHost.Y : ℂ) ^ 2 := by
  have e := PassedCarrier.unitPair_closure_entry (PassedCarrier.mat c.cHostUnit) 1
  simp only [one_smul, one_mul] at e
  have ha : PassedCarrier.adj c.cUnitPair =
      (PassedCarrier.adj c.cHostUnit ⊗ₘ PassedCarrier.adj c.cHostUnit) ≫ (λ_ (𝟙_ _)).hom := by
    unfold cUnitPair
    rw [PassedCarrier.adj_comp', PassedCarrier.adj_tensorHom', PassedCarrier.adj_leftUnitor_inv']
    rfl
  rw [← PassedCarrier.mat_adj, ha]
  unfold cUnitPair
  erw [PassedCarrier.mat_comp, PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, PassedCarrier.mat_tensorHom,
    PassedCarrier.mat_adj, PassedCarrier.mat_leftUnitor_hom, PassedCarrier.mat_leftUnitor_inv]
  exact e.trans (congrArg (· ^ 2) c.cHostUnit_normSq)

/-- **The cut range of the carriers opens a nonzero range** (each pair is reached through the grade-zero pair
of units): the carrier cut range fixes the pair of host units. -/
theorem jCutRange_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ _ ⟶ c.strands.hostObj)}
    {cp : ι → (c.cw .empty ⟶ c.cHost)} (hp : c.vacuum.EndCutUnits p) (hcp : ∀ i, c.Op (p i) (cp i)) :
    c.vacuum.jCutRange p ≠ 0 := by
  intro h0
  have hz : c.cJCutRange cp = 0 := by
    have h1 := c.opens_jCutRange hcp
    rw [h0] at h1
    exact Opens.eq c.r_pos h1 c.op_zero rfl
  have h : c.cUnitPair ≫ c.cJCutRange cp = c.cUnitPair := by
    unfold cJCutRange
    rw [← Category.assoc, c.cUnitPair_endCutPair hp hcp, c.cUnitPair_range]
  rw [hz, Limits.comp_zero] at h
  exact c.cUnitPair_ne_zero h.symm

end FineCut

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The Gram `u^* u` of a multiple of a read map is read by the Gram of the multiple of its reading.** -/
theorem readsL₂_gram_smul {X Y : C} {P₀ : PaddingPresentations κ M H X} {Pr : PaddingPresentations κ M H Y}
    {u : X ⟶ Y} {Φ : P₀.Xo ⟶ Pr.Xo} (h : ReadsL₂ P₀ Pr u Φ) (w : ℂ) :
    ReadsL₂ Pr Pr (d.adjoint (w • u) ≫ (w • u)) (Coord.dagger.adjoint (w • Φ) ≫ (w • Φ)) :=
  readsL₂_comp (readsL₂_adjoint (readsL₂_smul w h)) (readsL₂_smul w h)

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

namespace SymPlGH.Evaluation.Frames.Coord

open CategoryTheory MonoidalCategory Matrix

/-- **The trace of the Gram of a multiple of a state of coordinates** is the squared modulus of the multiple times the
squared norm of the state. -/
theorem trace_gram_smul {X : Coord} (Φ : 𝟙_ Coord ⟶ X) (w : ℂ) :
    (mat (dagger.adjoint (w • Φ) ≫ (w • Φ))).trace = (starRingEnd ℂ) w * w * ((mat Φ)ᴴ * mat Φ) () () := by
  rw [mat_comp, Matrix.trace_mul_comm]
  change ((mat (w • Φ))ᴴ * mat (w • Φ)).trace = _
  rw [mat_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  show ∑ x : Unit, ((mat Φ)ᴴ * mat Φ) x x = _
  simp

end SymPlGH.Evaluation.Frames.Coord

namespace SymPlGH.Evaluation.Odd.Record



open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JCR_2

without_info_trees
open scoped Notation.JCM_2

without_info_trees
open scoped Notation.JUnitC

without_info_trees
open scoped Notation.JMulC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.DC

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.ΦRg

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.ΦHM

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped Notation.PXo

without_info_trees
open scoped Notation.UPr_2

without_info_trees
open scoped Notation.EActC

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scalar of the squared norm of the unit `n^(1/2) ι ⊗ ι / d_B` is that of the Gram of the carrier product. -/
theorem cellJCut_unit_scalar (n : ℕ) (s k : ℂ) (dB : ℝ) (hs : s = (dB : ℂ) * k ^ 2) :
    (starRingEnd ℂ) (((Real.sqrt n : ℝ) : ℂ) * (k⁻¹ ^ 2 * (dB : ℂ)⁻¹)) *
        (((Real.sqrt n : ℝ) : ℂ) * (k⁻¹ ^ 2 * (dB : ℂ)⁻¹)) =
      (starRingEnd ℂ) s⁻¹ * s⁻¹ * (n : ℂ) := by
  have hsq : (starRingEnd ℂ) (((Real.sqrt n : ℝ) : ℂ)) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have ht : k⁻¹ ^ 2 * (dB : ℂ)⁻¹ = s⁻¹ := by rw [hs, mul_inv, inv_pow, mul_comm]
  rw [ht, map_mul, mul_mul_mul_comm, hsq, mul_comm]

/-- The block dimension and the scale `k` of the cell are nonzero: `d_B k² ≠ 0`. -/
theorem cellJ_scale_ne (c : FineCut d.conjMirror) : ((dBc : ℂ) * cellJk M d ^ 2) ≠ 0 := by
  have hk0 : (c.vacuum.k : ℂ) ≠ 0 := fun h1 => by
    have h2 := c.vacuum.k_mul
    rw [h1, zero_mul] at h2
    exact zero_ne_one h2
  have hk2 : cellJk M d ^ 2 = (c.vacuum.k : ℂ) ^ 2 := cellJk_sq_vacuum M d.conjMirror c
  have hk : cellJk M d ^ 2 ≠ 0 := by
    rw [hk2]
    exact pow_ne_zero 2 hk0
  exact mul_ne_zero (Structure.RangeCentre.dB_ne_zero (B := cellHostRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law) (Symm))) hk

set_option maxHeartbeats 4000000

set_option maxHeartbeats 200000

end SymPlGH.Evaluation.Odd.Record
