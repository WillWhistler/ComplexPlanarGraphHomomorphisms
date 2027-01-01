module

public import SymPlGH.Evaluation.Odd.Record.CentresDimension
public import SymPlGH.Evaluation.Odd.Record.DoubleCutUnitSupport
public import SymPlGH.Evaluation.Odd.Fine.CutUnitReading
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scales of the vacua and the block dimension at the cell are bounded by the number of colours (Lemma 15.17)

Lemma 15.17 (the code of the centre with the scales `d_B^(±1/2)`, the squared norm of its
unit being its dimension; the host at `e` is the cut opening of `C_0` over `eK⁺`), Lemma 15.16 (the vacuum `P₀` of
each fine strand, average on classes of size `s`; the units of the probes, of Gram `|S|` and `|T|`).

* `Fine.FineCodeData.s_le_card`, `Fine.fineProbeLabel_card_le`: the number `s` of atoms of the maximal code of a fine
  strand is at most the number of its labels (the unitary of its split model), which is at most `q`;
* `cellVacScale_le`, `cellVacSupport_le`, `cellVacSupport_pos`: at the cell, `0 < s ≤ q` for the two vacua and
  `0 < |S|, |T| ≤ q`;
* `cellHost_unit_gram`: **the unit of the twisted host at the cell has the Gram `|S| |T| / (s_t s_f)`**;
* `cellPos_ne_zero`, `cellHost_lact_pos_ne_zero`: **the position of the cell acts nonzero on the twisted host**
  (Lemma 15.17): `e u u† = (|S| |T| / (s_t s_f)) e ≠ 0`;
* `RNatCell.Centres.exists_lact_ne_zero`, `RNatCell.Centres.dB_mul_le`: for the components of the cell of a support
  pair, some component acts nonzero on the host, and **`d_B s_t s_f ≤ |S| |T|`** (`LiftCentres.dB_le`);
* `RNatCell.liftCentres_dB_mul_le`, `RNatCell.liftCentreScaleA_field_of_dB`, `RNatCell.liftCentreScaleB_field_of_dB`:
  the same bound for the components of any natural projection of the host (`LiftCentres`) on a component acting
  nonzero on the host, and **the scales `√d_B √s_t √s_f` and its inverse are values of nonzero elements of the field**
  when `d_B` is a square or twice a square; `RNatCell.host_lact_one_ne_zero`: the identity acts nonzero on the host.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number of atoms of the maximal code of a fine strand -/

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.TwoSorted

without_info_trees
variable {q : ℕ}

/-- **The labels of a fine strand are at most `q`**: they are the colours of `S` or of `T`. -/
theorem fineProbeLabel_card_le (S T : Finset (Fin q)) (i : Bool) : Fintype.card (FineProbeLabel S T i) ≤ q := by
  cases i
  · change Fintype.card S ≤ q
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ S).trans (Fintype.card_fin q).le
  · change Fintype.card T ≤ q
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (Fintype.card_fin q).le

namespace FineCodeData

without_info_trees
variable {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- **The number of atoms of the maximal code of a strand is at most the number of its labels** (Lemma 15.16): the
split model of the code is a unitary from the labels onto `Σ_a ℂ^(size a) ⊗ ℂ^(mult a)`, with one coordinate at least
for each atom. -/
theorem s_le_card (i : Bool) : d.s i ≤ Fintype.card (FineProbeLabel S T i) := by
  have hcard := SymPlGH.Algebra.SuperStar.card_eq_of_unitary (d.D i).unitary (d.D i).isometry (d.D i).coisometry
  rw [hcard]
  refine (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective
    (fun a => (⟨a, ⟨0, (d.D i).size_pos a⟩, ⟨0, (d.D i).multiplicity_pos a⟩⟩ :
      SymPlGH.SplitBlockCarrier (d.D i).size (d.D i).multiplicity)) ?_)
  intro a b h
  exact congrArg Sigma.fst h

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine

/-! ### The scales and the Gram of the unit of the host at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.HostL

without_info_trees
open scoped Notation.Pos

without_info_trees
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
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **The scale of the vacuum of each probe at the cell is at most `q`** (Lemma 15.16): the number of atoms of the
maximal code of the fine strand is at most its number of labels. -/
theorem cellVacScale_le (b : Bool) : cellVacScale M d b ≤ q := by
  cases b
  · exact (d.s_le_card false).trans (fineProbeLabel_card_le _ _ false)
  · exact (d.s_le_card true).trans (fineProbeLabel_card_le _ _ true)

/-- The supports of the two probes at the cell have at most `q` colours. -/
theorem cellVacSupport_le (b : Bool) : cellVacSupport M b ≤ q := by
  cases b
  · exact (Finset.card_le_univ _).trans (Fintype.card_fin q).le
  · exact (Finset.card_le_univ _).trans (Fintype.card_fin q).le

/-- The supports of the two probes at the cell are nonempty. -/
theorem cellVacSupport_pos (b : Bool) : 0 < cellVacSupport M b := by
  cases b
  · obtain ⟨⟨x, hx⟩⟩ := M.leftSide.nonemptyS
    exact Finset.card_pos.mpr ⟨x, hx⟩
  · obtain ⟨⟨x, hx⟩⟩ := M.rightSide.nonemptyS
    exact Finset.card_pos.mpr ⟨x, hx⟩

/-- The Gram of the unit of the twisted host at the cell, with the scales of the two vacua. -/
theorem cellHost_unit_gram₀ :
    (HostL).unit ≫ (AW).adjoint (HostL).unit =
      ((RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s) *
        (starRingEnd ℂ) (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s) *
        ((cellVacSupport M true : ℂ) * (cellVacSupport M false : ℂ))) • 𝟙 _ :=
  Detectors.Alpha.liftHost_unit_gram (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm
    (cellProbeUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellProbeUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false)

/-- The scalar of the Gram of the unit of the twisted host at the cell: `|k|² = 1 / (s_t s_f)`. -/
theorem cellHost_gramScalar :
    (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s) *
        (starRingEnd ℂ) (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s) *
        ((cellVacSupport M true : ℂ) * (cellVacSupport M false : ℂ)) =
      (((((cellVacScale M d true : ℕ) : ℝ))⁻¹ * (((cellVacScale M d false : ℕ) : ℝ))⁻¹ *
        (cellVacSupport M true : ℝ) * (cellVacSupport M false : ℝ) : ℝ) : ℂ) := by
  have hs : ∀ b, 0 ≤ (((cellVacScale M d b : ℕ) : ℝ))⁻¹ := fun b => by positivity
  have hsq : ∀ b, ((Real.sqrt (((cellVacScale M d b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (((cellVacScale M d b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((((cellVacScale M d b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) :=
    fun b => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs b)]
  rw [cellLastVacuum_s M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true,
    cellLastVacuum_s M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false]
  simp only [RangeClosure.k', map_mul, Complex.conj_ofReal]
  have e : (((Real.sqrt (((cellVacScale M d true : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (((cellVacScale M d false : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
      (((Real.sqrt (((cellVacScale M d true : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (((cellVacScale M d false : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) =
      (((((cellVacScale M d true : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((((cellVacScale M d false : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← hsq true, ← hsq false]
    ring
  rw [e]
  push_cast
  ring

/-- **The Gram of the unit of the twisted host at the cell** (Section 15): `|S| |T| / (s_t s_f)`, the
units of the two probes having the Grams `|S|`, `|T|` and the vacua the closure scales `1 / s`. -/
theorem cellHost_unit_gram :
    (HostL).unit ≫ (AW).adjoint (HostL).unit =
      (((((cellVacScale M d true : ℕ) : ℝ))⁻¹ * (((cellVacScale M d false : ℕ) : ℝ))⁻¹ *
        (cellVacSupport M true : ℝ) * (cellVacSupport M false : ℝ) : ℝ) : ℂ) • 𝟙 _ :=
  (cellHost_unit_gram₀ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
    symm).trans (congrArg (fun z : ℂ => z • 𝟙 _)
      (cellHost_gramScalar M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **The position of the cell is nonzero** over a corner of positive rank (Theorem 15.11, `pairPreAt_pos_ne_zero`). -/
theorem cellPos_ne_zero (hk : 0 < (cornerRefFrobenius hV).k) : (Pos) ≠ 0 := by
  intro h
  apply M.pairPreAt_pos_ne_zero O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hk
  have h1 : (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).hom =
      0 := by
    have := congrArg (fun g => g.hom.hom) h
    exact this
  rw [cellPosE_hom] at h1
  exact h1

/-- **The position of the cell acts nonzero on the twisted host** (Lemma 15.17: the host at `e` is the cut opening of
the vacuum): the unit of the host has the nonzero scalar Gram `|S| |T| / (s_t s_f)` and the position is nonzero. -/
theorem cellHost_lact_pos_ne_zero (hk : 0 < (cornerRefFrobenius hV).k) : lact (Pos) (HostL).obj ≠ 0 := by
  have hc : (((((cellVacScale M d true : ℕ) : ℝ))⁻¹ * (((cellVacScale M d false : ℕ) : ℝ))⁻¹ *
      (cellVacSupport M true : ℝ) * (cellVacSupport M false : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have h1 := cellVacScale_pos M d true
    have h2 := cellVacScale_pos M d false
    have h3 := cellVacSupport_pos M true
    have h4 := cellVacSupport_pos M false
    exact Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr h1))
      (inv_pos.mpr (Nat.cast_pos.mpr h2))) (Nat.cast_pos.mpr h3)) (Nat.cast_pos.mpr h4)).ne'
  exact Detectors.Alpha.lact_ne_zero_of_gram (HostL).unit hc
    (cellHost_unit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)
    (cellPos_ne_zero M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hk)

/-- **An endomorphism of the unit acts by zero on an object on which the identity acts by zero** (`lact_comp`). -/
theorem lact_eq_zero_of_lact_one {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] (o : 𝟙_ K ⟶ 𝟙_ K)
    {Z : K} (h : lact (𝟙 (𝟙_ K)) Z = 0) : lact o Z = 0 := by
  rw [← Category.comp_id o, ← lact_comp, h, Limits.comp_zero]

/-- **The identity acts nonzero on the twisted host** (for Lemma 15.17): the position of the cell does
(`cellHost_lact_pos_ne_zero`). -/
theorem cellHost_lact_one_ne_zero (hk : 0 < (cornerRefFrobenius hV).k) : lact (𝟙 _) (HostL).obj ≠ 0 := fun h =>
  cellHost_lact_pos_ne_zero M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    vacLaw symm hk (lact_eq_zero_of_lact_one _ h)

/-! ### Square roots and products of values of elements of the field -/

section FieldScales

without_info_trees
variable {K : Type} [Field K] (ce : K →+* ℂ)

/-- **The square root of a square or of twice a square is the value of an element of the field**, given the roots
`√m` for `m ≤ q` and `2 ≤ q` when twice a square occurs (Section 15). -/
theorem exists_sqrt_nat_of_roots {n q' : ℕ} (rts : ∀ m ≤ q', ∃ r : K, ce r = balancedCopyScale m)
    (h2 : ∀ k : ℕ, 0 < k → n = 2 * k ^ 2 → 2 ≤ q')
    (hn : (∃ s : ℕ, 0 < s ∧ n = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ n = 2 * k ^ 2) :
    ∃ t : K, ce t = ((Real.sqrt n : ℝ) : ℂ) := by
  rcases hn with ⟨s, -, hs⟩ | ⟨k, hk, hkd⟩
  · refine ⟨(s : K), ?_⟩
    rw [map_natCast, hs, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg s), Complex.ofReal_natCast]
  · obtain ⟨r, hr⟩ := rts 2 (h2 k hk hkd)
    refine ⟨r * (k : K), ?_⟩
    have hsq : Real.sqrt ((n : ℕ) : ℝ) = Real.sqrt 2 * k := by
      rw [hkd, show (((2 * k ^ 2 : ℕ) : ℝ)) = 2 * (k : ℝ) ^ 2 by push_cast; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg k)]
    rw [map_mul, map_natCast, hr, hsq]
    simp only [balancedCopyScale, Nat.cast_ofNat]
    push_cast
    ring

/-- **A product of values of elements of the field with a right inverse is the value of a nonzero element.** -/
theorem exists_ne_zero_of_mul_values {x y z w : ℂ} (hx : ∃ t : K, ce t = x) (hy : ∃ t : K, ce t = y)
    (hz : ∃ t : K, ce t = z) (hw : x * (y * z) * w = 1) : ∃ t : K, t ≠ 0 ∧ ce t = x * (y * z) := by
  obtain ⟨t₀, h₀⟩ := hx
  obtain ⟨t₁, h₁⟩ := hy
  obtain ⟨t₂, h₂⟩ := hz
  have hA : ce (t₀ * (t₁ * t₂)) = x * (y * z) := by rw [map_mul, map_mul, h₀, h₁, h₂]
  refine ⟨t₀ * (t₁ * t₂), fun h0 => ?_, hA⟩
  rw [← hA, h0, map_zero, zero_mul] at hw
  exact zero_ne_one hw

/-- **The inverse of the value of a nonzero element of the field is the value of a nonzero element.** -/
theorem exists_ne_zero_of_value_mul_eq_one {a b : ℂ} (ha : ∃ t : K, t ≠ 0 ∧ ce t = a) (hab : a * b = 1) :
    ∃ t : K, t ≠ 0 ∧ ce t = b := by
  obtain ⟨t, ht0, ht⟩ := ha
  refine ⟨t⁻¹, inv_ne_zero ht0, ?_⟩
  rw [map_inv₀, ht]
  exact (eq_inv_of_mul_eq_one_right hab).symm

end FieldScales

end SymPlGH.Evaluation.Odd.Record

/-! ### The components of the cell of a support pair -/

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes


without_info_trees
open scoped Notation.ExtX

without_info_trees
open scoped Notation.LiftsX

without_info_trees
open scoped Notation.URealX

without_info_trees
open scoped Notation.FixX

without_info_trees
open scoped Notation.HutX

without_info_trees
open scoped Notation.VacX

without_info_trees
open scoped Notation.HostX

without_info_trees
open scoped Notation.LCX_2

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (X : RNatCell S C finite)

/-- The corner of the whole reference has positive rank. -/
theorem cornerOne_k_pos : 0 < (cornerRefFrobenius (corner_one X.O.res)).k :=
  cornerRefFrobenius_k_pos X.O.res (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (CodeFamily.SlotResolution.pos _ X.O.res X.O.full)

/-- **Some component of the cell acts nonzero on the twisted host** (Lemmas 15.16 and 15.17): the position of the
cell acts nonzero (`cellHost_lact_pos_ne_zero`) and is covered by the components. -/
theorem Centres.exists_lact_ne_zero (Cn : X.Centres) : ∃ i, lact (Cn.o i) (HostX).obj ≠ 0 :=
  Detectors.Alpha.LiftCentres.exists_lact_ne_zero Cn
    (cellHost_lact_pos_ne_zero X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
      (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
      (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
      (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
      X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm X.cornerOne_k_pos)

/-- **The identity acts nonzero on the twisted host** (for Lemma 15.17): the position of the cell does
(`cellHost_lact_pos_ne_zero`). -/
theorem host_lact_one_ne_zero : lact (𝟙 _) (HostX).obj ≠ 0 :=
  cellHost_lact_one_ne_zero X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm X.cornerOne_k_pos

/-- **The block dimension of a component acting nonzero on the host is bounded by the supports and the scales**
(Lemma 15.17: the squared norm of the unit of the centre code is its
dimension): `d_B s_t s_f ≤ |S| |T|` (`LiftCentres.dB_le` with the
Gram `|S| |T| / (s_t s_f)` of the unit of the host). -/
theorem liftCentres_dB_mul_le {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0) :
    Cn.dB * cellVacScale X.M X.d true * cellVacScale X.M X.d false ≤
      cellVacSupport X.M true * cellVacSupport X.M false := by
  have ht := cellVacScale_pos X.M X.d true
  have hf := cellVacScale_pos X.M X.d false
  have hst := cellVacSupport_pos X.M true
  have hsf := cellVacSupport_pos X.M false
  have hc : (0 : ℝ) < (((cellVacScale X.M X.d true : ℕ) : ℝ))⁻¹ * (((cellVacScale X.M X.d false : ℕ) : ℝ))⁻¹ *
      (cellVacSupport X.M true : ℝ) * (cellVacSupport X.M false : ℝ) :=
    mul_pos (mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr ht)) (inv_pos.mpr (Nat.cast_pos.mpr hf)))
      (Nat.cast_pos.mpr hst)) (Nat.cast_pos.mpr hsf)
  have h := Detectors.Alpha.LiftCentres.dB_le Cn
    (Detectors.Alpha.AWords.rowState _ (fun Y => ReadWords.wordRows _ Y) _) hc
    (cellHost_unit_gram X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
      (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
      (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
      (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
      X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm) i hi
  have htR : (0 : ℝ) < (cellVacScale X.M X.d true : ℝ) := by exact_mod_cast ht
  have hfR : (0 : ℝ) < (cellVacScale X.M X.d false : ℝ) := by exact_mod_cast hf
  have key : (Cn.dB : ℝ) * (cellVacScale X.M X.d true : ℝ) * (cellVacScale X.M X.d false : ℝ) ≤
      (cellVacSupport X.M true : ℝ) * (cellVacSupport X.M false : ℝ) := by
    have e : (((cellVacScale X.M X.d true : ℕ) : ℝ))⁻¹ * (((cellVacScale X.M X.d false : ℕ) : ℝ))⁻¹ *
        (cellVacSupport X.M true : ℝ) * (cellVacSupport X.M false : ℝ) * ((cellVacScale X.M X.d true : ℝ) *
          (cellVacScale X.M X.d false : ℝ)) = (cellVacSupport X.M true : ℝ) * (cellVacSupport X.M false : ℝ) := by
      have h1 := htR.ne'
      have h2 := hfR.ne'
      field_simp
    calc (Cn.dB : ℝ) * (cellVacScale X.M X.d true : ℝ) * (cellVacScale X.M X.d false : ℝ)
        = (Cn.dB : ℝ) * ((cellVacScale X.M X.d true : ℝ) * (cellVacScale X.M X.d false : ℝ)) := by ring
      _ ≤ ((((cellVacScale X.M X.d true : ℕ) : ℝ))⁻¹ * (((cellVacScale X.M X.d false : ℕ) : ℝ))⁻¹ *
          (cellVacSupport X.M true : ℝ) * (cellVacSupport X.M false : ℝ)) *
            ((cellVacScale X.M X.d true : ℝ) * (cellVacScale X.M X.d false : ℝ)) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := e
  exact_mod_cast key

/-- **The queer case forces at least two colours** (Lemma 15.17 and Theorem 15.22): on a component acting nonzero on the
host, `d_B = 2 k²` gives `2 ≤ d_B ≤ d_B s_t s_f ≤ |S| |T| ≤ q²` (`liftCentres_dB_mul_le`). -/
theorem liftCentres_two_le_of_dB {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0) {k : ℕ}
    (hk : 0 < k) (h : Cn.dB = 2 * k ^ 2) : 2 ≤ q := by
  have hle := liftCentres_dB_mul_le X Cn i hi
  have ht := cellVacScale_pos X.M X.d true
  have hf := cellVacScale_pos X.M X.d false
  have h2 : 2 ≤ Cn.dB := by
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    omega
  have h3 : Cn.dB ≤ Cn.dB * cellVacScale X.M X.d true * cellVacScale X.M X.d false := by
    calc Cn.dB = Cn.dB * 1 * 1 := by ring
      _ ≤ Cn.dB * cellVacScale X.M X.d true * cellVacScale X.M X.d false :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hf
  have h4 : cellVacSupport X.M true * cellVacSupport X.M false ≤ q * q :=
    Nat.mul_le_mul (cellVacSupport_le X.M true) (cellVacSupport_le X.M false)
  by_contra hq
  have h5 : q * q ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
  have := le_trans h2 (le_trans h3 (le_trans hle (le_trans h4 h5)))
  omega

/-- **`√d_B` is the value of an element of the field of the presentation** (Section 15), on a component
acting nonzero on the host: `s` when `d_B = s²`, and `k √2` when `d_B = 2 k²`, `√2` being a conjugation root since
`2 ≤ q` (`liftCentres_two_le_of_dB`). -/
theorem liftCentres_exists_sqrt_dB {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0)
    (hdB : (∃ s : ℕ, 0 < s ∧ Cn.dB = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ Cn.dB = 2 * k ^ 2) :
    ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = ((Real.sqrt Cn.dB : ℝ) : ℂ) := by
  have h2 : ∀ k : ℕ, 0 < k → Cn.dB = 2 * k ^ 2 → 2 ≤ q := fun k hk h => liftCentres_two_le_of_dB X Cn i hi hk h
  exact exists_sqrt_nat_of_roots D.presentation.field.complexEmbedding X.roots h2 hdB

/-- **The square root of the scale of each vacuum is the value of an element of the field of the presentation**
(for Lemma 15.17): `k(1 / s) = √s` with `s ≤ q` (`cellVacScale_le`), a conjugation root. -/
theorem exists_kScale (b : Bool) : ∃ t : D.presentation.field.K,
    D.presentation.field.complexEmbedding t = RangeClosure.k ((VacX) b).s := by
  obtain ⟨t, ht⟩ := X.roots (cellVacScale X.M X.d b) (cellVacScale_le X.M X.d b)
  refine ⟨t, ?_⟩
  rw [ht, cellLastVacuum_s]
  simp only [RangeClosure.k, balancedCopyScale, Real.sqrt_inv, inv_inv]

/-- **The two scales of the code of the centre of components multiply to one**: `√d_B k_t k_f` and
`k'_t k'_f / √d_B`, with `k k' = 1` at each vacuum (`rangeClosure_k_mul_k'`). -/
theorem liftCentreScale_ab {e} (Cn : LCX e) :
    ((Real.sqrt Cn.dB : ℝ) : ℂ) * (RangeClosure.k ((VacX) true).s * RangeClosure.k ((VacX) false).s) *
      ((((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((VacX) true).s * RangeClosure.k' ((VacX) false).s)) =
      1 := by
  have ht : 0 < ((VacX) true).s := by
    change (0 : ℝ) < (((cellVacScale X.M X.d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos X.M X.d true))
  have hf : 0 < ((VacX) false).s := by
    change (0 : ℝ) < (((cellVacScale X.M X.d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos X.M X.d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  have h3 := VacuumPassage.sqrt_scale_ne Cn.dB Cn.dB_pos
  calc ((Real.sqrt Cn.dB : ℝ) : ℂ) * (RangeClosure.k ((VacX) true).s * RangeClosure.k ((VacX) false).s) *
        ((((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((VacX) true).s * RangeClosure.k' ((VacX) false).s))
      = (((Real.sqrt Cn.dB : ℝ) : ℂ) * (((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹) *
          ((RangeClosure.k ((VacX) true).s * RangeClosure.k' ((VacX) true).s) *
            (RangeClosure.k ((VacX) false).s * RangeClosure.k' ((VacX) false).s)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ h3, h1, h2, one_mul, one_mul]

/-- **The scale of the product of the code of the centre of components is the value of a nonzero element of the
field**, on a component acting nonzero on the host, given that `d_B` is a square or twice a square (Lemma 15.17):
`a = √d_B √s_t √s_f` (`liftCentres_exists_sqrt_dB`, `exists_kScale`), nonzero since `a b = 1`
(`liftCentreScale_ab`). -/
theorem liftCentreScaleA_field_of_dB {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0)
    (hdB : (∃ s : ℕ, 0 < s ∧ Cn.dB = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ Cn.dB = 2 * k ^ 2) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t =
      ((Real.sqrt Cn.dB : ℝ) : ℂ) * (RangeClosure.k ((VacX) true).s * RangeClosure.k ((VacX) false).s) :=
  exists_ne_zero_of_mul_values D.presentation.field.complexEmbedding (liftCentres_exists_sqrt_dB X Cn i hi hdB)
    (exists_kScale X true) (exists_kScale X false) (liftCentreScale_ab X Cn)

/-- **The scale of the unit of the code of the centre of components is the value of a nonzero element of the field**,
on a component acting nonzero on the host, given that `d_B` is a square or twice a square (Lemma 15.17): `b = a⁻¹`
(`liftCentreScale_ab`). -/
theorem liftCentreScaleB_field_of_dB {e} (Cn : LCX e) (i : Fin Cn.k) (hi : lact (Cn.o i) (HostX).obj ≠ 0)
    (hdB : (∃ s : ℕ, 0 < s ∧ Cn.dB = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ Cn.dB = 2 * k ^ 2) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t =
      (((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((VacX) true).s * RangeClosure.k' ((VacX) false).s) :=
  exists_ne_zero_of_value_mul_eq_one D.presentation.field.complexEmbedding (liftCentreScaleA_field_of_dB X Cn i hi hdB)
    (liftCentreScale_ab X Cn)

end SymPlGH.Evaluation.Odd.Record.RNatCell
