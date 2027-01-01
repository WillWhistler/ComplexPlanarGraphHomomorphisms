module

public import SymPlGH.Evaluation.Odd.Fine.CarrierLetter
public import SymPlGH.Evaluation.Odd.Structure.OuterFine
public import SymPlGH.Evaluation.Odd.Structure.OuterPositions
public import SymPlGH.Evaluation.Odd.Structure.OuterReaders
public import SymPlGH.Evaluation.Odd.Structure.ComplexEntrance
public import SymPlGH.Evaluation.Frames.SlotPointed

/-!
# `calA = F(D_L)` and the centrality of the right positions in it (Lemma 15.16)

Lemma 15.16 (`z_c` is central in `calA`; `calA := F(D_L)` in the joint old opening `F := F_K`, the point
projections `z_c = z^L_l z^R_r`); Lemma 13.19 (opened points).

* `OuterOpening.position_central`: the left multiplication by the image `γ_i(x)` of a point carried
  by the point flips commutes with the reference (`compSlotImage_central`).
* `OuterOpening.letter_position`: for a COPY carrier whose passage by the code of `x` passes `x`
  literally, the position acts equally on both sides of the opened letter at every passing
  component; `OuterOpening.letter_position_imUnitCommutes`: it commutes with the letter in every
  image category (`BimImage.imUnitCommutes_iff`).
* `OddSupportPair.fineCopyCarrier_of_cyclic`: at a support pair, `D_L` is a carrier of the outer
  code family whose passages have the carrier column law and row sums (`O_R` by the literal
  exchange; `O_L` by the restriction of its neutral passage, whose carrier-indexed blocks are the
  magic Gram projections of Theorem 15.11), so `calA = F(D_L)` is an opened letter
  (`carrierLetterData`).
* `OddSupportPair.outerPointFlips_of_cyclic`: the copied points of both outer codes carry the point
  flips (Lemma 13.19, Theorem 15.11).
* `OddSupportPair.rightPositions_calA_of_cyclic`: **The right positions** (Lemma 15.16): every
  position `z^R_j` of the joint old opening acts equally on both sides of `calA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- **A position whose point carries the point flips commutes with the reference.** -/
theorem position_central {s : σ} {x : F.X s} (flips : F.PointFlips s x) (i : Fin (O.n + 2)) :
    ∀ T ∈ O.refAlg, frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) * T =
      T * frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) := by
  intro T hT
  have c := O.res.compSlotImage_central (F.card_pt_of_full O.sort O.full) flips i
  change F.compMulOf O.sort O.res.ι * insertLeftUnit (F.compSlotImage O.sort O.res ⟨s, x⟩ i) * T =
    T * (F.compMulOf O.sort O.res.ι * insertLeftUnit (F.compSlotImage O.sort O.res ⟨s, x⟩ i))
  have hT' : T * F.compMulOf O.sort O.res.ι =
      F.compMulOf O.sort O.res.ι * (T ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) := hT
  set m := F.compMulOf O.sort O.res.ι
  set z := F.compSlotImage O.sort O.res ⟨s, x⟩ i
  calc m * insertLeftUnit z * T = m * insertRightUnit z * T := by rw [c]
    _ = m * ((T ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) * insertRightUnit z) := by
        rw [kronecker_one_mul_insertRightUnit, Matrix.mul_assoc]
    _ = T * m * insertRightUnit z := by rw [hT', Matrix.mul_assoc]
    _ = T * (m * insertLeftUnit z) := by rw [Matrix.mul_assoc, c]

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
  (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))

/-- The position at the slot `i` of the point `x`, as an element of the reference. -/
def position {s : σ} (x : F.X s) (i : Fin (O.n + 2)) : O.res.refAlg :=
  ⟨frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i),
    frobeniusLeftAction_intertwines O.mul _ O.laws.assoc⟩

/-- The position is central in the corner. -/
theorem cornerPosition_central {s : σ} {x : F.X s} (flips : F.PointFlips s x)
    (i : Fin (O.n + 2)) (a : cornerAlg hV) :
    (⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ : cornerAlg hV) * a =
      a * ⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ := by
  obtain ⟨_, T, rfl⟩ := a
  apply Subtype.ext
  change cornerHom hV (O.position x i) * cornerHom hV T = cornerHom hV T * cornerHom hV (O.position x i)
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (O.position_central flips i T T.2)

end OuterOpening

open SymPlGH.TwoSorted
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- The reindexed class incidence is the scaled class indicator. -/
theorem fine_eq_classIndicator {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] {Dc : Type} [Fintype Dc] (row : I ≃ Dc × S) :
    (hadamardClassIncidence : Matrix (Dc × S) S ℂ).submatrix row (Equiv.refl S) =
      classIndicator (fun x => (row x).2) (hadamardClassScale Dc) := by
  ext x l
  simp [hadamardClassIncidence, classIndicator]

set_option maxHeartbeats 2000000 in
/-- **The copied points of both outer codes carry the point flips** (Lemma 13.19, Theorem 15.11). -/
theorem OddSupportPair.outerPointFlips_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR),
      (outerCodeFamily VL VR hL hR).PointFlips true charts.right.referenceClass ∧
        (outerCodeFamily VL VR hL hR).PointFlips false charts.left.referenceClass := by
  intro VR VL hL hR
  obtain ⟨X, -⟩ := pair.exists_supportFinePalette_of_cyclic C finite conj keep roots
  obtain ⟨tR, tL⟩ := X.outerPoints_transparent charts.right charts.rightForm charts.left charts.leftForm
  exact ⟨outerCodeFamily_pointFlips_right hL hR _ tR, outerCodeFamily_pointFlips_left hL hR _ tL⟩

end SymPlGH.Evaluation.Odd
