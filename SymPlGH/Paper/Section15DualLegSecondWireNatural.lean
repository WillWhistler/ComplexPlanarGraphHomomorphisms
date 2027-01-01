module

public import SymPlGH.Paper.Section15DualLegCornerNatural
public import SymPlGH.Paper.Section15DualLegBundleNatural
public import SymPlGH.Paper.Section15SecondWireActString

/-!
# Lemma 15.17(a), `J′`: the insertion at the place and the action of the bundle of `J′` are natural

The left action `l(p_c)` of the place on the lift of a bundle is natural for the coarse codes (`bundleLeft_hom`): on
`H ⊗ (W ⊗ M)` it is `r`-free, `l(p_c) ⊗ 1 ⊗ 1`, and the place passes the codes literally. With the naturality of the
corner map (`cornerW_code`) this gives the naturality of the insertion `placeCutV = W (p_c ⊗ ·) = l(p_c) w` of the
object of `J′` into its lift at the place, for the map `W` of rule (L3) (`placeCutV_secondWire_code`).

The action `υ′` of the bundle of `J′` on `V Vᵛ` is the action read on the realisation through the string map `f′`
(`secondActString`); it commutes with the passages of every bundle (`secondWireAction_natural`), by
`bundleAct_natural_of_string` at `T₀ = V Vᵛ`.

Paper: Lemma 15.17(a); Lemma 15.43, (L3), (L5); Lemmas 15.56, 15.57, 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Swap

variable {Hh Sw Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Sw] [DecidableEq Sw] [Fintype Mm] [DecidableEq Mm]

/-- The exchange of `H` and the string carries a map of the first factor to the middle one. -/
theorem besideSwap_conj_left (R : Matrix Hh Hh ℂ) :
    (besideSwap (Hh := Hh) (Sw := Sw) (Mm := Mm))ᴴ * (R ⊗ₖ ((1 : Matrix Sw Sw ℂ) ⊗ₖ (1 : Matrix Mm Mm ℂ))) *
        besideSwap (Hh := Hh) (Sw := Sw) (Mm := Mm) =
      (1 : Matrix Sw Sw ℂ) ⊗ₖ (R ⊗ₖ (1 : Matrix Mm Mm ℂ)) := by
  ext ⟨w, h, m⟩ ⟨w', h', m'⟩
  simp only [besideSwap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, star_ite, star_one, star_zero, ite_and, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h1 : w = w' <;> by_cases h2 : m = m' <;> simp [h1, h2, eq_comm]

end Swap

section Left

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]

include hpc in
/-- **The left action of the place on `𝒩 ⊗ Vᵛ` is natural for the coarse codes.** -/
theorem legLeft_code (c : Bool) :
    CommutesPass ((legHCarrier M bundleSort).pass c) ((legHCarrier M bundleSort).pass c)
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) := by
  have k := adjLeft_longStrPass (shoreKindCharts M) bundleSort ![c] [false] pc
    (transparent_of_passesTail (shoreFamily M) bundleSort ![c] pc (passesTail_place M bundleSort ![c] hpc))
  rw [longStrPass_one] at k
  exact commutesPass_of_reindexLabel _ k

/-- **The left action of the bundle is the left action on the leg `H`, compressed by `i`.** -/
theorem bundle_bimL_eq (η : G → ℂ) :
    B.base.Λ.bim.l η = B.iᴴ * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Gm Gm ℂ))) * B.i := rfl

/-- **The left action of the bundle is the left action on `H ⊗ (W ⊗ M)`, compressed by `J`.** -/
theorem bundle_bimL_eq_embed (η : G → ℂ) :
    B.base.Λ.bim.l η = (coarseEmbed M d bundleSort B.X.word B.X.incl B.i)ᴴ *
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
        ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
      coarseEmbed M d bundleSort B.X.word B.X.incl B.i := by
  rw [bundle_bimL_eq]
  unfold coarseEmbed
  have e1 := besideSwap_conj_left (Sw := stringWire d B.X.word) (Mm := Gm)
    (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η)
  symm
  calc _ = B.iᴴ * (B.X.incl ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ))ᴴ *
        ((besideSwap (Hh := Gh) (Sw := stringWire d B.X.word) (Mm := Gm))ᴴ *
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
            ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
          besideSwap (Hh := Gh) (Sw := stringWire d B.X.word) (Mm := Gm)) *
        ((B.X.incl ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) * B.i) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = B.iᴴ * ((B.X.inclᴴ ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) *
          ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ
            (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
          (B.X.incl ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ))) * B.i := by
        rw [e1, conjTranspose_kronecker, conjTranspose_one]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, B.X.iso,
          Matrix.mul_one]

include hpc in
/-- **The left action of the place on a bundle is a map of carriers** for the coarse codes. -/
theorem bundleLeft_hom :
    CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (bundleCodeCarrier M xfer roots conj keep positive d B) (B.base.Λ.bim.l pc) := by
  rw [bundle_bimL_eq_embed]
  have hJ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (coarseAmb M d bundleSort B.X.word) (coarseEmbed M d bundleSort B.X.word B.X.incl B.i) := by
    unfold bundleCodeCarrier liftCarrier bundleCarrierOf bundleCarrier
    exact carrierCompress_hom _ _ _ _
  have hL : CodeFamily.Carrier.Hom (legHCarrier M bundleSort) (legHCarrier M bundleSort)
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) := fun s a b =>
    (commutesPass_iff_block _ _ _).1 (legLeft_code M (hpc := hpc) s) a b
  have hA := hL.kron ((CodeFamily.Carrier.Hom.id (wordCarrier M d B.X.word)).kron
    (CodeFamily.Carrier.Hom.id (legMCarrier M bundleSort)))
  have k := (hJ.comp hA).comp hJ.adjoint
  simpa only [Matrix.mul_assoc] using k

end Left

section SecondWire

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc false

/-- **The corner map of the bundle of `J′` is natural for the coarse codes.** -/
theorem secondWireCorner_code (c : Bool) :
    CommutesPass (objCodePass M xfer roots conj keep positive d (BJ) c)
      ((bundleCodeCarrier M xfer roots conj keep positive d (BJ)).pass c)
      (cornerW (BJ).base (secondWireCapConst M hpc) (secondWireCutPass M xfer roots conj keep positive d hpc [false])) :=
  cornerW_code M xfer roots conj keep positive d (BJ) (secondWireCapConst M hpc) (hpc := hpc) c _
    (cutCompAt_code M xfer roots conj keep positive d (BJ) c [false])

/-- **The insertion of the object of `J′` into its lift at the place is natural for the coarse codes**
(Lemma 15.17(a), `J′`): `placeCutV = W (p_c ⊗ ·)` for the map `W` of rule (L3). -/
theorem placeCutV_secondWire_code (c : Bool) :
    CommutesPass (objCodePass M xfer roots conj keep positive d (BJ) c)
      ((bundleCodeCarrier M xfer roots conj keep positive d (BJ)).pass c)
      (placeCutV (BJ).base (secondWireW M xfer roots conj keep positive d hpc)) := by
  unfold placeCutV secondWireW
  rw [placeIso_place]
  have hl : CommutesPass ((bundleCodeCarrier M xfer roots conj keep positive d (BJ)).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d (BJ)).pass c) ((BJ).base.Λ.bim.l pc) :=
    (commutesPass_iff_block _ _ _).2 (bundleLeft_hom M xfer roots conj keep positive d (BJ) (hpc := hpc) c)
  exact ((secondWireCorner_code M xfer roots conj keep positive d hpc c).passComp hl).passComp hl

include lxfer in
set_option maxHeartbeats 1600000 in
/-- **The action of the mirror bundle of the pairs on `V Vᵛ` commutes with the passages of every bundle** (Lemma 15.17(a), `J′`;
Lemma 15.68): the action is read on the realisation of the bundle through the string map `f′ = secondActString`,
whose adjoint, read at the second numbers, satisfies the anchor rule and respects the right action. -/
theorem secondWireAction_natural
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    (hB3 : ∀ (o i : strType q [true, false]) (l : (BJ).L),
      secondWireAction M xfer roots conj keep positive d hpc o (l, i) =
        ∑ g, (secondActString M xfer roots conj keep positive d hpc *
          strConcat (shoreKindCharts M) bundleSort (realPow (wordLen (BJ).X.word)) [true, false] *
          (bundleReal M xfer roots conj keep positive d hpc (BJ).X (BJ).i (BJ).hi (BJ).hii ⊗ₖ
            unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i))
    (hanch : anchorRule B.first [true, false] (realPow (wordLen (BJ).X.word) ++ [true, false])
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen (BJ).X.word) ++ [true, false]))
        ((shoreKindCharts M).strCarrier [true, false]) (secondActString M xfer roots conj keep positive d hpc))ᴴ)
    (hfr : ∀ η, (secondNumbersMap bundleSort
        ((shoreKindCharts M).strCarrier (realPow (wordLen (BJ).X.word) ++ [true, false]))
        ((shoreKindCharts M).strCarrier [true, false]) (secondActString M xfer roots conj keep positive d hpc))ᴴ *
          adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [true, false]) η =
        adjRight (shoreFamily M) bundleSort4
            ((shoreKindCharts M).strCarrier (realPow (wordLen (BJ).X.word) ++ [true, false])) η *
          (secondNumbersMap bundleSort
            ((shoreKindCharts M).strCarrier (realPow (wordLen (BJ).X.word) ++ [true, false]))
            ((shoreKindCharts M).strCarrier [true, false]) (secondActString M xfer roots conj keep positive d hpc))ᴴ) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [true, false])
      (bundleCross M xfer roots conj keep positive d B (BJ))
      (placeSlice (secondWireAction M xfer roots conj keep positive d hpc)) :=
  bundleAct_natural_of_string M xfer roots conj keep positive d hpc lxfer B (BJ) [true, false] _ _ hB3 hanch hfr

end SecondWire

end SymPlGH.Paper.Section15Steps
