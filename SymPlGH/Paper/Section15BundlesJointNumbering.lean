module

public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedReaders
public import SymPlGH.Paper.Section15BundlesProductsRealisable
public import SymPlGH.Paper.Section15BundlesRealizedPlaces
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Paper.Section15StepsNumberingsLemma

/-!
# Section 15.11, Lemma 15.67 ((5c) The bundles, and one numbering)

For every family `W` of bundles with products and units (`BundleWithProduct`):

* `isPlace_bundleSort`: the place of `𝒪 = 𝒞_L ⊗ 𝒞_R`, at the reference classes;
* `bundles_joint_numbering`: one numbering of the joint family of the coarse label wires and the bundles is adjoined to
  every string of legs: coordinates of the code diagrams and a resolution of the regular frame, the algebra `𝒩` of
  numberings, whose passage through every string of legs is unitary and natural for the product and the unit of `𝒩`
  and for the slot permutations;
* `jointPlaces_statement`, `bundles_joint_places`: with the numbering of the whole family adjoined, the part of a bundle
  at a place is the lift there of its object;
* `bundles_one_numbering`: **Lemma 15.67**, the clauses on the bundles, their passages, the numbering and the places.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **The place of `𝒪`**: the place projection at the reference classes, at the one number of each kind. -/
theorem isPlace_bundleSort :
    IsPlace M bundleSort (place (shoreFamily M) bundleSort 0 1 S.charts.left.referenceClass
      S.charts.right.referenceClass) :=
  ⟨0, 1, rfl, rfl, _, _, HEq.rfl, HEq.rfl, rfl⟩

/-- **One numbering of the joint family is adjoined to every string of legs** (Lemma 15.67, with Lemma 13.19):
coordinates of the code diagrams of the joint family and a resolution of its regular frame, whose passage through every
string of legs is unitary and natural for the product and the unit of the algebra of numberings and for the slot
permutations. -/
theorem bundles_joint_numbering (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    ∃ (Cs : (jointFamily lxfer W).Coords) (k : ℕ) (R : Cs.FrameResolution k),
      SpecialDaggerFrobeniusMatrix (Cs.compMul R.ι) (Cs.compUnit R.ι) 1 ∧
      SupportedUnitalProduct 1 (Cs.compMul R.ι) (Cs.compUnit R.ι) ∧
      ∀ T : List Bool,
        ((R.carrierPass (jointLegCarrier lxfer W T))ᴴ * R.carrierPass (jointLegCarrier lxfer W T) = 1 ∧
          R.carrierPass (jointLegCarrier lxfer W T) * (R.carrierPass (jointLegCarrier lxfer W T))ᴴ = 1) ∧
        MatrixPassNatural (successiveCablePassage (R.carrierPass (jointLegCarrier lxfer W T))
          (R.carrierPass (jointLegCarrier lxfer W T))) (R.carrierPass (jointLegCarrier lxfer W T)) (Cs.compMul R.ι) ∧
        MatrixPassNatural (unitCarrierPassage (H := strType q T)) (R.carrierPass (jointLegCarrier lxfer W T))
          (Cs.compUnit R.ι) ∧
        ∀ g : Cs.SlotPerm, MatrixPassNatural (R.carrierPass (jointLegCarrier lxfer W T))
          (R.carrierPass (jointLegCarrier lxfer W T)) (R.α g) := by
  obtain ⟨Cs⟩ := (jointFamily lxfer W).nonempty_coords
  obtain ⟨k, ⟨R⟩⟩ := Cs.exists_frameResolution
  exact ⟨Cs, k, R, R.frobenius, R.supported, fun T => ⟨R.carrierPass_unitary _, R.carrierPass_natural_mul _,
    R.carrierPass_natural_unit _, fun g => R.carrierPass_natural_α _ g⟩⟩

/-- **The statement of the places** (Lemma 15.67): with the numbering of the whole family adjoined, the algebra of
numberings of the coarse classes (an opening `O` on the full frame) sits in the algebra `𝒩` of numberings of the family
by a chain `K` (multiplicative, unital, compatible with the point adjoints, `K^* K` a nonzero multiple of `1`), through
which the passage of `𝒩` through every string of legs restricts to that of the coarse numbering; and for every bundle,
the part `Θ_c` at each place `c` of the coarse numbering is the restriction of the lift at `c` (`J_c`, Lemma 15.60),
and its realization `Θ'_c` in `𝒩` is an orthogonal projection of left modules, orthogonal to the others, with the sum
`1`, into which `(K ⊗ 1) J_c` embeds the restriction of the lift isometrically up to the factor of the chain, its image
generating `Θ'_c (𝒩 ⊗ X̲)` as a left module: the part of the bundle at a place is the lift there of its object. -/
def jointPlaces_statement (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (Cs : (jointFamily lxfer W).Coords) {k : ℕ} (R : Cs.FrameResolution k) :
    Prop :=
    ∃ (O : OuterOpening (shoreFamily M)) (Dc : RefChain O.res (Cs.compMul R.ι) (Cs.compUnit R.ι)),
      (∀ T : List Bool, R.carrierPass (jointLegCarrier lxfer W T) * (Dc.K ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Dc.K) *
          (shoreFamily M).compPass ((shoreKindCharts M).strCarrier T) O.sort O.res.ι) ∧
      ∀ j, ∃ Wf : ∀ (l r : Fin (O.n + 2)) (hl : O.sort l = false) (hr : O.sort r = true),
          NumberedPart (L := (W j).B.L) (partBim M xfer roots conj keep positive d (W j).B) l r hl hr,
        (∀ l r hl hr, ((Wf l r hl hr).J O.res)ᴴ * (Wf l r hl hr).J O.res = (Wf l r hl hr).bim.l (numUnit O.res) ∧
          (Wf l r hl hr).J O.res * ((Wf l r hl hr).J O.res)ᴴ =
            numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) ∧
        (∀ l r, Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) *
            Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) =
            Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) ∧
          (Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r))ᴴ =
            Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) ∧
          LeftLin (Cs.compMul R.ι) (Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r)) ∧
          Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) *
              (Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) =
            (Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) *
              numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) ∧
        (∀ l r l' r', (l, r) ≠ (l', r') →
          Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) *
            Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l' r') = 0) ∧
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) = 1) ∧
        ∀ l r hl hr,
          Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) *
              ((Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) * (Wf l r hl hr).J O.res) =
            (Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) * (Wf l r hl hr).J O.res ∧
          ((Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) * (Wf l r hl hr).J O.res)ᴴ *
              ((Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) * (Wf l r hl hr).J O.res) =
            Dc.c • (Wf l r hl hr).bim.l (numUnit O.res) ∧
          ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (H : Matrix (Fin k × Z) (Fin k × (W j).B.L) ℂ),
            LeftLin (Cs.compMul R.ι) H → H * ((Dc.K ⊗ₖ (1 : Matrix (W j).B.L (W j).B.L ℂ)) * (Wf l r hl hr).J O.res) = 0 →
            H * Dc.realizeMat (numTheta O.res (partBim M xfer roots conj keep positive d (W j).B) l r) = 0

/-- **The part of a bundle at a place, with the numbering of the whole family adjoined, is the lift there of its
object** (Lemma 15.67), at every coordinates and every resolution of the regular frame of the family. -/
theorem bundles_joint_places (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (Cs : (jointFamily lxfer W).Coords) {k : ℕ} (R : Cs.FrameResolution k) :
    jointPlaces_statement M lxfer W Cs R := by
  obtain ⟨l0, r0, hl0, hr0, a0, b0, -, -, -⟩ := id hpc
  haveI : Nonempty ((shoreFamily M).X false) := ⟨cast (congrArg (shoreFamily M).X hl0) a0⟩
  haveI : Nonempty ((shoreFamily M).X true) := ⟨cast (congrArg (shoreFamily M).X hr0) b0⟩
  obtain ⟨O⟩ : Nonempty (SymPlGH.Evaluation.Odd.OuterOpening (shoreFamily M)) := by
    -- the full frame on two sorts: `|X_false|` slots of sort `false`, then `|X_true|` of sort `true`
    have hcount : ∀ (a b : ℕ) (c : Bool),
        SymPlGH.Evaluation.Frames.slotCount (fun i : Fin (a + b) => decide (a ≤ i.val)) c = if c then b else a := by
      intro a b c
      unfold SymPlGH.Evaluation.Frames.slotCount
      cases c
      · have : (Finset.univ.filter fun i : Fin (a + b) => decide (a ≤ i.val) = false) =
            Finset.univ.filter fun i => i.val < a := by
          ext i
          simp
        rw [this, Fin.card_filter_val_lt]
        simp
      · have : (Finset.univ.filter fun i : Fin (a + b) => decide (a ≤ i.val) = true) =
            Finset.univ.filter fun i => a ≤ i.val := by
          ext i
          simp
        rw [this]
        have h := Fin.card_filter_val_lt (n := a + b) (m := a)
        have total := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (a + b)))) (fun i : Fin _ => i.val < a)
        simp only [not_lt, Finset.card_univ, Fintype.card_fin] at total h
        simp only [ite_true]
        omega
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card ((shoreFamily M).X false) + Fintype.card ((shoreFamily M).X true) = n + 2 :=
      ⟨Fintype.card ((shoreFamily M).X false) + Fintype.card ((shoreFamily M).X true) - 2, by
        have := Fintype.card_pos (α := (shoreFamily M).X false)
        have := Fintype.card_pos (α := (shoreFamily M).X true)
        omega⟩
    let srt : Fin (n + 2) → Bool := fun i => decide (Fintype.card ((shoreFamily M).X false) ≤ i.val)
    have full : ∀ b, (shoreFamily M).slotCount srt b = Fintype.card ((shoreFamily M).X b) := by
      intro b
      rw [CodeFamily.slotCount]
      have e := hcount (Fintype.card ((shoreFamily M).X false)) (Fintype.card ((shoreFamily M).X true)) b
      rw [hn] at e
      rw [e]
      cases b <;> rfl
    obtain ⟨k, ⟨res⟩⟩ := (shoreFamily M).slotResolution_exists srt full
    exact ⟨⟨n, _, full, k, res⟩⟩
  have full := (shoreFamily M).card_pt_of_full O.sort O.full
  have hM := shoreFamily_mixedLiteral M
  let Dc := Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R
  refine ⟨O, Dc, fun T => Codes.FrameChain.frameChainOf_pass (shoreFamily M) (bundleFamily lxfer W)
    (bundleMixed lxfer W) Cs O R ((shoreKindCharts M).strCarrier T) (jointLegCarrier lxfer W T) (fun _ => rfl),
    fun j => ?_⟩
  obtain ⟨-, -, -, -, -, Wf, hJ, -⟩ := numberings_bundle_sum M xfer roots conj keep positive d (W j).B O.sort O.res full
  obtain ⟨h1, h2, h3⟩ := realizedTheta_facts O.res (partBim M xfer roots conj keep positive d (W j).B) Dc hM full
  exact ⟨Wf, fun l r hl hr => ⟨(hJ l r hl hr).1, (hJ l r hl hr).2.1⟩, h1, h2, h3,
    fun l r hl hr => realizedPart_of_lift O.res (partBim M xfer roots conj keep positive d (W j).B) Dc (Wf l r hl hr)⟩

/-- **Lemma 15.67 ((5c) The bundles, and one numbering), clauses on the bundles and the numbering**, for every family
`W` of bundles with products and units. The bundles are ordinary wires (Lemma 15.57) whose bundled products and units
are special dagger Frobenius algebras on the whole bundles and are realisable (up to a nonzero factor, the product
and the unit being nonzero multiples of maps of `𝔉₀`); they pass one another by realisable unitaries, are passed by the
coarse label wires by realisable unitaries, and pass every string of legs by realisable unitaries made letter by
letter (Lemmas 15.57, 15.58); with the coarse label wires they form one family of codes (`jointFamily`), whose
codes are the coarse codes and the bundles, whose crossings are these passages, and of which every string of legs is a
carrier (`jointLegCarrier`); and one numbering of the whole family is adjoined to every string of legs: coordinates of
the code diagrams and a resolution of the regular frame (the algebra `𝒩` of numberings, a special dagger Frobenius
algebra), whose passage through every string of legs is unitary, natural for the product and the unit of `𝒩` and for
the slot permutations (Lemma 13.19); and with it the part of a bundle at a place is the lift there of its
object (`jointPlaces_statement`). -/
theorem bundles_one_numbering (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    -- the bundles with their realisable products and units
    (∀ j, SpecialDaggerFrobeniusMatrix (bundleProductMap M xfer roots conj keep positive d hpc (W j).B (W j).U (W j).ml)
        (bundleUnitVec M xfer roots conj keep positive d hpc (W j).B (W j).fl) 1 ∧
      SupportedUnitalProduct 1 (bundleProductMap M xfer roots conj keep positive d hpc (W j).B (W j).U (W j).ml)
        (bundleUnitVec M xfer roots conj keep positive d hpc (W j).B (W j).fl) ∧
      (∃ z : ℂ, z ≠ 0 ∧
        (((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString
          (realPow (wordLen (W j).B.X.word)))).tensor (((shoreKindCharts M).listChart bundleSort).tensor
            ((shoreKindCharts M).legString (realPow (wordLen (W j).B.X.word)))))).Realisable
          (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString
            (realPow (wordLen (W j).B.X.word))))
          (z • (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii *
            bundleProductMap M xfer roots conj keep positive d hpc (W j).B (W j).U (W j).ml *
            (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii ⊗ₖ
              bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii)ᴴ))) ∧
      (∃ z : ℂ, z ≠ 0 ∧ (shoreKindCharts M).Realisable bundleSort [] (realPow (wordLen (W j).B.X.word))
        (z • (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii *
          ((W j).fl * unitBundleLift M xfer roots conj keep positive d hpc) * (realUnitPow M bundleSort pc 0)ᴴ)))) ∧
    -- the passages of the bundles through one another, through the strings of legs, and of the coarse label wires
    (∀ j j', ((bundleCross M xfer roots conj keep positive d (W j).B (W j').B)ᴴ *
          bundleCross M xfer roots conj keep positive d (W j).B (W j').B = 1 ∧
        bundleCross M xfer roots conj keep positive d (W j).B (W j').B *
          (bundleCross M xfer roots conj keep positive d (W j).B (W j').B)ᴴ = 1) ∧
      (WordChart.tensor (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString
          (realPow (wordLen (W j).B.X.word)))) (((shoreKindCharts M).listChart bundleSort).tensor
          ((shoreKindCharts M).legString (realPow (wordLen (W j').B.X.word))))).Realisable
        (WordChart.tensor (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString
          (realPow (wordLen (W j').B.X.word)))) (((shoreKindCharts M).listChart bundleSort).tensor
          ((shoreKindCharts M).legString (realPow (wordLen (W j).B.X.word)))))
        ((((placeScale pair (W j).B.X.word * placeScale pair (W j').B.X.word : ℝ) : ℂ)⁻¹) •
          ((bundleReal M xfer roots conj keep positive d hpc (W j').B.X (W j').B.i (W j').B.hi (W j').B.hii ⊗ₖ
              bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii) *
            bundleCross M xfer roots conj keep positive d (W j).B (W j').B *
            (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii ⊗ₖ
              bundleReal M xfer roots conj keep positive d hpc (W j').B.X (W j').B.i (W j').B.hi (W j').B.hii)ᴴ))) ∧
    (∀ j, Corner.bundle_strings_statement M xfer roots conj keep positive d hpc (W j).B.base) ∧
    (∀ j (b : Bool),
      (((shoreKindCharts M).listChart ![b]).tensor (((shoreKindCharts M).listChart bundleSort).tensor
          ((shoreKindCharts M).legString (realPow (wordLen (W j).B.X.word))))).Realisable
        ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString
          (realPow (wordLen (W j).B.X.word)))).tensor ((shoreKindCharts M).listChart ![b]))
        (((bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
          bundleTau M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i b *
          ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
            (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii)ᴴ))) ∧
    -- the family of codes and its carriers
    (∀ j, (jointFamily lxfer W).code (Sum.inr j) = (W j).code) ∧
    (∀ b, (jointFamily lxfer W).code (Sum.inl b) = FrobCode.copy ((shoreFamily M).X b)) ∧
    -- one numbering of the whole family, adjoined to every string of legs
    ∃ (Cs : (jointFamily lxfer W).Coords) (k : ℕ) (R : Cs.FrameResolution k),
      (SpecialDaggerFrobeniusMatrix (Cs.compMul R.ι) (Cs.compUnit R.ι) 1 ∧
      SupportedUnitalProduct 1 (Cs.compMul R.ι) (Cs.compUnit R.ι) ∧
      ∀ T : List Bool,
        ((R.carrierPass (jointLegCarrier lxfer W T))ᴴ * R.carrierPass (jointLegCarrier lxfer W T) = 1 ∧
          R.carrierPass (jointLegCarrier lxfer W T) * (R.carrierPass (jointLegCarrier lxfer W T))ᴴ = 1) ∧
        MatrixPassNatural (successiveCablePassage (R.carrierPass (jointLegCarrier lxfer W T))
          (R.carrierPass (jointLegCarrier lxfer W T))) (R.carrierPass (jointLegCarrier lxfer W T)) (Cs.compMul R.ι) ∧
        MatrixPassNatural (unitCarrierPassage (H := strType q T)) (R.carrierPass (jointLegCarrier lxfer W T))
          (Cs.compUnit R.ι) ∧
        (∀ g : Cs.SlotPerm, MatrixPassNatural (R.carrierPass (jointLegCarrier lxfer W T))
          (R.carrierPass (jointLegCarrier lxfer W T)) (R.α g))) ∧
      -- the part of a bundle at a place is the lift there of its object
      jointPlaces_statement M lxfer W Cs R := by
  obtain ⟨Cs, k, R, hR1, hR2, hR3⟩ := bundles_joint_numbering M lxfer W
  refine ⟨fun j => ⟨(W j).frob, (W j).supp, ?_, ?_⟩, fun j j' => ?_, fun j => ?_, fun j b => ?_, fun j => rfl,
    fun b => rfl, Cs, k, R, ⟨hR1, hR2, hR3⟩, bundles_joint_places M lxfer W Cs R⟩
  · obtain ⟨c, hc, hcm⟩ := (W j).hm
    have h := bundleProduct_realisableC M xfer roots conj keep positive d hpc (W j).B (W j).hU hcm (c • (W j).ml)
      ((W j).hml.smul' M c)
    refine ⟨c, hc, h.of_eq ?_⟩
    simp only [bundleProductMap, Matrix.smul_mul, Matrix.mul_smul]
  · obtain ⟨c, hc, hcu⟩ := (W j).hu
    have h := bundleUnit_realisable M xfer roots conj keep positive d hpc lxfer (W j).B hcu (c • (W j).fl)
      ((W j).hfl.smul' M c)
    refine ⟨c, hc, h.of_eq ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    try rfl
  · exact Corner.bundleCross_realisable M xfer roots conj keep positive d (W j).B (W j').B lxfer
  · exact (bundle_wire_coarse M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi (W j).B.hii).1
  · exact ((bundle_wire_coarse M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi
      (W j).B.hii).2.1 b).2.2.1

end SymPlGH.Paper.Section15Steps
