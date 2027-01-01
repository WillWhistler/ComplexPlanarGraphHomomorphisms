module

public import SymPlGH.Paper.Section15BundlesHostUnit
public import SymPlGH.Paper.Section15BundlesHostCoherence
public import SymPlGH.Paper.Section15BundlesPairHatConcat
public import SymPlGH.Paper.Section15StepsLiftsConcatRuleShore
public import SymPlGH.Paper.Section15StepsFineStringsPlaces
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm

/-!
# Section 15.11, Lemmas 15.43, 15.45, 15.57 and 15.68: the lift of a bundle at the first numbers carries the passages
of the host of the cell

The lift `X^♮_1` of a bundle at the first numbers of `𝒪 ⊗ 𝒪'` carries the extension `1 ⊗ f` of the map of strings
`f` of an actual map over the alphabet of the cell (`FirstCarries`) for a class of maps closed under composites and
tensor products (rule (L1) and Lemma 15.68): the identities and the coherences (rule (L4)), the unit of the host
(rule (L5) at the insertion), the cups and the caps of the wire (Lemma 15.45), and the passage of the host through a
letter beside the dual letter (rule (L5) at the unit of the host beside the cup). The passage of the host through a
letter is the passage beside the dual letter closed by a cup and a cap (the zigzag identities of the wire), so the
lift carries its map of strings (`anchorRule_cellPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Relabelling the strings along equal lists -/

section Cast

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The anchor rule along equal strings**: relabelling both strings of a map by the casts along equalities of
lists keeps the anchor rule. -/
theorem anchorRule_cast (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {T₁ T₁' T₂ T₂' : List Bool}
    (h₁ : T₁ = T₁') (h₂ : T₂ = T₂')
    (f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T₂') (CodeFamily.Tup (shoreFamily M) sort × strType q T₁') ℂ)
    (hf : anchorRule Y T₁' T₂' f) :
    anchorRule Y T₁ T₂ (f.submatrix (Prod.map id (Equiv.cast (congrArg (strType q) h₂)))
      (Prod.map id (Equiv.cast (congrArg (strType q) h₁)))) := by
  subst h₁ h₂
  simpa using hf

/-- **The anchor rule along an equal target string of legs** of lists of letters of the cell. -/
theorem anchorRule_legsCast (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {l l' : List Bool}
    (h : l = l') {T : List Bool}
    (f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (cellLegs l)) (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)
    (hf : anchorRule Y T (cellLegs l) f) :
    anchorRule Y T (cellLegs l') (f.submatrix (Prod.map id (legsCast (q := q) h)) id) := by
  subst h
  simpa [legsCast] using hf

end Cast

section PairHat

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Yt Yt' W' : Type} [Fintype Yt] [DecidableEq Yt]
  [Fintype Yt'] [DecidableEq Yt'] [Fintype W'] [DecidableEq W']

/-- `f̂ = 1 ⊗ f` commutes with relabelling the target strings. -/
theorem pairHat_submatrix_left (f : Matrix (F.Tup σ × Yt') (F.Tup σ × Yt) ℂ) (e' : W' → Yt') :
    pairHat σ (f.submatrix (Prod.map id e') id) = (pairHat σ f).submatrix (Prod.map id e') id := by
  ext ⟨p, w'⟩ ⟨p', w⟩
  simp only [pairHat, Matrix.of_apply, Matrix.submatrix_apply, Prod.map, id]

/-- `f̂ = 1 ⊗ f` commutes with the adjoint. -/
theorem pairHat_conjTranspose (f : Matrix (F.Tup σ × Yt') (F.Tup σ × Yt) ℂ) :
    pairHat σ fᴴ = (pairHat σ f)ᴴ := by
  ext ⟨p, y⟩ ⟨p', y'⟩
  simp only [pairHat, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h : (F.tupSplit σ σ p).1 = (F.tupSplit σ σ p').1
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte, star_zero]

end PairHat

/-! ### The cups and the caps pass the lifts at a place -/

section Cups

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {d : FineCodeData M.X S.charts.right S.charts.left}

/-- **Lemma 15.45 at a place, from the rules (L3) and (L5)**: the lift of an object of grade zero at a place, for the
passages of Lemma 15.39 with their seeds, passes the two cups of a leg unchanged and carries their caps. -/
theorem lift_cups_of_place (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin (N + 1) → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc' : IsPlace M sort pc')
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (hSH' : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc' FPc')
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y' : Lifted X')
    (hL3 : rule_L3 Y' FPc') (hL5 : rule_L5 Y') :
    LiftPassesUnchanged Y' [false, true] (cupMap (shoreFamily M) sort) ∧
      LiftPassesUnchanged Y' [true, false] (cupMap' (shoreFamily M) sort) ∧
      anchorRule Y' [false, true] [] (cap M sort) ∧ anchorRule Y' [true, false] [] (cap' M sort) := by
  obtain ⟨⟨x, -⟩⟩ := M.nonemptyS
  have positive : 0 < q := Fin.pos x
  have hper : 0 < period := Nat.pos_of_neZero period
  have hR0 : liftPassage_empty_statement Y' := by
    obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc'
    exact liftPassage_empty_shore M hsl hsr ha hb Y'
  have hcen' : RealisableCentralProjection M sort pc' :=
    realisableCentralProjection_place M xfer roots conj keep positive hpc'
  exact lift_cups Y' FPc' hL3 hL5 hR0 hcen' hSH'.1 xfer positive hper conj keep

/-- The cup of `Vᵛ V` read on `𝒩 ⊗ ∅` is the adjoint of its cap. -/
theorem cupMap_mul_emptyIns {N : ℕ} (sort : Fin N → Bool) :
    cupMap (shoreFamily M) sort * (emptyIns (M := M) (sort := sort) (q := q))ᴴ = (cap M sort)ᴴ := by
  ext ⟨g, y⟩ ⟨g', u⟩
  simp only [cap, Matrix.submatrix_apply, star_star,
    Matrix.mul_apply, emptyIns, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, id]

/-- The cup of `V Vᵛ` read on `𝒩 ⊗ ∅` is the adjoint of its cap. -/
theorem cupMap'_mul_emptyIns {N : ℕ} (sort : Fin N → Bool) :
    cupMap' (shoreFamily M) sort * (emptyIns (M := M) (sort := sort) (q := q))ᴴ = (cap' M sort)ᴴ := by
  ext ⟨g, y⟩ ⟨g', u⟩
  simp only [cap', Matrix.submatrix_apply, star_star,
    Matrix.mul_apply, emptyIns, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, id]

/-- **The extension of an insertion of a vector of strings to `𝒪 ⊗ 𝒪'` is the insertion at `𝒪 ⊗ 𝒪'`**. -/
theorem pairHat_insertVec_adjoint {T : List Bool} (v : strType q T → ℂ) :
    pairHat bundleSort ((insertVec (shoreFamily M) bundleSort v)ᴴ.submatrix Prod.fst id :
        Matrix ((shoreFamily M).Tup bundleSort × strType q []) ((shoreFamily M).Tup bundleSort × strType q T) ℂ) =
      ((insertVec (shoreFamily M) bundleSort4 v)ᴴ.submatrix Prod.fst id :
        Matrix ((shoreFamily M).Tup bundleSort4 × strType q []) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ) := by
  ext ⟨p, u⟩ ⟨p', t⟩
  have hinj : ∀ a b : (shoreFamily M).Tup bundleSort4,
      a = b ↔ ((shoreFamily M).tupSplit bundleSort bundleSort a).1 = ((shoreFamily M).tupSplit bundleSort bundleSort b).1 ∧
        ((shoreFamily M).tupSplit bundleSort bundleSort a).2 = ((shoreFamily M).tupSplit bundleSort bundleSort b).2 := by
    intro a b
    rw [← Prod.ext_iff]
    exact ⟨fun h => h ▸ rfl, fun h => ((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm.injective h⟩
  simp only [pairHat, insertVec, Matrix.of_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id]
  by_cases h1 : ((shoreFamily M).tupSplit bundleSort bundleSort p).1 = ((shoreFamily M).tupSplit bundleSort bundleSort p').1
  · by_cases h2 : ((shoreFamily M).tupSplit bundleSort bundleSort p').2 =
        ((shoreFamily M).tupSplit bundleSort bundleSort p).2
    · have hpp : p' = p := (hinj p' p).2 ⟨h1.symm, h2⟩
      simp only [h1, hpp, ↓reduceIte]
    · have hne : p' ≠ p := fun h => h2 ((hinj p' p).1 h).2
      simp only [h1, h2, hne, ↓reduceIte, star_zero]
  · have hne : p' ≠ p := fun h => h1 ((hinj p' p).1 h).1.symm
    simp only [h1, hne, ↓reduceIte, star_zero]

/-- The extension of the cap of `Vᵛ V` to `𝒪 ⊗ 𝒪'` is its cap. -/
theorem pairHat_cap : pairHat bundleSort (cap M bundleSort (q := q)) = cap M bundleSort4 :=
  pairHat_insertVec_adjoint _

/-- The extension of the cap of `V Vᵛ` to `𝒪 ⊗ 𝒪'` is its cap. -/
theorem pairHat_cap' : pairHat bundleSort (cap' M bundleSort (q := q)) = cap' M bundleSort4 :=
  pairHat_insertVec_adjoint _

end Cups

/-! ### The maps carried by the lift of a bundle at the first numbers -/

section Carries

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc)
  (lxfer : LocalToFine D period Y.M.X hl hr)
  (B : BundleData (M := Y.M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.HostY RNatCell.Notation.ExtCY_2 RNatCell.Notation.EDagY RNatCell.Notation.AWY

/-- **The lift of a bundle at the first numbers carries an actual map** over the alphabet of the cell: the lift
`X^♮_1` respects the extension `1 ⊗ f` to `𝒪 ⊗ 𝒪'` of its map of strings `f` (15.anchor). -/
def FirstCarries {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) : Prop :=
  g.hom ∈ (EActY).actual ∧
    anchorRule (BundleData.first Y.M xfer roots conj keep positive d B) (cellLegs ((AlphY).rword U))
      (cellLegs ((AlphY).rword W)) (pairHat bundleSort (cellHost_stringMap Y g))

/-- **The carried maps are closed under composites** (the anchor rule is). -/
theorem FirstCarries.comp {U U' W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U'} {h : U' ⟶ W}
    (hg : FirstCarries Y xfer roots conj keep positive d hpc B g)
    (hh : FirstCarries Y xfer roots conj keep positive d hpc B h) :
    FirstCarries Y xfer roots conj keep positive d hpc B (g ≫ h) := by
  refine ⟨(EActY).comp_mem hg.1 hh.1, ?_⟩
  rw [cellHost_stringMap_comp Y hg.1 hh.1, pairHat_mul_pairHat]
  exact anchorRule_comp _ hg.2 hh.2

include lxfer in
/-- **The lift carries the identities** (rule (L4)): the map of strings of the identity of a word is a realisable
idempotent commuting with the actions. -/
theorem firstCarries_id (U : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (𝟙 U) :=
  ⟨(EActY).id_mem _, B.first_anchorRule_pairHat lxfer (cellHost_stringMap_id_anchored Y U)
    (cellHost_stringMap_hom Y ((EActY).id_mem _)) (fun _ h => absurd h (by simp))⟩

include lxfer in
/-- **The lift carries the maps realized as identities followed by an identification of the realization words**:
the associators and the unitors (rule (L4)). -/
theorem firstCarries_of_realize {X X' : Detectors.Alpha.AWords (LObjY)} (φ : X ⟶ X')
    (hφa : φ.hom ∈ (EActY).actual) (h : (AlphY).rword X = (AlphY).rword X')
    (hφ : cellHost_stringMap Y φ = (cellHost_stringMap Y (𝟙 X)).submatrix (Prod.map id (legsCast h)) id) :
    FirstCarries Y xfer roots conj keep positive d hpc B φ := by
  refine ⟨hφa, ?_⟩
  rw [hφ, pairHat_submatrix_left]
  exact anchorRule_legsCast _ h _ (firstCarries_id Y xfer roots conj keep positive d hpc lxfer B X).2

include lxfer in
theorem firstCarries_assoc (U U' U'' : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (α_ U U' U'').hom :=
  firstCarries_of_realize Y xfer roots conj keep positive d hpc lxfer B _ ((EActY).associator_mem _ _ _) _
    (cellHost_stringMap_assoc Y U U' U'')

include lxfer in
theorem firstCarries_assoc_inv (U U' U'' : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (α_ U U' U'').inv :=
  firstCarries_of_realize Y xfer roots conj keep positive d hpc lxfer B _ (Detectors.actual_associator_inv' _ _ _) _
    (cellHost_stringMap_assoc_inv Y U U' U'')

include lxfer in
theorem firstCarries_leftUnitor_inv (U : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (λ_ U).inv :=
  firstCarries_of_realize Y xfer roots conj keep positive d hpc lxfer B _ (Chains.actual_leftUnitorInv (EActY) _) _
    (cellHost_stringMap_leftUnitor_inv Y U)

include lxfer in
theorem firstCarries_leftUnitor (U : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (λ_ U).hom :=
  firstCarries_of_realize Y xfer roots conj keep positive d hpc lxfer B _ ((EActY).leftUnitor_mem _) _
    (cellHost_stringMap_leftUnitor Y U)

include lxfer in
theorem firstCarries_rightUnitor_inv (U : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (ρ_ U).inv :=
  firstCarries_of_realize Y xfer roots conj keep positive d hpc lxfer B _ (Chains.actual_rightUnitorInv (EActY) _) _
    (cellHost_stringMap_rightUnitor_inv Y U)

include lxfer in
theorem firstCarries_rightUnitor (U : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (ρ_ U).hom :=
  firstCarries_of_realize Y xfer roots conj keep positive d hpc lxfer B _ ((EActY).rightUnitor_mem _) _
    (cellHost_stringMap_rightUnitor Y U)

/-- **(L1) for the lift of a bundle at the first numbers.** -/
theorem bundleFirst_rule_L1 : rule_L1 (BundleData.first Y.M xfer roots conj keep positive d B) :=
  rule_L1_shore xfer conj keep (pairPlace₁ Y.M hpc)
    (Corner.finePasses39_bothSides Y.M xfer roots conj keep positive d
      (Corner.pair_hR Y.M xfer roots conj keep positive) (Corner.pair_hC Y.M xfer roots conj keep positive) bundleSort4
      (pairPlace₁ Y.M hpc)) _

/-- **The carried maps are closed under tensor products** (rule (L1) and Lemma 15.68): the map of strings of a
tensor product is the product over `𝒪` of the maps of strings, whose extension is the product over `𝒪 ⊗ 𝒪'` of the
extensions. -/
theorem FirstCarries.tensor {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : FirstCarries Y xfer roots conj keep positive d hpc B g)
    (hh : FirstCarries Y xfer roots conj keep positive d hpc B h) :
    FirstCarries Y xfer roots conj keep positive d hpc B (g ⊗ₘ h) := by
  refine ⟨Detectors.Alpha.actual_tensorHom (EActY) hg.1 hh.1, ?_⟩
  have hT := cellHost_stringMap_tensor Y hg.1 hh.1
  have hS : cellHost_stringMap Y (g ⊗ₘ h) =
      (strConcat (shoreKindCharts Y.M) bundleSort (cellLegs ((AlphY).rword W)) (cellLegs ((AlphY).rword W')) *
        (cellHost_stringMap Y g ⊗ₖ cellHost_stringMap Y h) *
        (strConcat (shoreKindCharts Y.M) bundleSort (cellLegs ((AlphY).rword U))
          (cellLegs ((AlphY).rword U')))ᴴ).submatrix
        (Prod.map id (legsAppend ((AlphY).rword W) ((AlphY).rword W')))
        (Prod.map id (legsAppend ((AlphY).rword U) ((AlphY).rword U'))) := by
    rw [← hT, Matrix.submatrix_submatrix]
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.submatrix_apply, Function.comp_apply, Prod.map_apply, id_eq, Equiv.symm_apply_apply]
  have hM := shoreFamily_mixedLiteral (M := Y.M)
  have hAg := pairHat_actsCommute hM (cellHost_stringMap_acts Y hg.1) (cellHost_stringMap_hom Y hg.1)
  have hAh := pairHat_actsCommute hM (cellHost_stringMap_acts Y hh.1) (cellHost_stringMap_hom Y hh.1)
  rw [hS, pairHat_submatrix, pairHat_concat _ _ (cellHost_stringMap_acts Y hg.1) (cellHost_stringMap_acts Y hh.1)
    (cellHost_stringMap_hom Y hg.1)]
  exact anchorRule_cast _ (List.map_append ..) (List.map_append ..) _
    (anchor_concat _ (bundleFirst_rule_L1 Y xfer roots conj keep positive d hpc B) _ _ hg.2 hh.2
      (fun x => (hAg (Pi.single x 1)).2) (fun x => (hAh (Pi.single x 1)).1))

include lxfer in
/-- The lift carries the left whiskerings of carried maps. -/
theorem FirstCarries.whiskerLeft (X : Detectors.Alpha.AWords (LObjY)) {U W : Detectors.Alpha.AWords (LObjY)}
    {g : U ⟶ W} (hg : FirstCarries Y xfer roots conj keep positive d hpc B g) :
    FirstCarries Y xfer roots conj keep positive d hpc B (X ◁ g) := by
  rw [← id_tensorHom]
  exact (firstCarries_id Y xfer roots conj keep positive d hpc lxfer B X).tensor Y xfer roots conj keep positive d hpc B hg

include lxfer in
/-- The lift carries the right whiskerings of carried maps. -/
theorem FirstCarries.whiskerRight {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : FirstCarries Y xfer roots conj keep positive d hpc B g) (X : Detectors.Alpha.AWords (LObjY)) :
    FirstCarries Y xfer roots conj keep positive d hpc B (g ▷ X) := by
  rw [← tensorHom_id]
  exact hg.tensor Y xfer roots conj keep positive d hpc B (firstCarries_id Y xfer roots conj keep positive d hpc lxfer B X)

include lxfer in
/-- **The lift carries the unit of the host** (Lemma 15.43, rule (L5)): the anchor is the insertion `𝒪 ⊗ 𝒪' → (𝒪 ⊗ 𝒪')
⊗ ∅`, passed by the passage through the empty string, and the padded unit is passed. -/
theorem firstCarries_unit :
    FirstCarries Y xfer roots conj keep positive d hpc B (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) := by
  refine ⟨(RNatCell.wholeHostCode Y).hu, B.first_anchorRule_pairHat lxfer (cellHost_stringMap_u Y)
    (cellHost_stringMap_hom Y (RNatCell.wholeHostCode Y).hu) fun g₀ hg₀ => ?_⟩
  obtain rfl := Option.some.inj hg₀
  exact ⟨emptyIns (M := Y.M) (sort := bundleSort4) (q := q), fun η => emptyIns_listLeft η,
    fun η => nilIns_listRight (K := shoreKindCharts Y.M) (sort := bundleSort4) η,
    padAnchor_ne_zero (M := Y.M) (hostUnitCol_ne_zero Y), liftPassage_empty_of_place (pairPlace₁ Y.M hpc) _,
    cellHost_hu_passed_of Y xfer roots conj keep positive d hpc lxfer B⟩

include lxfer in
/-- **The lifts of a bundle at the first numbers pass the cups of a leg and carry their caps** (Lemma 15.45). -/
theorem bundleFirst_cups :
    LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B) [false, true]
        (cupMap (shoreFamily Y.M) bundleSort4) ∧
      LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B) [true, false]
        (cupMap' (shoreFamily Y.M) bundleSort4) ∧
      anchorRule (BundleData.first Y.M xfer roots conj keep positive d B) [false, true] [] (cap Y.M bundleSort4) ∧
      anchorRule (BundleData.first Y.M xfer roots conj keep positive d B) [true, false] [] (cap' Y.M bundleSort4) :=
  lift_cups_of_place lxfer xfer roots conj keep (pairPlace₁ Y.M hpc)
    (Corner.bothSidesFP_seedHost Y.M xfer roots conj keep positive d bundleSort4 (pairPlace₁ Y.M hpc))
    (BundleData.first Y.M xfer roots conj keep positive d B)
    (Corner.bothSides_rule_L3 Y.M lxfer xfer roots conj keep positive d (pairPlace₁ Y.M hpc) _)
    (Corner.bothSides_rule_L5 Y.M lxfer xfer roots conj keep positive d (pairPlace₁ Y.M hpc) _)

/-- **The cap of a letter of the wire and its dual**: `Wᵛ W → 𝟙` (`false`, the adjoint of the cup) and `W Wᵛ → 𝟙`
(`true`, the cap of the wire). -/
def wireCap : (b : Bool) → (RNatCell.wireLetterWord Y (!b) ⊗ RNatCell.wireLetterWord Y b ⟶
    𝟙_ (Detectors.Alpha.AWords (LObjY)))
  | false => (AWY).adjoint (RNatCell.cellCupW Y)
  | true => RNatCell.cellCapW Y

/-- The caps of the letters of the wire are actual. -/
theorem wireCap_actual : ∀ b, (wireCap Y b).hom ∈ (EActY).actual
  | false => (EActY).adjoint_mem (ExtCY).cup_actual
  | true => (ExtCY).cap_actual

/-- The map of strings of an adjoint is the adjoint of the map of strings. -/
theorem cellHost_stringMap_adjoint {U W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ W} (hf : f.hom ∈ (EActY).actual) :
    cellHost_stringMap Y ((AWY).adjoint f) = (cellHost_stringMap Y f)ᴴ := by
  unfold cellHost_stringMap
  rw [RNatCell.cellLastRead_adjointY Y hf, Matrix.conjTranspose_submatrix]

include lxfer in
/-- **The lift carries the cups of the letters of the wire** (Lemma 15.45): adjoints of the caps it carries. -/
theorem firstCarries_wireCup : ∀ b, FirstCarries Y xfer roots conj keep positive d hpc B (wireCup Y b)
  | false => by
    refine ⟨wireCup_actual Y false, ?_⟩
    rw [cellHost_stringMap_wireCup_false, cupMap'_mul_emptyIns, pairHat_conjTranspose, pairHat_cap']
    exact anchorRule_adjoint _ (bundleFirst_cups Y xfer roots conj keep positive d hpc lxfer B).2.2.2
      (capActs Y.M bundleSort4).2
  | true => by
    refine ⟨wireCup_actual Y true, ?_⟩
    rw [cellHost_stringMap_wireCup_true, cupMap_mul_emptyIns, pairHat_conjTranspose, pairHat_cap]
    exact anchorRule_adjoint _ (bundleFirst_cups Y xfer roots conj keep positive d hpc lxfer B).2.2.1
      (capActs Y.M bundleSort4).1

include lxfer in
/-- **The lift carries the caps of the letters of the wire** (Lemma 15.45). -/
theorem firstCarries_wireCap : ∀ b, FirstCarries Y xfer roots conj keep positive d hpc B (wireCap Y b)
  | false => by
    refine ⟨wireCap_actual Y false, ?_⟩
    rw [show wireCap Y false = (AWY).adjoint (RNatCell.cellCupW Y) from rfl, cellHost_stringMap_adjoint Y (f := RNatCell.cellCupW Y) (wireCup_actual Y true),
      cellHost_stringMap_cup, cupMap_mul_emptyIns, Matrix.conjTranspose_conjTranspose, pairHat_cap]
    exact (bundleFirst_cups Y xfer roots conj keep positive d hpc lxfer B).2.2.1
  | true => by
    refine ⟨wireCap_actual Y true, ?_⟩
    rw [show wireCap Y true = RNatCell.cellCapW Y from rfl, cellHost_stringMap_cap, pairHat_cap']
    exact (bundleFirst_cups Y xfer roots conj keep positive d hpc lxfer B).2.2.2

/-! ### The zigzag identities and the passage closed by a cup and a cap -/

/-- **The zigzag identity of a letter of the wire** (the snake identities of the chains of the cell, Lemma 15.16):
`(λ⁻¹) (cup ▷ L) α (L ◁ cap) ρ = 1_L`. -/
theorem wire_zigzag (b : Bool) :
    (λ_ (RNatCell.wireLetterWord Y b)).inv ≫ (wireCup Y b ▷ RNatCell.wireLetterWord Y b) ≫
      (α_ (RNatCell.wireLetterWord Y b) (RNatCell.wireLetterWord Y (!b)) (RNatCell.wireLetterWord Y b)).hom ≫
      (RNatCell.wireLetterWord Y b ◁ wireCap Y b) ≫ (ρ_ (RNatCell.wireLetterWord Y b)).hom =
      𝟙 (RNatCell.wireLetterWord Y b) := by
  cases b
  · exact InducedCategory.hom_ext (Chains.ChainData.snake_W_adj (D := ExtCY))
  · exact InducedCategory.hom_ext (ExtCY).snake_Wd

/-- **The passage of the host through a letter is the passage beside the dual letter closed by a cup and a cap**:
`p = (H ◁ λ⁻¹) (H ◁ (cup ▷ L)) α⁻¹ (α⁻¹ ▷ L) ((p ▷ L̄) ▷ L) α ((L ⊗ H) ◁ cap) ρ`. -/
theorem cellPass_snake (b : Bool) :
    RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b =
      ((HostY).obj ◁ (λ_ (RNatCell.wireLetterWord Y b)).inv) ≫
        ((HostY).obj ◁ (wireCup Y b ▷ RNatCell.wireLetterWord Y b)) ≫
        (α_ (HostY).obj (RNatCell.wireLetterWord Y b ⊗ RNatCell.wireLetterWord Y (!b))
          (RNatCell.wireLetterWord Y b)).inv ≫
        ((α_ (HostY).obj (RNatCell.wireLetterWord Y b) (RNatCell.wireLetterWord Y (!b))).inv ▷
          RNatCell.wireLetterWord Y b) ≫
        (hostPassBeside Y b ▷ RNatCell.wireLetterWord Y b) ≫
        (α_ (RNatCell.wireLetterWord Y b ⊗ (HostY).obj) (RNatCell.wireLetterWord Y (!b))
          (RNatCell.wireLetterWord Y b)).hom ≫
        ((RNatCell.wireLetterWord Y b ⊗ (HostY).obj) ◁ wireCap Y b) ≫
        (ρ_ (RNatCell.wireLetterWord Y b ⊗ (HostY).obj)).hom := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  have key : ((HostY).obj ◁ (λ_ (RNatCell.wireLetterWord Y b)).inv) ≫
      ((HostY).obj ◁ (wireCup Y b ▷ RNatCell.wireLetterWord Y b)) ≫
      (α_ (HostY).obj (RNatCell.wireLetterWord Y b ⊗ RNatCell.wireLetterWord Y (!b))
        (RNatCell.wireLetterWord Y b)).inv ≫
      ((α_ (HostY).obj (RNatCell.wireLetterWord Y b) (RNatCell.wireLetterWord Y (!b))).inv ▷
        RNatCell.wireLetterWord Y b) ≫
      (α_ ((HostY).obj ⊗ RNatCell.wireLetterWord Y b) (RNatCell.wireLetterWord Y (!b))
        (RNatCell.wireLetterWord Y b)).hom ≫
      (((HostY).obj ⊗ RNatCell.wireLetterWord Y b) ◁ wireCap Y b) ≫
      (ρ_ ((HostY).obj ⊗ RNatCell.wireLetterWord Y b)).hom =
      (HostY).obj ◁ ((λ_ (RNatCell.wireLetterWord Y b)).inv ≫ (wireCup Y b ▷ RNatCell.wireLetterWord Y b) ≫
        (α_ (RNatCell.wireLetterWord Y b) (RNatCell.wireLetterWord Y (!b)) (RNatCell.wireLetterWord Y b)).hom ≫
        (RNatCell.wireLetterWord Y b ◁ wireCap Y b) ≫ (ρ_ (RNatCell.wireLetterWord Y b)).hom) := by
    monoidal
  rw [wire_zigzag, whiskerLeft_id] at key
  rw [reassoc_of% key]

/-- **The anchor of the passage beside the dual letter, carried through the passage**, is the cup with the unit of
the host inside (the unit flip, Lemma 15.17). -/
theorem hostCupAnchor_pass (b : Bool) :
    hostCupAnchor Y b ≫ hostPassBeside Y b =
      (𝟙_ (Detectors.Alpha.AWords (LObjY)) ◁ wireCup Y b) ≫
        (α_ (𝟙_ (Detectors.Alpha.AWords (LObjY))) (RNatCell.wireLetterWord Y b) (RNatCell.wireLetterWord Y (!b))).inv ≫
        (((λ_ (RNatCell.wireLetterWord Y b)).hom ≫ (ρ_ (RNatCell.wireLetterWord Y b)).inv ≫
          (RNatCell.wireLetterWord Y b ◁ RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) ▷
          RNatCell.wireLetterWord Y (!b)) := by
  have hflip := RNatCell.cellPassMap_unit Y (RNatCell.wholeHostCode Y) (RNatCell.hostLetterPassesWhole Y) b
  rw [tensorHom_id, id_tensorHom] at hflip
  have hf : (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ▷ RNatCell.wireLetterWord Y b) ≫
      RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b =
      (λ_ (RNatCell.wireLetterWord Y b)).hom ≫ (ρ_ (RNatCell.wireLetterWord Y b)).inv ≫
        (RNatCell.wireLetterWord Y b ◁ RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) := by
    rw [← hflip, Iso.hom_inv_id_assoc]
  simp only [hostCupAnchor, hostPassBeside]
  rw [tensorHom_def', Category.assoc, Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, hf]

include lxfer in
/-- **The lift carries the anchor of the passage beside the dual letter**, the unit of the host beside the cup. -/
theorem firstCarries_hostCupAnchor (b : Bool) : FirstCarries Y xfer roots conj keep positive d hpc B (hostCupAnchor Y b) :=
  ((firstCarries_unit Y xfer roots conj keep positive d hpc lxfer B).tensor Y xfer roots conj keep positive d hpc B
    (firstCarries_wireCup Y xfer roots conj keep positive d hpc lxfer B b)).comp Y xfer roots conj keep positive d hpc B
    (firstCarries_assoc_inv Y xfer roots conj keep positive d hpc lxfer B _ _ _)

include lxfer in
/-- **The lift carries the image of the anchor**, the cup with the unit of the host inside. -/
theorem firstCarries_hostCupAnchor_pass (b : Bool) :
    FirstCarries Y xfer roots conj keep positive d hpc B (hostCupAnchor Y b ≫ hostPassBeside Y b) := by
  rw [hostCupAnchor_pass]
  refine ((firstCarries_wireCup Y xfer roots conj keep positive d hpc lxfer B b).whiskerLeft Y xfer roots conj keep
    positive d hpc lxfer B _).comp Y xfer roots conj keep positive d hpc B
    ((firstCarries_assoc_inv Y xfer roots conj keep positive d hpc lxfer B _ _ _).comp Y xfer roots conj keep positive d
      hpc B (FirstCarries.whiskerRight Y xfer roots conj keep positive d hpc lxfer B ?_ _))
  exact (firstCarries_leftUnitor Y xfer roots conj keep positive d hpc lxfer B _).comp Y xfer roots conj keep positive d
    hpc B ((firstCarries_rightUnitor_inv Y xfer roots conj keep positive d hpc lxfer B _).comp Y xfer roots conj keep
      positive d hpc B ((firstCarries_unit Y xfer roots conj keep positive d hpc lxfer B).whiskerLeft Y xfer roots conj
        keep positive d hpc lxfer B _))

/-- **The insertion `𝒪 ⊗ 𝒪' → (𝒪 ⊗ 𝒪') ⊗ ∅` at the word `𝟙 ⊗ 𝟙`.** -/
abbrev cellUnitIns₄ : Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
    strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    ((shoreFamily Y.M).Tup bundleSort4) ℂ :=
  Matrix.of fun a η => if a.1 = η then 1 else 0

include lxfer in
/-- **The lift carries the passage of the host through a letter, beside the dual letter** (Lemma 15.43, rule (L5)):
the anchor is the unit of the host beside the cup, and the lift passes it and its image unchanged, both carried maps
after the insertion. -/
theorem firstCarries_passBeside (b : Bool) : FirstCarries Y xfer roots conj keep positive d hpc B (hostPassBeside Y b) := by
  refine ⟨hostPassBeside_actual Y b, B.first_anchorRule_pairHat lxfer (cellHost_stringMap_passBeside Y b)
    (cellHost_stringMap_hom Y (hostPassBeside_actual Y b)) fun g₀ hg₀ => ?_⟩
  have hA := firstCarries_hostCupAnchor Y xfer roots conj keep positive d hpc lxfer B b
  have hAP := firstCarries_hostCupAnchor_pass Y xfer roots conj keep positive d hpc lxfer B b
  have hR0 := liftPassage_empty_of_place (pairPlace₁ Y.M hpc) (BundleData.first Y.M xfer roots conj keep positive d B)
  have hc := padAnchor_comm (M := Y.M) (cellHost_stringMap_acts Y hA.1) (cellHost_stringMap_hom Y hA.1)
  have himg : pairHat bundleSort (cellHost_stringMap Y (hostPassBeside Y b)) *
      (pairHat bundleSort (cellHost_stringMap Y (hostCupAnchor Y b)) * cellUnitIns₄ Y) =
      pairHat bundleSort (cellHost_stringMap Y (hostCupAnchor Y b ≫ hostPassBeside Y b)) * cellUnitIns₄ Y := by
    rw [← Matrix.mul_assoc, pairHat_mul, ← cellHost_stringMap_comp Y hA.1 (hostPassBeside_actual Y b)]
  refine ⟨pairHat bundleSort (cellHost_stringMap Y (hostCupAnchor Y b)) * cellUnitIns₄ Y, hc.1, hc.2, ?_,
    passes_of_anchor_empty _ hR0 hA.2, ?_⟩
  · rw [himg]
    refine padAnchor_ne_zero (M := Y.M) fun h0 => hostCupAnchor_pass_ne_zero Y b ?_
    exact eq_zero_of_cellHost_stringMap Y hAP.1 (eq_zero_of_mul_cellUnitIns₂ Y h0)
  · rw [himg]
    exact passes_of_anchor_empty _ hR0 hAP.2

include lxfer in
/-- **The lift carries the passage of the host through a letter** (Lemmas 15.43, 15.45 and 15.68): the passage beside
the dual letter closed by a cup and a cap. -/
theorem firstCarries_cellPass (b : Bool) :
    FirstCarries Y xfer roots conj keep positive d hpc B
      (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b) := by
  rw [cellPass_snake]
  have c := fun {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {U' : Detectors.Alpha.AWords (LObjY)} {h : W ⟶ U'}
    (hg : FirstCarries Y xfer roots conj keep positive d hpc B g)
    (hh : FirstCarries Y xfer roots conj keep positive d hpc B h) => hg.comp Y xfer roots conj keep positive d hpc B hh
  refine c ((firstCarries_leftUnitor_inv Y xfer roots conj keep positive d hpc lxfer B _).whiskerLeft Y xfer roots conj
    keep positive d hpc lxfer B _) (c ?_ (c (firstCarries_assoc_inv Y xfer roots conj keep positive d hpc lxfer B _ _ _)
    (c ((firstCarries_assoc_inv Y xfer roots conj keep positive d hpc lxfer B _ _ _).whiskerRight Y xfer roots conj keep
      positive d hpc lxfer B _) (c ((firstCarries_passBeside Y xfer roots conj keep positive d hpc lxfer B b).whiskerRight
      Y xfer roots conj keep positive d hpc lxfer B _) (c (firstCarries_assoc Y xfer roots conj keep positive d hpc lxfer
      B _ _ _) (c ((firstCarries_wireCap Y xfer roots conj keep positive d hpc lxfer B b).whiskerLeft Y xfer roots conj
      keep positive d hpc lxfer B _) (firstCarries_rightUnitor Y xfer roots conj keep positive d hpc lxfer B _)))))))
  exact ((firstCarries_wireCup Y xfer roots conj keep positive d hpc lxfer B b).whiskerRight Y xfer roots conj keep
    positive d hpc lxfer B _).whiskerLeft Y xfer roots conj keep positive d hpc lxfer B _

include lxfer in
/-- **The anchor rule of the passages of the host at the first numbers of a bundle** (Lemmas 15.43, 15.45, 15.57 and
15.68): the lift of a bundle at the first numbers carries the extension of the map of strings of each passage of the
uncut host through a letter of the wire. -/
theorem anchorRule_cellPass_of (b : Bool) :
    anchorRule (BundleData.first Y.M xfer roots conj keep positive d B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ RNatCell.wireLetterWord Y b)))
      (cellLegs ((AlphY).rword (RNatCell.wireLetterWord Y b ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b))) :=
  (firstCarries_cellPass Y xfer roots conj keep positive d hpc lxfer B b).2

include lxfer in
/-- **The anchor rule of the passages of the host at the first numbers of the bundles of Lemma 15.67(a).** -/
theorem anchorRule_cellPass (b : Bool) (t : PartCIndex) :
    anchorRule (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ RNatCell.wireLetterWord Y b)))
      (cellLegs ((AlphY).rword (RNatCell.wireLetterWord Y b ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b))) :=
  anchorRule_cellPass_of Y xfer roots conj keep positive d hpc lxfer _ b

end Carries

end SymPlGH.Paper.Section15Steps
