module

public import SymPlGH.Paper.Section15PassingNatAt
public import SymPlGH.Paper.Section15SecondWireBundleWNatural
public import SymPlGH.Paper.Section15ConjFineMap
public import SymPlGH.Paper.Section15ConjPassNatural

/-!
# (15.passingnat) at a single wire with the conjugate passages, and the product of `J′` at the leg `Vᵛ`

The entrywise conjugate `ū` of the passage of Step 1 commutes with the cut passages through every string returning
to the place, as the passage does (by the Yang–Baxter relation of `ū` with the passages of the fine classes); so the
maps of `𝔉₁` and `𝔉₀` with the conjugate passages commute with the passages of the objects of grade zero through
every such string, in particular through the leg `Vᵛ` at the place.

* `naturalAt_passConj`, `finePassOf_braidConj`: the generator `ū`;
* `FineMapC.naturalAt`, `F0MapC.cutComp_natural`: the maps with the conjugate passages;
* `bundleCutPass_naturalC`, `bundleCutPass_naturalC_of_smul`: at the cut passages of the bundles;
* `bundleCutPass_mul_naturalC`: a product with a nonzero multiple in `𝔉₀` with the conjugate passages, at the leg `Vᵛ`;
* `bundleCutPass_mul_natural`: the product `m` of a bundle with a product at the leg `Vᵛ`,
  `c_{X, Vᵛ} (m ⊗ 1) = (1 ⊗ m) c_{X X, Vᵛ}`.

Paper: Lemma 15.43, (15.passingnat); Lemma 15.66; Lemma 15.68.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {Tw : Type} [Fintype Tw] [DecidableEq Tw]
  {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ} {Q : Matrix Tw Tw ℂ}

/-- **The conjugate of the passage of Lemma 15.26 commutes with the cut passages**, when the passages of the two
sides satisfy the Yang–Baxter relation with it. -/
theorem naturalAt_passConj (hc : ∀ b, PassageOnRange Q (c b)) (i j : Bool)
    (h : ProbeHalfBraid ((finePass d i j).map (starRingEnd ℂ)) (c i) (c j)) :
    NaturalAt c Q [(i, false), (j, false)] [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ)) := by
  rw [naturalAt_iff]
  intro a' bb
  obtain ⟨⟨y1, w⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) [(i, false)]).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨y2, s⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  obtain ⟨⟨u1, w'⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) [(j, false)]).symm p = bb := ⟨stringSplit d _ _ bb, by simp⟩
  obtain ⟨⟨u2, t⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) []).symm p = w' := ⟨stringSplit d _ _ w', by simp⟩
  have hb := h u1 y2 u2 y1
  have hm : ∀ (z1 : fineWire d j) (z2 : fineWire d i) (x1 : fineWire d i) (x2 : fineWire d j)
      (s1 s2 : stringWire d []),
      (strPass d i j).map (starRingEnd ℂ)
        ((stringSplit d (j, false) [(i, false)]).symm (z1, (stringSplit d (i, false) []).symm (z2, s1)))
        ((stringSplit d (i, false) [(j, false)]).symm (x1, (stringSplit d (j, false) []).symm (x2, s2))) =
        (finePass d i j).map (starRingEnd ℂ) (z1, z2) (x1, x2) := fun _ _ _ _ _ _ => rfl
  rw [stringWire_sum_cons, stringWire_sum_cons]
  conv_lhs => enter [2, z1]; rw [stringWire_sum_cons]
  conv_rhs => enter [2, x1]; rw [stringWire_sum_cons]
  simp only [cutBlockAt_two hc, Fintype.sum_unique, hm]
  simp only [Fintype.sum_prod_type] at hb
  have e1 : ∀ (A : Matrix Tw Tw ℂ) (c : ℂ) (B : Matrix Tw Tw ℂ), c • (A * (B * Q)) = (c • (A * B)) * Q :=
    fun A c B => by rw [smul_mul_assoc, Matrix.mul_assoc]
  simp only [e1, ← Finset.sum_mul]
  rw [hb]

end Generic

section Place

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) {d : FineCodeData M.X S.charts.right S.charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

include xfer roots conj keep positive in
/-- **The passages of the fine classes through a string returning to the place satisfy the Yang–Baxter relation with
the conjugate of the passage of Lemma 15.26.** -/
theorem finePassOf_braidConj (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (i j : Bool) :
    ProbeHalfBraid ((finePass d i j).map (starRingEnd ℂ)) (finePassOf W i) (finePassOf W j) := by
  have hQ := finePassOf_proj W
  refine finePassesConj_braid_sides M xfer conj keep d i j (listLegChart M sort T)
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc T) hQ.1 hQ.2 (finePassOf W)
    (finePassOf_onRange W) ?_ W.seed W.seed_mem W.seed_ne ?_
  · intro b; cases b
    · exact W.realL
    · exact W.realR
  · intro b; cases b
    · exact W.seed_transparentL
    · exact W.seed_transparentR

variable {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

include xfer roots conj keep positive in
/-- **Every map of `𝔉₁` with the conjugate passages commutes with the cut passages through a string returning to the
place.** -/
theorem FineMapC.naturalAt (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) {L L' : List FineLetter}
    {g : Matrix (stringWire d L') (stringWire d L) ℂ} (hg : FineMapC M d sort pc FP L L' g) :
    NaturalAt (finePassOf W) (returning (shoreKindCharts M) sort pc T) L L' g := by
  have hc := finePassOf_onRange W
  have hQ := finePassOf_proj W
  induction hg with
  | mul b => exact naturalAt_mul hc b
  | unit b => exact naturalAt_unit hc hQ b
  | pass i j => exact naturalAt_pass hc i j (finePassOf_braid xfer roots conj keep positive hpc W i j)
  | passConj i j => exact naturalAt_passConj hc i j (finePassOf_braidConj xfer roots conj keep positive hpc W i j)
  | cup b df => exact naturalAt_cup hc hQ b df
  | anchored L e he => exact Anchored.naturalAt xfer roots conj keep positive hpc W he
  | objProj L Pz e _ _ _ _ hk => exact naturalAt_of_keeps (hk.atList W)
  | id L => exact naturalAt_id L
  | comp _ _ ih₁ ih₂ => exact naturalAt_comp ih₁ ih₂
  | adjoint _ ih => exact naturalAt_adjoint hc hQ ih
  | juxt _ _ ih₁ ih₂ => exact naturalAt_juxt hc hQ ih₁ ih₂

include xfer roots conj keep positive in
/-- **Every map of `𝔉₀` with the conjugate passages commutes with the passages of the objects of grade zero through a
string returning to the place, cut at the place.** -/
theorem F0MapC.cutComp_natural (hpc : IsPlace M sort pc) {X X' : GradeZeroRange M d sort pc FP}
    {f : Matrix X'.Xo X.Xo ℂ} (hf : F0MapC X X' f) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    cutComp d X'.word X'.incl (finePassOf W) (returning (shoreKindCharts M) sort pc T) *
        (f ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) *
        cutComp d X.word X.incl (finePassOf W) (returning (shoreKindCharts M) sort pc T) := by
  obtain ⟨g, hg, hcomm, rfl⟩ := hf
  exact cutComp_natural_of_naturalAt X.iso (X.cutKeepsAt xfer conj keep W)
    (FineMapC.naturalAt xfer roots conj keep positive hpc W hg) hcomm

end Place

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The maps of `𝔉₀` with the conjugate passages commute with the cut passages of the bundles.** -/
theorem bundleCutPass_naturalC
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0MapC B.X B'.X f) (T : List Bool) :
    bundleCutPass M xfer roots conj keep positive d hpc B' T * (f ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) * bundleCutPass M xfer roots conj keep positive d hpc B T :=
  F0MapC.cutComp_natural xfer roots conj keep positive hpc hf
    ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)

/-- **A map with a nonzero multiple in `𝔉₀` with the conjugate passages commutes with the cut passages of the
bundles.** -/
theorem bundleCutPass_naturalC_of_smul
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0MapC B.X B'.X (c • f)) (T : List Bool) :
    bundleCutPass M xfer roots conj keep positive d hpc B' T * (f ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) * bundleCutPass M xfer roots conj keep positive d hpc B T := by
  obtain ⟨c, hc, hcf⟩ := hf
  have h := bundleCutPass_naturalC M xfer roots conj keep positive d hpc B B' hcf T
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ hc h

/-- **(N1) with the conjugate passages**: a product `m` of a bundle with a nonzero multiple in `𝔉₀` with the conjugate
passages passes the cut passage through the leg `Vᵛ`, `c_{X, Vᵛ} (m ⊗ 1) = (1 ⊗ m) c_{X X, Vᵛ}`. -/
theorem bundleCutPass_mul_naturalC
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m)) :
    bundleCutPass M xfer roots conj keep positive d hpc B [false] *
        (m ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ m) *
        bundleCutPass M xfer roots conj keep positive d hpc (B.juxt B) [false] :=
  bundleCutPass_naturalC_of_smul M xfer roots conj keep positive d hpc (B.juxt B) B hm [false]

/-- **(N1): the product of a bundle with a product passes the cut passage through the leg `Vᵛ`**:
`c_{X, Vᵛ} (m ⊗ 1) = (1 ⊗ m) c_{X X, Vᵛ}`, the passages cut by the place at both ends. -/
theorem bundleCutPass_mul_natural
    (Bp : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    bundleCutPass M xfer roots conj keep positive d hpc Bp.B [false] *
        (Bp.m ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Bp.m) *
        bundleCutPass M xfer roots conj keep positive d hpc (Bp.B.juxt Bp.B) [false] :=
  bundleCutPass_mul_naturalC M xfer roots conj keep positive d hpc Bp.B Bp.hm

end Bundle

end SymPlGH.Paper.Section15Steps
