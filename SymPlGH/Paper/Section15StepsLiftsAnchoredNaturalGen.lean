module

public import SymPlGH.Paper.Section15StepsLiftsAnchoredNatural
public import SymPlGH.Paper.Section15StepsLiftsAnchoredKeepsGen
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Gen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsNaturalGen
public import SymPlGH.Paper.Section15StepsLiftsNaturalLettersGen

/-!
# Section 15.11, Lemma 15.43 (PS1)–(PS3): the maps of the kinds (PS1) to (PS3) and the anchored projections commute
# with the passages

For passages of the fine classes through the padded strings that satisfy (PS1), every map of the kinds (PS1) to (PS3)
commutes with the passages of the strings; every vector of an anchor passes every padded string unchanged; and so every
anchored projection commutes with the passages.

* `stringNatural_proj`: (PS3);
* `QMap.stringNatural`: the maps of the kinds (PS1) to (PS3);
* `AnchorBlocks`, `passesUnchanged_of_anchorBlocks`, `AnchorVector.anchorBlocks`: the vectors of an anchor;
* `Anchored.stringNatural`: the anchored projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

/-- **A vector of a string passes the padded string `T⁺` unchanged, on the entries of the cut passage**:
`∑_b x(b) B_{y b} = x(y) Q`. -/
def AnchorBlocksGen (T : List Bool) (L : List FineLetter) (x : stringWire d L → ℂ) : Prop :=
  ∀ y, ∑ b, x b • cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) L y b =
    x y • returning K sort pc (padded T)

theorem passesUnchanged_of_anchorBlocksGen {T : List Bool} {L : List FineLetter} {x : stringWire d L → ℂ}
    (h : AnchorBlocksGen (K := K) (FP := FP) T L x) :
    PassesUnchanged (stringThroughGen M K d sort pc FP T L) (returning K sort pc (padded T)) x := by
  intro t ht
  funext ⟨t', y⟩
  set Q := returning K sort pc (padded T)
  set cb := cutBlock d (paddedFinePassGen M K d sort pc FP T) Q L
  have e1 : ∀ b, cb y b *ᵥ t = passageBlock (stringThroughGen M K d sort pc FP T L) y b *ᵥ t := fun b => by
    simp only [cb, cutBlock]
    rw [← Matrix.mulVec_mulVec, ht]
  have e2 : ((∑ b, x b • cb y b) *ᵥ t) t' = ((x y • Q) *ᵥ t) t' := by rw [h y]
  rw [Matrix.sum_mulVec, Matrix.smul_mulVec, ht] at e2
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, e1] at e2
  have key : (stringThroughGen M K d sort pc FP T L *ᵥ fun p => x p.1 * t p.2) (t', y) =
      ∑ b, x b * (passageBlock (stringThroughGen M K d sort pc FP T L) y b *ᵥ t) t' := by
    simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [key, e2]
  exact mul_comm _ _

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer conj keep in
/-- **(PS3)**: a realisable orthogonal projection on a string that fixes a nonzero vector passing every padded string
unchanged commutes with the passages of the string through every padded string. -/
theorem stringNatural_projGen {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (her : StringRealisable M d L L e) (heh : eᴴ = e) (hei : e * e = e) {x₀ : stringWire d L → ℂ} (hx₀ : x₀ ≠ 0)
    (hfix : e *ᵥ x₀ = x₀)
    (hpu : ∀ T, PassesUnchanged (stringThroughGen M K d sort pc FP T L) (returning K sort pc (padded T)) x₀) :
    StringNaturalGen M K d sort pc FP L L e := fun T =>
  (keeps_padded_anchorGen (K := K) xfer conj keep (FP T) L her heh hei hx₀ hfix (hpu T)).symm

include xfer conj keep in
/-- **The maps of the kinds (PS1) to (PS3) commute with the passages** of the strings through every padded string, when
the passages of Lemma 15.26 do. -/
theorem QMapGen.stringNatural
    (hpass : ∀ i j : Bool, StringNaturalGen M K d sort pc FP [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j))
    {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ} (hf : QMapGen M K d sort pc FP L L' f) :
    StringNaturalGen M K d sort pc FP L L' f := by
  induction hf with
  | pass i j => exact hpass i j
  | mul b => exact stringNatural_mulGen (K := K) b
  | mulAdj b => exact stringNatural_adjointGen (K := K) (stringNatural_mulGen (K := K) b)
  | unit b => exact stringNatural_unitGen (K := K) b
  | unitAdj b => exact stringNatural_adjointGen (K := K) (stringNatural_unitGen (K := K) b)
  | cup b df => exact stringNatural_cupGen (K := K) b df
  | cupAdj b df => exact stringNatural_adjointGen (K := K) (stringNatural_cupGen (K := K) b df)
  | proj L e her heh hei hx =>
      obtain ⟨x₀, hx₀, hfix, hpu⟩ := hx
      exact stringNatural_projGen (K := K) xfer conj keep her heh hei hx₀ hfix fun T => hpu.atListGen (FP T)
  | id L => exact stringNatural_idGen (K := K) L
  | comp _ _ ih₁ ih₂ => exact stringNatural_compGen (K := K) ih₁ ih₂
  | juxt _ _ ih₁ ih₂ => exact stringNatural_juxtGen (K := K) ih₁ ih₂

omit xfer conj keep in
/-- **The cut passage of a string carries the vector `𝟙` across**: `∑_b B_{y b} = Q`. -/
theorem cutBlock_rowSumGen (T : List Bool) : ∀ (L : List FineLetter) (y : stringWire d L),
    ∑ b, cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) L y b =
      returning K sort pc (padded T)
  | [], y => by rw [Fintype.sum_unique, cutBlock_nil]
  | l :: L, y => by
      obtain ⟨⟨u, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = y := ⟨stringSplit d _ _ y, by simp⟩
      have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T l.1
      rw [stringWire_sum_cons]
      simp only [cutBlock_cons d _ _ (fun b => paddedFinePass_hermGen T b), ← Matrix.mul_sum, cutBlock_rowSumGen T L s]
      rw [← Finset.sum_mul, hc.2.2.2.2.1 u, (returning_proj_of_finePassesGen FP T).2]

omit xfer conj keep in
theorem anchorBlocks_onesGen (T : List Bool) (L : List FineLetter) :
    AnchorBlocksGen (K := K) (FP := FP) T L (fun _ => (1 : ℂ)) := by
  intro y
  simp only [one_smul]
  exact cutBlock_rowSumGen (K := K) T L y

omit xfer conj keep in
theorem anchorBlocks_cupGen (T : List Bool) (b dualFirst : Bool) :
    AnchorBlocksGen (K := K) (FP := FP) T [(b, dualFirst), (b, !dualFirst)] (fun y => strCup d b dualFirst y ()) := by
  intro y
  obtain ⟨⟨x1, w⟩, rfl⟩ : ∃ p, (stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm p = y :=
    ⟨stringSplit d _ _ y, by simp⟩
  obtain ⟨⟨x2, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, !dualFirst) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T b
  have hQ := (returning_proj_of_finePassesGen (K := K) FP T).2
  have hm : ∀ (y1 y2 : fineWire d b) (s1 : stringWire d []),
      strCup d b dualFirst ((stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm
        (y1, (stringSplit d (b, !dualFirst) []).symm (y2, s1))) () = if y1 = y2 then 1 else 0 := fun _ _ _ => rfl
  rw [stringWire_sum_cons]
  conv_lhs => enter [2, y1]; rw [stringWire_sum_cons]
  simp only [cutBlock_twoGen (FP := FP), Fintype.sum_unique, hm, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [← Matrix.mul_assoc, hc.2.2.2.1, ite_mul, zero_mul]
  by_cases h : x1 = x2
  · subst h
    simp only [if_true]
    rw [← Finset.sum_mul, hc.2.2.2.2.1 x1, hQ]
  · simp [h]

omit xfer conj keep in
theorem anchorBlocks_mapGen {T : List Bool} {L L' : List FineLetter} {x : stringWire d L → ℂ}
    {f : Matrix (stringWire d L') (stringWire d L) ℂ} (hx : AnchorBlocksGen (K := K) (FP := FP) T L x)
    (hf : StringNaturalGen M K d sort pc FP L L' f) : AnchorBlocksGen (K := K) (FP := FP) T L' (f *ᵥ x) := by
  rw [stringNatural_iffGen] at hf
  intro y
  set Q := returning K sort pc (padded T)
  set c := paddedFinePassGen M K d sort pc FP T
  calc ∑ b', (f *ᵥ x) b' • cutBlock d c Q L' y b'
      = ∑ b, x b • ∑ b', f b' b • cutBlock d c Q L' y b' := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = ∑ b, x b • ∑ a, f y a • cutBlock d c Q L a b :=
        Finset.sum_congr rfl fun b _ => by rw [hf T y b]
    _ = ∑ a, f y a • ∑ b, x b • cutBlock d c Q L a b := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = ∑ a, f y a • (x a • Q) := Finset.sum_congr rfl fun a _ => by rw [hx a]
    _ = (f *ᵥ x) y • Q := by
        simp only [smul_smul, ← Finset.sum_smul]
        rfl

omit xfer conj keep in
theorem anchorBlocks_juxtGen {T : List Bool} {L₁ L₂ : List FineLetter} {x₁ : stringWire d L₁ → ℂ}
    {x₂ : stringWire d L₂ → ℂ} (h₁ : AnchorBlocksGen (K := K) (FP := FP) T L₁ x₁) (h₂ : AnchorBlocksGen (K := K) (FP := FP) T L₂ x₂) :
    AnchorBlocksGen (K := K) (FP := FP) T (L₁ ++ L₂)
      (fun z => x₁ (stringAppendEquiv d L₁ L₂ z).1 * x₂ (stringAppendEquiv d L₁ L₂ z).2) := by
  intro y
  have hQ := returning_proj_of_finePassesGen (K := K) FP T
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T
  set c := paddedFinePassGen M K d sort pc FP T
  set Q := returning K sort pc (padded T)
  set e := stringAppendEquiv d L₁ L₂
  calc ∑ b, (x₁ (e b).1 * x₂ (e b).2) • cutBlock d c Q (L₁ ++ L₂) y b
      = (∑ b₁, x₁ b₁ • cutBlock d c Q L₁ (e y).1 b₁) * (∑ b₂, x₂ b₂ • cutBlock d c Q L₂ (e y).2 b₂) := by
        rw [sum_smul_mul_sum]
        rw [← e.sum_comp (fun p => (x₁ p.1 * x₂ p.2) • (cutBlock d c Q L₁ (e y).1 p.1 * cutBlock d c Q L₂ (e y).2 p.2))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [cutBlock_append c hc hQ L₁ L₂ y b]
    _ = (x₁ (e y).1 * x₂ (e y).2) • Q := by
        rw [h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, hQ.2, smul_smul]

include xfer conj keep in
/-- **Every vector of an anchor passes every padded string unchanged**, on the entries of the cut passages. -/
theorem AnchorVectorGen.anchorBlocks
    (hpass : ∀ i j : Bool, StringNaturalGen M K d sort pc FP [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j))
    {L : List FineLetter} {x : stringWire d L → ℂ} (hx : AnchorVectorGen M K d sort pc FP L x) (T : List Bool) :
    AnchorBlocksGen (K := K) (FP := FP) T L x := by
  induction hx with
  | ones L => exact anchorBlocks_onesGen (K := K) T L
  | cup b df => exact anchorBlocks_cupGen (K := K) T b df
  | map _ hf ih => exact anchorBlocks_mapGen (K := K) ih (QMapGen.stringNatural (K := K) xfer conj keep hpass hf)
  | juxt _ _ ih₁ ih₂ => exact anchorBlocks_juxtGen (K := K) ih₁ ih₂

include xfer conj keep in
/-- **The anchored projections commute with the passages** of the strings through every padded string. -/
theorem AnchoredGen.stringNatural
    (hpass : ∀ i j : Bool, StringNaturalGen M K d sort pc FP [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j))
    {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ} (he : AnchoredGen M K d sort pc FP L e) :
    StringNaturalGen M K d sort pc FP L L e := by
  obtain ⟨her, heh, hei, x₀, hx₀, hfix, hav⟩ := he
  exact stringNatural_projGen (K := K) xfer conj keep her heh hei hx₀ hfix fun T =>
    passesUnchanged_of_anchorBlocksGen (K := K) (AnchorVectorGen.anchorBlocks (K := K) xfer conj keep hpass hav T)

end SymPlGH.Paper.Section15Steps
