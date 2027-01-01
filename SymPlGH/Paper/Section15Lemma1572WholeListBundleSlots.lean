module

public import SymPlGH.Paper.Section15Lemma1572WholeListLegWords
public import SymPlGH.Paper.Section15Lemma1572WholeListRegroup
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly
public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Paper.Section15BundlesLegMates
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Odd.Fine.FrontPassage
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves
public import SymPlGH.Paper.Section15StepsBothSidesListPass

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: a word of legs passing a bundle

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. A word `u` in the leg letters passes a
bundle `X̲` back by `R̲_{X,T}^*`, `T` the string of legs of `u` (`slotWordPass`). This passage is made letter by letter
(`slotWordPass_tensor`, `slotWordPass_empty`, `slotWordPass_legWord`), and the pairs of coarse classes passing back
through a word and through the bundle satisfy the Yang–Baxter relation with it (`slotWordPass_halfBraid`): the
hypotheses of the regrouping of the presented passage (Lemma 15.17).

* `slotWordPass`, `bundlePassAdj_append`, `slotWordPass_tensor`, `slotWordPass_empty`, `slotWordPass_legWord`;
* `bundlePass_halfBraid`, `slotWordPass_halfBraid`: the Yang–Baxter relations.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.17, 15.57.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (slotPairsPass slotPairPass halfBraid_slotPairs_strand slotPairsPass_unitary)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

/-- **A word in the leg letters passing the bundle back**: `R̲_{X,T}^*`, `T` its string of legs, in the coordinates of
the word. -/
noncomputable abbrev slotWordPass (u : Word Bool) :
    Matrix (B.L × Fine.wordTy (fun _ : Bool => Fin q) u) (Fine.wordTy (fun _ : Bool => Fin q) u × B.L) ℂ :=
  ((bundlePassB M xfer roots conj keep positive d B (wordLegs u))ᴴ).submatrix (Prod.map id (wordLegsEquiv q u))
    (Prod.map (wordLegsEquiv q u) id)

/-- The bundle passes the strings of legs by unitaries (Lemma 15.57). -/
theorem bundlePassB_unitary (T : List Bool) :
    (bundlePassB M xfer roots conj keep positive d B T)ᴴ * bundlePassB M xfer roots conj keep positive d B T = 1 ∧
      bundlePassB M xfer roots conj keep positive d B T * (bundlePassB M xfer roots conj keep positive d B T)ᴴ = 1 :=
  (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).1.2.1 T

/-- The bundle passes a juxtaposition of strings as the first string, then the second (Lemma 15.57). -/
theorem bundlePassB_append (T T' : List Bool) :
    bundlePassB M xfer roots conj keep positive d B (T ++ T') = bundleAppendPass B.base T T' :=
  (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).1.2.2.2.1 T T'

/-- **A juxtaposition of strings passes the bundle back as the second string, then the first**, in any coordinates
of the two strings. -/
theorem bundlePassAdj_append (T T' : List Bool) {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U']
    [DecidableEq U'] (e₁ : U ≃ strType q T) (e₂ : U' ≃ strType q T') :
    ((bundlePassB M xfer roots conj keep positive d B (T ++ T'))ᴴ).submatrix
        (Prod.map id ((e₁.prodCongr e₂).trans (strAppendEquiv (q := q) T T').symm))
        (Prod.map ((e₁.prodCongr e₂).trans (strAppendEquiv (q := q) T T').symm) id) =
      successiveCablePassage (((bundlePassB M xfer roots conj keep positive d B T)ᴴ).submatrix (Prod.map id e₁)
          (Prod.map e₁ id))
        (((bundlePassB M xfer roots conj keep positive d B T')ᴴ).submatrix (Prod.map id e₂) (Prod.map e₂ id)) := by
  rw [bundlePassB_append]
  ext ⟨β, x, y⟩ ⟨⟨x', y'⟩, β'⟩
  simp only [Matrix.submatrix_apply, Prod.map, id, Matrix.conjTranspose_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply]
  rw [bundleAppendPass_apply]
  simp only [Equiv.apply_symm_apply, successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.submatrix_apply,
    Prod.map, id, Matrix.conjTranspose_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- **The passage of a juxtaposition of words is made word by word.** -/
theorem slotWordPass_tensor (u v : Word Bool) :
    slotWordPass M xfer roots conj keep positive d B (.tensor u v) =
      successiveCablePassage (slotWordPass M xfer roots conj keep positive d B u)
        (slotWordPass M xfer roots conj keep positive d B v) :=
  bundlePassAdj_append M xfer roots conj keep positive d B (wordLegs u) (wordLegs v) (wordLegsEquiv q u)
    (wordLegsEquiv q v)

/-- **The empty string passes the bundle literally.** -/
theorem slotWordPass_empty (a b : Fine.wordTy (fun _ : Bool => Fin q) Word.empty) :
    passageBlock (slotWordPass M xfer roots conj keep positive d B .empty) a b = 1 := by
  set Pm := bundlePassB M xfer roots conj keep positive d B [] with hPm
  set N : Matrix B.L B.L ℂ := Matrix.of fun l' l => Pm ((), l') (l, ()) with hN
  have happ := bundlePassB_append M xfer roots conj keep positive d B [] []
  have hNN : N = N * N := by
    ext l' l
    have e := congrFun (congrFun happ ((), l')) (l, ())
    rw [bundleAppendPass_apply] at e
    simp only [hN, Matrix.of_apply, Matrix.mul_apply]
    exact e.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hiso : Nᴴ * N = 1 := by
    have h := (bundlePassB_unitary M xfer roots conj keep positive d B []).1
    rw [← hPm] at h
    ext l l₂
    have e := congrFun (congrFun h (l, ())) (l₂, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at e
    rw [Fintype.sum_unique] at e
    simp only [hN, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    have e2 : (1 : Matrix (B.L × strType q []) (B.L × strType q []) ℂ) (l, ()) (l₂, ()) =
        if l = l₂ then 1 else 0 := by simp [Matrix.one_apply]
    exact e.trans e2
  have hN1 : N = 1 := by
    calc N = Nᴴ * N * N := by rw [hiso, Matrix.one_mul]
      _ = Nᴴ * (N * N) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [← hNN, hiso]
  ext β β'
  have e := congrFun (congrFun hN1 β') β
  simp only [hN, Matrix.of_apply] at e
  change star (Pm ((), β') (β, ())) = (1 : Matrix B.L B.L ℂ) β β'
  rw [e, Matrix.one_apply, Matrix.one_apply]
  by_cases h : β = β'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The word of a string of legs passes the bundle as the string**, in the coordinates of the word. -/
theorem slotWordPass_legWord : ∀ T : List Bool,
    slotWordPass M xfer roots conj keep positive d B (legWord T) =
      ((bundlePassB M xfer roots conj keep positive d B T)ᴴ).submatrix (Prod.map id (legWordEquiv q T))
        (Prod.map (legWordEquiv q T) id)
  | [] => rfl
  | b :: T => by
    change slotWordPass M xfer roots conj keep positive d B (.tensor (.letter b) (legWord T)) = _
    rw [slotWordPass_tensor, slotWordPass_legWord T]
    have e := bundlePassAdj_append M xfer roots conj keep positive d B [b] T (wordLegsEquiv q (.letter b))
      (legWordEquiv q T)
    have he : ((wordLegsEquiv q (.letter b)).prodCongr (legWordEquiv q T)).trans
        (strAppendEquiv (q := q) [b] T).symm = legWordEquiv q (b :: T) := by
      ext ⟨x, w⟩
      · rfl
    rw [he] at e
    exact e.symm

/-! ### The Yang–Baxter relations of the pairs, the words and the bundle -/

/-- **The coarse label wires, a string of legs and the bundle**: `R̲_{X,T}` intertwines the two orders of the coarse
label wire `b` passing the bundle and the string (Lemma 15.57, `bundlePass_hom`). -/
theorem bundlePass_halfBraid (T : List Bool) (b : Bool) :
    ProbeHalfBraid ((bundleCodeCarrier M xfer roots conj keep positive d B).pass b)
      (((shoreKindCharts M).strCarrier T).pass b) (bundlePassB M xfer roots conj keep positive d B T) :=
  probeHalfBraid_of_blocks _ _ _ fun a c => bundlePass_hom M xfer roots conj keep positive d B T b a c

/-- **The pairs passing back through a word and through the bundle** (the hypothesis of the regrouping). -/
theorem slotWordPass_halfBraid (u : Word Bool) (n : ℕ) :
    ProbeHalfBraid (slotPairsPass (Fine.wordCar (fun b => (shoreKindCharts M).legCarrier b) u) n)ᴴ
      (slotWordPass M xfer roots conj keep positive d B u)
      (slotPairsPass (bundleCodeCarrier M xfer roots conj keep positive d B) n) := by
  have hU := bundlePassB_unitary M xfer roots conj keep positive d B (wordLegs u)
  have h : ∀ b, ProbeHalfBraid ((Fine.wordCar (fun b => (shoreKindCharts M).legCarrier b) u).pass b)
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass b)
      (slotWordPass M xfer roots conj keep positive d B u) := by
    intro b
    have h0 := ((bundlePass_halfBraid M xfer roots conj keep positive d B (wordLegs u) b).rotate hU.1 hU.2)
    have h1 := probeHalfBraid_reindex (wordLegsEquiv q u) h0
    have he : (((shoreKindCharts M).strCarrier (wordLegs u)).pass b).submatrix (Prod.map (wordLegsEquiv q u) id)
        (Prod.map id (wordLegsEquiv q u)) = (Fine.wordCar (fun b => (shoreKindCharts M).legCarrier b) u).pass b := by
      ext ⟨x, a⟩ ⟨c, y⟩
      have e := congrFun (congrFun (wordCar_legCarrier_block (shoreKindCharts M) b u a c) x) y
      exact e.symm
    rw [he] at h1
    exact h1
  exact (halfBraid_slotPairs_strand _ _ _ h n).reversed (slotPairsPass_unitary _ n).1 (slotPairsPass_unitary _ n).2

/-! ### A bundle passing back through its realised string -/

section Algebra

variable {T L O W : Type} [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L] [Fintype O] [DecidableEq O]
  [Fintype W] [DecidableEq W]

/-- The reassociated passage `(R ⊗ 1)` of a strand through the first of two wires is unitary with `R`. -/
theorem reassoc_kron_one_unitary (Sm : Matrix (T × L) (L × T) ℂ) (h : Smᴴ * Sm = 1) :
    ((Sm ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc T L O).symm (Equiv.prodAssoc L T O).symm)ᴴ *
      (Sm ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc T L O).symm (Equiv.prodAssoc L T O).symm = 1 := by
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.one_kronecker_one, submatrix_one_equiv]

/-- **The strand passing back through `T` and `O` one after the other, read through the reassociations.** -/
theorem reassoc_pass_compress (Sm : Matrix (T × L) (L × T) ℂ) (τ : Matrix (L × O) (O × L) ℂ) (z : Matrix (T × O) W ℂ) :
    ((Sm ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc T L O).symm (Equiv.prodAssoc L T O).symm)ᴴ *
        (((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc T O L).symm id) =
      successiveCablePassage Smᴴ τ * (z ⊗ₖ (1 : Matrix L L ℂ)) := by
  ext ⟨β, t, o⟩ ⟨w, β'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.prodAssoc_symm_apply, id, successiveCablePassage, passageBlock]
  simp only [star_mul', star_ite, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  conv_lhs => enter [2, x1, 2, x2]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => enter [2, x1]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Algebra

section Slot

open SymPlGH.Evaluation.Odd.Codes (openedPassV)

variable (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

theorem framePassage_bundleSort_block {Y : Type} [Fintype Y] [DecidableEq Y] (V : (shoreFamily M).Carrier Y)
    (o o' : (shoreFamily M).Tup bundleSort) :
    passageBlock ((shoreFamily M).framePassage V bundleSort) o o' =
      passageBlock (V.pass false) (o 0) (o' 0) * passageBlock (V.pass true) (o 1) (o' 1) := by
  simp only [CodeFamily.framePassage, Opened.passageBlock_cablePass, Opened.cableBlocks, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rfl

/-- **The opened passage back through a bundle with a product is its pair, then its string of legs, passing back**:
`τ_X` and `R̲_{X,T}^*` one after the other. -/
theorem openedPassV_bundle (t : ι) :
    openedPassV (fun t => (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t))
        (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
        (bundleCodeCarrier M xfer roots conj keep positive d B) (slotWordPass M xfer roots conj keep positive d B) t =
      successiveCablePassage (bundleTauPair M xfer roots conj keep positive d B)
        (bundlePassB M xfer roots conj keep positive d B (bundleLegs M xfer roots conj keep positive d W t))ᴴ := by
  unfold openedPassV
  rw [slotWordPass_legWord]
  have hτ : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  rw [hτ]
  ext ⟨β, o, x⟩ ⟨⟨o', x'⟩, β'⟩
  simp only [Matrix.submatrix_apply, Prod.map, id, successiveCablePassage]
  have hb := framePassage_bundleSort_block M (bundleCodeCarrier M xfer roots conj keep positive d B) o o'
  rw [hb]
  rw [passageBlock_successiveCablePassage]
  have hs : ∀ (A : Matrix (B.L × strType q (bundleLegs M xfer roots conj keep positive d W t))
      (strType q (bundleLegs M xfer roots conj keep positive d W t) × B.L) ℂ) (y y' : _),
      passageBlock (A.submatrix (Prod.map id (legWordEquiv q (bundleLegs M xfer roots conj keep positive d W t)))
        (Prod.map (legWordEquiv q (bundleLegs M xfer roots conj keep positive d W t)) id))
        ((legWordEquiv q (bundleLegs M xfer roots conj keep positive d W t)).symm y)
        ((legWordEquiv q (bundleLegs M xfer roots conj keep positive d W t)).symm y') = passageBlock A y y' := by
    intro A y y'
    ext a b
    simp [passageBlock]
  simp only [bundleCellEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Prod.map]
  rw [hs]
  rfl

/-- **The Yang–Baxter relation of the pair, the string and the bundle, in passage form**:
`(τ_X ; R̲_{X,T}^*)` read through the passage `c` of the pair through the string. -/
theorem pairString_bundle_yb (T : List Bool) :
    successiveCablePassage (bundlePassB M xfer roots conj keep positive d B T)ᴴ
        (bundleTauPair M xfer roots conj keep positive d B) *
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort) *
        successiveCablePassage (bundleTauPair M xfer roots conj keep positive d B)
          (bundlePassB M xfer roots conj keep positive d B T)ᴴ := by
  have hU := bundlePassB_unitary M xfer roots conj keep positive d B T
  have hτ : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  have h0 : ProbeHalfBraid (bundleTauPair M xfer roots conj keep positive d B)
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)
      (bundlePassB M xfer roots conj keep positive d B T) := by
    refine probeHalfBraid_of_blocks _ _ _ fun a b => ?_
    have hh := Fine.framePassage_hom_block (bundlePass_hom M xfer roots conj keep positive d B T) bundleSort a b
    rw [passageBlock_framePassage_tensor, passageBlock_framePassage_tensor] at hh
    rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, hτ]
    exact hh
  exact (probeHalfBraid_iff_cableNatural _ _ _).mp (h0.rotate hU.1 hU.2)

/-- **(4a) The bundle passed back by a bundle with a product, read through the realisation of the latter**: the
passage `R̲_{W,X}` of the bundle `W` through `X̲` is natural for the normalized realisation `ν^{-1/2} ρ_W` of `W`,
with `X̲` passed back by the pair, then the string of legs of `W` (Lemma 15.57; paragraph *The projection rule with the
larger numbering* of Lemma 15.67). -/
theorem jointSlot_natural (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (t : ι) :
    MatrixPassNatural ((bundleJointCarrier lxfer W B).pass (Sum.inr t))
      (Codes.openedPassV
        (fun t => (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t))
        (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
        (bundleCodeCarrier M xfer roots conj keep positive d B) (slotWordPass M xfer roots conj keep positive d B) t)
      (bundleEmb M xfer roots conj keep positive d lxfer W t) := by
  rw [openedPassV_bundle]
  have hU := bundlePassB_unitary M xfer roots conj keep positive d B (bundleLegs M xfer roots conj keep positive d W t)
  have hYB := pairString_bundle_yb M xfer roots conj keep positive d B (bundleLegs M xfer roots conj keep positive d W t)
  have hct := bundleCross_compress_tau M xfer roots conj keep positive d B (W t).B lxfer
  have hXu := Corner.bundleCross_unitary M xfer roots conj keep positive d B (W t).B lxfer
  have hinv := Corner.bundleCross_inverse M xfer roots conj keep positive d B (W t).B lxfer
  have hcu := framePassage_unitary (shoreFamily M) bundleSort
    ((shoreKindCharts M).strCarrier (bundleLegs M xfer roots conj keep positive d W t))
  have hH := reassoc_kron_one_unitary (O := (shoreFamily M).Tup bundleSort)
    (bundlePassB M xfer roots conj keep positive d B (bundleLegs M xfer roots conj keep positive d W t)) hU.1
  set T := bundleLegs M xfer roots conj keep positive d W t with hT
  set Sm := bundlePassB M xfer roots conj keep positive d B T with hSm
  set τ := bundleTauPair M xfer roots conj keep positive d B with hτ
  set c := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort with hc
  set ρ := bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii with hρ
  set Xc := bundleCross M xfer roots conj keep positive d B (W t).B with hXc
  have hp : bundleCross M xfer roots conj keep positive d (W t).B B = Xcᴴ := by
    calc bundleCross M xfer roots conj keep positive d (W t).B B
        = bundleCross M xfer roots conj keep positive d (W t).B B * (Xc * Xcᴴ) := by rw [hXu.2, Matrix.mul_one]
      _ = Xcᴴ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  -- the compression of `R̲_{X,W}` read through `z = c ρ`, back through the realisation
  have hz : successiveCablePassage Smᴴ τ * ((c * ρ) ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ (c * ρ)) * Xcᴴ := by
    rw [← reassoc_pass_compress]
    have e1 := congrArg (fun Z => Z * Xcᴴ) hct
    simp only at e1
    rw [Matrix.mul_assoc _ Xc, hXu.2, Matrix.mul_one] at e1
    erw [e1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hH, Matrix.one_mul]
  have hzl : (c * ρ) ⊗ₖ (1 : Matrix B.L B.L ℂ) = (c ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (ρ ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hzr : (1 : Matrix B.L B.L ℂ) ⊗ₖ (c * ρ) = ((1 : Matrix B.L B.L ℂ) ⊗ₖ c) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ ρ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hρn : successiveCablePassage τ Smᴴ * (ρ ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ ρ) * Xcᴴ := by
    have e2 : ((1 : Matrix B.L B.L ℂ) ⊗ₖ c) * (successiveCablePassage τ Smᴴ * (ρ ⊗ₖ (1 : Matrix B.L B.L ℂ))) =
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ c) * (((1 : Matrix B.L B.L ℂ) ⊗ₖ ρ) * Xcᴴ) := by
      rw [← Matrix.mul_assoc, ← hYB, Matrix.mul_assoc, ← hzl, hz, hzr, Matrix.mul_assoc]
    have hcc : ((1 : Matrix B.L B.L ℂ) ⊗ₖ cᴴ) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ c) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hcu.2, Matrix.one_kronecker_one]
    have e3 := congrArg (fun Z => ((1 : Matrix B.L B.L ℂ) ⊗ₖ cᴴ) * Z) e2
    simp only [← Matrix.mul_assoc, hcc, Matrix.one_mul] at e3
    simpa only [Matrix.mul_assoc] using e3
  have hpass : (bundleJointCarrier lxfer W B).pass (Sum.inr t) = Xcᴴ := hp
  unfold MatrixPassNatural
  rw [hpass]
  unfold bundleEmb
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ hρn


end Slot

end SymPlGH.Paper.Section15Steps
