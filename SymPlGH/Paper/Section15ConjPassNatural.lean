module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Host
public import SymPlGH.Paper.Section15ConjGradeZero

/-!
# The conjugate passages commute with the passages of the strings (Lemma 13.9)

The conjugate `ū` of the passage of Lemma 15.26 is a realisable unitary with the copying laws and the units of a
passage between label wires (its conjugates, the coordinates being real). By Lemma 13.9 (five wires) the passages of
the fine classes of two sides through a string, realisable on the range of a realisable projection with a common
nonzero transparent vector, satisfy the Yang–Baxter relation with `ū`; hence the generator `passConj` of
`FineMapC` commutes with the passages of the strings through every padded string (15.passingnat), for the passages
of Lemma 15.39.

* `matrixPassNatural_map_conj`, `probeExchangeUnits_map_conj`, `successiveCablePassage_map_conj`;
* `finePassesConj_braid_sides`: the half-braid of `ū`, `c_i`, `c_j`;
* `stringNatural_passConj_of_braid`, **`Corner.stringNatural_passConj_bothSides`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Decision.Spaces.Pair (isoMat isoMat_spec)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

local notation "χ" => starRingEnd ℂ

section Generic

variable {Y U V S' : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype S'] [DecidableEq S']

theorem successiveCablePassage_map_conj (l : Matrix (Y × U) (U × Y) ℂ) (r : Matrix (Y × S') (S' × Y) ℂ) :
    (successiveCablePassage l r).map χ = successiveCablePassage (l.map χ) (r.map χ) := by
  ext a b
  simp only [successiveCablePassage, passageBlock, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem matrixPassNatural_map_conj {src : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ}
    {E : Matrix V U ℂ} (h : MatrixPassNatural src tgt E) (hE : E.map χ = E) :
    MatrixPassNatural (src.map χ) (tgt.map χ) E := by
  have k := congrArg (fun A => A.map χ) h
  simp only [Matrix.map_mul, kron_map_conj, one_map_conj, hE] at k
  exact k

theorem probeExchangeUnits_map_conj {C : Matrix (U × V) (V × U) ℂ} (h : ProbeExchangeUnits C) :
    ProbeExchangeUnits (C.map χ) := by
  constructor
  · intro u v b
    have k := congrArg star (h.first u v b)
    simp only [star_sum] at k
    simp only [Matrix.map_apply, starRingEnd_apply]
    rw [k]; split_ifs <;> simp
  · intro u v a
    have k := congrArg star (h.second u v a)
    simp only [star_sum] at k
    simp only [Matrix.map_apply, starRingEnd_apply]
    rw [k]; split_ifs <;> simp

theorem coordinateCopy_adj_map_conj : ((coordinateCopy (C := U))ᴴ).map χ = (coordinateCopy (C := U))ᴴ := by
  rw [conjTranspose_map_conj, coordinateCopy_map_conj]

theorem unitary_map_conj {C : Matrix (U × V) (V × U) ℂ} (h : Cᴴ * C = 1) : (C.map χ)ᴴ * C.map χ = 1 := by
  rw [← conjTranspose_map_conj, ← Matrix.map_mul, h, one_map_conj]

theorem counitary_map_conj {C : Matrix (U × V) (V × U) ℂ} (h : C * Cᴴ = 1) : C.map χ * (C.map χ)ᴴ = 1 := by
  rw [← conjTranspose_map_conj, ← Matrix.map_mul, h, one_map_conj]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer conj keep in
/-- **The Yang–Baxter relation of the fine passages of two sides through a string with the conjugate passage**
(Lemma 13.9): passages `c_b` of the fine classes of both sides through a wire `Y`, realisable, on the range of a
realisable orthogonal projection `Q`, with a common nonzero transparent vector `v = Q v`, satisfy the half-braid
relation with the conjugate `ū` of the passage of Lemma 15.26. -/
theorem finePassesConj_braid_sides (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left)
    (i j : Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (H : WordChart (FramedCyclicPresentation.localPalette D period) Y)
    {Q : Matrix Y Y ℂ} (hQ : H.Realisable H Q) (Qh : Qᴴ = Q) (Qi : Q * Q = Q)
    (c : ∀ b : Bool, Matrix (Y × fineWire d b) (fineWire d b × Y) ℂ) (hc : ∀ b, PassageOnRange Q (c b))
    (real : ∀ b, (H.tensor (fineWordSide M d b)).Realisable ((fineWordSide M d b).tensor H) (c b)ᴴ)
    (v : Y → ℂ) (hv : Q *ᵥ v = v) (hv0 : v ≠ 0) (t : ∀ b, Transparent (c b) v) :
    ProbeHalfBraid ((finePass d i j).map χ) (c i) (c j) := by
  have := M.nonemptyT
  obtain ⟨hJ1, hJ2⟩ := isoMat_spec Qh Qi
  set J := isoMat Q with hJdef
  have proj : J * Jᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank H.side H.side
      H.current H.current H.chart H.chart := by
    rw [hJ2]; exact hQ
  have hH : (H.chart * J)ᴴ * (H.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ H.chart, H.iso, Matrix.one_mul, hJ1]
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  have h_lq : PassageOnRange (J * Jᴴ) (c i) := by rw [hJ2]; exact hc i
  have h_rq : PassageOnRange (J * Jᴴ) (c j) := by rw [hJ2]; exact hc j
  have magU := restrict_magic_of_onRange hJ1 h_lq
  have magV := restrict_magic_of_onRange hJ1 h_rq
  have hseedQ : J *ᵥ (Jᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hJ2, hv]
  have live : Jᴴ *ᵥ v ≠ 0 := by
    intro h; apply hv0; rw [← hseedQ, h, Matrix.mulVec_zero]
  have pointU : ∀ k, passageBlock (restrictBetweenCurrentCharts J J (c i)) k k *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v := by
    intro k
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, t i k k]
    simp
  have pointV : ∀ k, passageBlock (restrictBetweenCurrentCharts J J (c j)) k k *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v := by
    intro k
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, t j k k]
    simp
  have mem : ∀ b, c b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fineWordSide M d b).side H.side) (Fin.append H.side (fineWordSide M d b).side)
      (Fin.append (fineWordSide M d b).current H.current)
      (Fin.append H.current (fineWordSide M d b).current)
      (orderedProductChart (fineWordSide M d b).chart H.chart)
      (orderedProductChart H.chart (fineWordSide M d b).chart) := by
    intro b
    have h := WordChart.Realisable.adjoint C conj keep (real b)
    unfold WordChart.Realisable at h
    rw [Corner.wordChart_tensor_chart, Corner.wordChart_tensor_chart] at h
    rw [← Matrix.conjTranspose_conjTranspose (c b)]
    exact h
  have nativeC0 := (d.F.exchange i j).mem_currentCodeMapBank
  rw [SymPlGH.finAppend_zero_zero] at nativeC0
  have nativeCc := M.X.palette.currentCodeMapBank_conjugate M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left
    M.X.right nativeC0
  simp only [neg_zero] at nativeCc
  rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.map_conj_orderedProductChart,
    SymPlGH.Evaluation.Odd.Fine.FineCodeData.map_conj_orderedProductChart,
    SymPlGH.Evaluation.Odd.Fine.FineCodeData.chart_map_conj,
    SymPlGH.Evaluation.Odd.Fine.FineCodeData.chart_map_conj] at nativeCc
  have nativeC' := fineToLocal_zero xfer nativeCc
  rw [← append_zero_currents (R := FramedCyclicPresentation.localPalette D period) 1 1] at nativeC'
  have copyA := fineToLocal_zero xfer (by
    have h := d.F.copy i
    rw [SymPlGH.finAppend_zero_zero] at h
    exact h)
  have copyB := fineToLocal_zero xfer (by
    have h := d.F.copy j
    rw [SymPlGH.finAppend_zero_zero] at h
    exact h)
  rw [← append_zero_currents (R := FramedCyclicPresentation.localPalette D period) 1 1] at copyA copyB
  have cL : MatrixPassNatural (successiveCablePassage ((d.F.exchange i j).exchange.map χ)
      ((d.F.exchange i j).exchange.map χ)) ((d.F.exchange i j).exchange.map χ) (coordinateCopy (C := fineWire d i))ᴴ := by
    have k := matrixPassNatural_map_conj (d.F.exchange i j).copyLeft coordinateCopy_adj_map_conj
    rwa [successiveCablePassage_map_conj] at k
  have cR : MatrixPassNatural (successiveCablePassage (secondProbeExchange ((d.F.exchange i j).exchange.map χ))
      (secondProbeExchange ((d.F.exchange i j).exchange.map χ)))
      (secondProbeExchange ((d.F.exchange i j).exchange.map χ)) (coordinateCopy (C := fineWire d j))ᴴ := by
    have k := matrixPassNatural_map_conj (d.F.exchange i j).copyRight coordinateCopy_adj_map_conj
    rwa [successiveCablePassage_map_conj] at k
  have braid := (FramedCyclicPresentation.localPalette D period).probeHalfBraid_of_currentHost
    (d.F.isometry i) (d.F.isometry j) hH ((d.F.exchange i j).exchange.map χ)
    (restrictBetweenCurrentCharts J J (c i)) (restrictBetweenCurrentCharts J J (c j))
    (unitary_map_conj (d.F.exchange i j).iso) (counitary_map_conj (d.F.exchange i j).coiso)
    magU.unitary.2 magV.unitary.2 cL cR
    ((matrixPassNatural_copyProduct_iff _).mpr magU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr magV.rowProduct)
    (probeExchangeUnits_map_conj (d.F.exchange i j).units) (Jᴴ *ᵥ v) live pointU pointV nativeC'
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d.F.isometry i) H.iso J (c i) (fineToLocal_zero xfer (d.F.wire i)) proj (mem i))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d.F.isometry j) H.iso J (c j) (fineToLocal_zero xfer (d.F.wire j)) proj (mem j))
    copyA copyB (fineToLocal_zero xfer (d.F.wire i)) (fineToLocal_zero xfer (d.F.wire j))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire proj)
    Mi.placement Mi.edge Mi.left Mi.right conj keep (C.finite_markedRays_of_rawType finite _)
  exact ProbeHalfBraid.unrestrict hJ1
    (fun a b => ((h_lq.2.2.1 a b).1).trans ((h_lq.2.2.1 a b).2).symm) (fun a b => h_rq.2.2.1 a b) braid

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Letters

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The conjugate passage commutes with the passages of the strings** when it satisfies the Yang–Baxter relation
with the passages of the fine classes through every padded string. -/
theorem stringNatural_passConj_of_braid (i j : Bool)
    (h : ∀ T : List Bool, ProbeHalfBraid ((finePass d i j).map (starRingEnd ℂ)) (paddedFinePass M d sort pc FP T i)
      (paddedFinePass M d sort pc FP T j)) :
    StringNatural M d sort pc FP [(i, false), (j, false)] [(j, false), (i, false)]
      ((strPass d i j).map (starRingEnd ℂ)) := by
  rw [stringNatural_iff]
  intro T a' bb
  obtain ⟨⟨y1, w⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) [(i, false)]).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨y2, s⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  obtain ⟨⟨u1, w'⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) [(j, false)]).symm p = bb := ⟨stringSplit d _ _ bb, by simp⟩
  obtain ⟨⟨u2, t⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) []).symm p = w' := ⟨stringSplit d _ _ w', by simp⟩
  have hb := h T u1 y2 u2 y1
  have hm : ∀ (z1 : fineWire d j) (z2 : fineWire d i) (x1 : fineWire d i) (x2 : fineWire d j)
      (s1 s2 : stringWire d []),
      (strPass d i j).map (starRingEnd ℂ)
        ((stringSplit d (j, false) [(i, false)]).symm (z1, (stringSplit d (i, false) []).symm (z2, s1)))
        ((stringSplit d (i, false) [(j, false)]).symm (x1, (stringSplit d (j, false) []).symm (x2, s2))) =
        (finePass d i j).map (starRingEnd ℂ) (z1, z2) (x1, x2) := fun _ _ _ _ _ _ => rfl
  rw [stringWire_sum_cons, stringWire_sum_cons]
  conv_lhs => enter [2, z1]; rw [stringWire_sum_cons]
  conv_rhs => enter [2, x1]; rw [stringWire_sum_cons]
  simp only [cutBlock_two (FP := FP), Fintype.sum_unique, hm]
  simp only [Fintype.sum_prod_type] at hb
  have e1 : ∀ (A : Matrix _ _ ℂ) (c : ℂ) (B : Matrix _ _ ℂ), c • (A * (B * returning (shoreKindCharts M) sort pc (padded T))) =
      (c • (A * B)) * returning (shoreKindCharts M) sort pc (padded T) := fun A c B => by
    rw [smul_mul_assoc, Matrix.mul_assoc]
  simp only [e1, ← Finset.sum_mul]
  rw [hb]

end Letters

section Host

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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

/-- **The conjugate passage commutes with the passages of Lemma 15.39 through every padded string** (15.passingnat
for the generator `passConj` of `FineMapC`, Lemma 15.66). -/
theorem Corner.stringNatural_passConj_bothSides {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (i j : Bool) :
    StringNatural M d sort pc (fun T => Corner.bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T))
      [(i, false), (j, false)] [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ)) := by
  refine stringNatural_passConj_of_braid i j fun T => ?_
  set W := Corner.bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T)
  refine finePassesConj_braid_sides M xfer conj keep d i j
    (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded T)))
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
    (returning_herm M hpc (padded T)) (returning_idem' M hpc (padded T)) (fun b => finePassOf W b) ?_ ?_
    W.seed W.seed_mem W.seed_ne ?_
  · intro b; cases b
    · exact W.onRangeL
    · exact W.onRangeR
  · intro b; cases b
    · exact W.realL
    · exact W.realR
  · intro b; cases b
    · exact W.seed_transparentL
    · exact W.seed_transparentR

end Host

end SymPlGH.Paper.Section15Steps
