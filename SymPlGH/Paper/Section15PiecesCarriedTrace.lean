module

public import SymPlGH.Paper.Section15PiecesGram
public import SymPlGH.Paper.Section15PiecesPartialTraceLeft
public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15BundlesPassSplit
public import SymPlGH.Paper.Section15CentreRightInsertion
public import SymPlGH.Paper.Section15CentreLiftTraceSides
public import SymPlGH.Paper.Section15CentreLiftLegCut
public import SymPlGH.Paper.Section15CentreLiftJunctionLocal

/-!
# Lemma 15.17(b), Step 6: the trace form of the carried fibres is `d` times an idempotent

Paper: Lemma 15.17(b), Step 6 (the two forms on the centre are one; the other end projection).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

namespace FrobCode

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Matrix Y (K.H × Y) ℂ}

/-- The trace of a product of two slices: `tr(ρ_b ρ_i) = Σ_g m(g | b, i) tr ρ_g`. -/
theorem PlaceAction.trace_slice_mul (hρ : K.PlaceAction ρ) (b i : K.H) :
    (placeSlice ρ b * placeSlice ρ i).trace = ∑ g, K.m g (b, i) * (placeSlice ρ g).trace := by
  rw [hρ.mul, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]

/-- The trace of an adjoint slice: `tr ρ_bᴴ = Σ_c cup(b, c) tr ρ_c`. -/
theorem PlaceAction.trace_slice_adj (hρ : K.PlaceAction ρ) (b : K.H) :
    star (placeSlice ρ b).trace = ∑ c, K.cup b c * (placeSlice ρ c).trace := by
  rw [← Matrix.trace_conjTranspose, hρ.dagger, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]

/-- The Gram of the slices against the unit: `Σ_j Gr(i, j) η_j = tr ρ_iᴴ`. -/
theorem PlaceAction.famGram_mul_unit (hρ : K.PlaceAction ρ) (i : K.H) :
    ∑ j, famGram (placeSlice ρ) i j * K.η j () = star (placeSlice ρ i).trace := by
  have e : (placeSlice ρ i)ᴴ * (∑ j, K.η j () • placeSlice ρ j) = (placeSlice ρ i)ᴴ := by
    rw [hρ.unit, Matrix.mul_one]
  rw [← Matrix.trace_conjTranspose, ← e, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, famGram, mul_comm]

/-- A slice as a combination of the adjoint slices: `tr(ρ_b ρ_i) = Σ_c conj cup(b, c) Gr(c, i)`. -/
theorem PlaceAction.trace_slice_mul_eq_gram (hρ : K.PlaceAction ρ) (b i : K.H) :
    (placeSlice ρ b * placeSlice ρ i).trace = ∑ c, star (K.cup b c) * famGram (placeSlice ρ) c i := by
  have e : placeSlice ρ b = ∑ c, star (K.cup b c) • (placeSlice ρ c)ᴴ := by
    have h := congrArg Matrix.conjTranspose (hρ.dagger b)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.conjTranspose_smul]
  rw [e, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, famGram]

/-- **The trace form of a dagger action is `d` times an idempotent when its Gram is `d` times one** (Lemma 15.17(b),
Step 6): for `Gr = d Π` with `Π² = Π` and `d` real, the vector `h_b = tr ρ_bᴴ` satisfies `m(h ⊗ h) = d h`. -/
theorem PlaceAction.sum_m_traceAdj_mul_self (hρ : K.PlaceAction ρ) {d : ℂ} (hd : star d = d)
    {Pm : Matrix K.H K.H ℂ} (hPm : Pm * Pm = Pm) (hg : famGram (placeSlice ρ) = d • Pm) (b : K.H) :
    ∑ x, ∑ y, K.m b (x, y) * ((placeSlice ρ x)ᴴ).trace * ((placeSlice ρ y)ᴴ).trace =
      d * ((placeSlice ρ b)ᴴ).trace := by
  set t : K.H → ℂ := fun x => (placeSlice ρ x).trace with ht
  set G := famGram (placeSlice ρ) with hG
  have hGG : ∀ c j, ∑ i, G c i * G i j = d * G c j := by
    intro c j
    have e : G * G = d • G := by
      show famGram (placeSlice ρ) * famGram (placeSlice ρ) = d • famGram (placeSlice ρ)
      rw [← hG, hg, Matrix.smul_mul, Matrix.mul_smul, hPm]
    have := congrFun (congrFun e c) j
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using this
  have hGu : ∀ i, ∑ j, G i j * K.η j () = star (t i) := fun i => hρ.famGram_mul_unit i
  have hstar : star (∑ x, ∑ y, K.m b (x, y) * ((placeSlice ρ x)ᴴ).trace * ((placeSlice ρ y)ᴴ).trace) = d * t b := by
    calc star (∑ x, ∑ y, K.m b (x, y) * ((placeSlice ρ x)ᴴ).trace * ((placeSlice ρ y)ᴴ).trace)
        = ∑ x, ∑ y, (∑ i, K.m x (b, i) * K.cup i y) * t x * t y := by
          simp only [star_sum, star_mul', Matrix.trace_conjTranspose, star_star, K.star_m_apply, ht]
      _ = ∑ x, ∑ y, ∑ i, K.m x (b, i) * K.cup i y * t x * t y := by
          simp only [Finset.sum_mul]
      _ = ∑ x, ∑ i, ∑ y, K.m x (b, i) * K.cup i y * t x * t y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, K.m x (b, i) * K.cup i y * t x * t y := Finset.sum_comm
      _ = ∑ i, (∑ x, K.m x (b, i) * t x) * (∑ y, K.cup i y * t y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ i, (∑ c, star (K.cup b c) * G c i) * star (t i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hρ.trace_slice_mul, hρ.trace_slice_mul_eq_gram, hρ.trace_slice_adj]
      _ = ∑ c, star (K.cup b c) * ∑ i, G c i * ∑ j, G i j * K.η j () := by
          simp only [hGu, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ c, star (K.cup b c) * (d * ∑ j, G c j * K.η j ()) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          simp only [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, hGG]
      _ = d * star (∑ c, K.cup b c * t c) := by
          simp only [hGu, star_sum, star_mul', Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = d * t b := by rw [← hρ.trace_slice_adj, star_star]
  have := congrArg star hstar
  rw [star_star, star_mul', hd] at this
  rw [this, Matrix.trace_conjTranspose]

end FrobCode

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

section Square

variable {HJ HZ : Type} [Fintype HJ] [DecidableEq HJ] [Fintype HZ] [DecidableEq HZ]

/-- The square of a vector for a product: `m(v ⊗ v)`. -/
def prodSq {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (v : H → ℂ) : H → ℂ :=
  fun b => ∑ x, ∑ y, m b (x, y) * v x * v y

theorem prodSq_eq {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (v : H → ℂ) :
    prodSq m v = m *ᵥ fun p => v p.1 * v p.2 := by
  funext b
  simp only [prodSq, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc]

theorem kronecker_mulVec_tensor (f : Matrix HJ HZ ℂ) (w : HZ → ℂ) :
    (f ⊗ₖ f) *ᵥ (fun p : HZ × HZ => w p.1 * w p.2) = fun p => (f *ᵥ w) p.1 * (f *ᵥ w) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A homomorphism of products carries squares to squares**: `m_J(f v ⊗ f v) = f m_Z(v ⊗ v)`. -/
theorem prodSq_hom (mJ : Matrix HJ (HJ × HJ) ℂ) (mZ : Matrix HZ (HZ × HZ) ℂ) (f : Matrix HJ HZ ℂ)
    (hf : f * mZ = mJ * (f ⊗ₖ f)) (w : HZ → ℂ) : prodSq mJ (f *ᵥ w) = f *ᵥ prodSq mZ w := by
  rw [prodSq_eq, prodSq_eq, ← kronecker_mulVec_tensor, Matrix.mulVec_mulVec, ← hf, ← Matrix.mulVec_mulVec]

/-- A map with Gram `c ≠ 0` is injective on vectors. -/
theorem eq_of_gram_mulVec {f : Matrix HJ HZ ℂ} {c : ℂ} (hc : c ≠ 0) (hff : HMul.hMul fᴴ f = c • (1 : Matrix HZ HZ ℂ))
    {v v' : HZ → ℂ} (h : f *ᵥ v = f *ᵥ v') : v = v' := by
  have e := congrArg (fun u => fᴴ *ᵥ u) h
  simp only [Matrix.mulVec_mulVec, hff, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  exact smul_right_injective _ hc e

/-- **Two insertions of the centre carry its idempotents alike** (Lemma 15.17(b), Step 6, the other end projection):
if `f`, `g` are homomorphisms of the products, `f` has Gram `c ≠ 0` and `m_J(f w ⊗ f w) = d f w`, then
`m_J(g w ⊗ g w) = d g w`. -/
theorem prodSq_right_of_left (mJ : Matrix HJ (HJ × HJ) ℂ) (mZ : Matrix HZ (HZ × HZ) ℂ) {f g : Matrix HJ HZ ℂ}
    (hf : f * mZ = mJ * (f ⊗ₖ f)) (hg : g * mZ = mJ * (g ⊗ₖ g)) {c : ℂ} (hc : c ≠ 0)
    (hff : HMul.hMul fᴴ f = c • (1 : Matrix HZ HZ ℂ)) (w : HZ → ℂ) {d : ℂ}
    (hh : prodSq mJ (f *ᵥ w) = d • (f *ᵥ w)) : prodSq mJ (g *ᵥ w) = d • (g *ᵥ w) := by
  have hZ : prodSq mZ w = d • w := by
    refine eq_of_gram_mulVec hc hff ?_
    rw [← prodSq_hom mJ mZ f hf, hh, Matrix.mulVec_smul]
  rw [prodSq_hom mJ mZ g hg, hZ, Matrix.mulVec_smul]

end Square

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker


section JunctionSum

variable {n L G X : Type} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X]

/-- The trace form of the carried fibres as a partial trace: `h′_a = Σ_{y′, h, y} c(y′, a; h, y) conj ρ(y′; h, y)`. -/
theorem carriedTrace_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] (V : F.Carrier Y) {s : σ} (ρ : Matrix Y ((F.code s).H × Y) ℂ) (a : (F.code s).H) :
    FrobCodeFamily.Coords.FrameResolution.carriedTrace V ρ a =
      ∑ y', ∑ h, ∑ y, V.pass s (y', a) (h, y) * star (ρ y' (h, y)) := by
  simp only [FrobCodeFamily.Coords.FrameResolution.carriedTrace, ComplexRecordData.carriedFibre,
    ComplexRecordData.codeBlock, Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, placeSlice, Matrix.submatrix_apply, id]

/-- **The junction sum** (the algebra of `υ′ = υ c^*`): for a passage `c` through `Vᵛ V` that is made letter by
letter, `c = (1 ⊗ R_V)(R_{Vᵛ} ⊗ 1)`, and an action `ρ = s Σ Λ ⊗ A` whose lift passes `Vᵛ` by `Λ`, the partial trace
`Σ c conj ρ` is `Σ R_V conj(s Σ (Λ R_{Vᵛ}^*) A)`. -/
theorem junction_sum (c : Matrix ((n × (n × Unit)) × L) (L × (n × (n × Unit))) ℂ)
    (Rf : Matrix ((n × Unit) × L) (L × (n × Unit)) ℂ) (Rt : Matrix ((n × Unit) × L) (L × (n × Unit)) ℂ)
    (hc : ∀ v₁ v₂ w₁ w₂ a l, c ((v₁, (v₂, ())), a) (l, (w₁, (w₂, ()))) =
      ∑ m, Rf ((v₁, ()), m) (l, (w₁, ())) * Rt ((v₂, ()), a) (m, (w₂, ())))
    (ρ : Matrix (n × (n × Unit)) (L × (n × (n × Unit))) ℂ) (sc : ℂ)
    (Λ : Matrix ((G × (n × Unit)) × X) (L × (n × Unit)) ℂ) (A : X → Matrix (n × n) (n × n) ℂ)
    (hρ : ∀ v₁ v₂ l w₁ w₂, ρ (v₁, (v₂, ())) (l, (w₁, (w₂, ()))) =
      sc * ∑ g, ∑ c, ∑ x, Λ ((g, (c, ())), x) (l, (w₁, ())) * A x (v₁, v₂) (c, w₂)) (a : L) :
    ∑ y', ∑ h, ∑ y, c (y', a) (h, y) * star (ρ y' (h, y)) =
      ∑ v₁, ∑ v₂, ∑ w₂, ∑ m, Rt ((v₂, ()), a) (m, (w₂, ())) *
        star (sc * ∑ g, ∑ c, ∑ x, (Λ * Rfᴴ) ((g, (c, ())), x) ((v₁, ()), m) * A x (v₁, v₂) (c, w₂)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, hc, hρ]
  refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_unique, star_mul',
    star_sum, star_star, Finset.mul_sum, Finset.sum_mul]
  simp only [← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv
    { toFun := fun x => (x.2.2.1, x.2.2.2.2.2.2, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.1, x.2.1)
      invFun := fun y => (y.2.2.2.2.2.1, y.2.2.2.2.2.2, y.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  have hu : (default : Unit) = () := rfl
  rw [hu]
  ring

end JunctionSum


section LetterCut

variable {G : Type} [Fintype G] [DecidableEq G] {q : ℕ}

/-- **The left action of a matrix `A` on the letter `V` of `M`**, the identity on the lists:
`λ(A)((g, i), (g, j)) = A(i, j)`. -/
def vLegAct (A : Matrix (Fin q) (Fin q) ℂ) : Matrix (G × strType q [true]) (G × strType q [true]) ℂ :=
  Matrix.of fun o i => if o.1 = i.1 then A o.2.1 i.2.1 else 0

/-- **The letters acting on `V` commute with an action on the lists alone**: `(L ⊗ 1) λ(A) = λ(A) (L ⊗ 1)`; in
particular with the left action `l(p_c)` of the place. -/
theorem kron_one_comm_vLegAct (Lm : Matrix G G ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    (Lm ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) * vLegAct A =
      vLegAct A * (Lm ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) := by
  ext ⟨g, ⟨i, ⟨⟩⟩⟩ ⟨g', ⟨j, ⟨⟩⟩⟩
  simp only [Matrix.mul_apply, vLegAct, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- **The letters acting on `Vᵛ` commute with an action on the lists alone**: `(L ⊗ 1) ρ(A) = ρ(A) (L ⊗ 1)`. -/
theorem kron_one_comm_vdualAct (Lm : Matrix G G ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    (Lm ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) * vdualAct A =
      vdualAct A * (Lm ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) := by
  ext ⟨g, ⟨i, ⟨⟩⟩⟩ ⟨g', ⟨j, ⟨⟩⟩⟩
  simp only [Matrix.mul_apply, vdualAct, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

end LetterCut

section LetterCutPlace

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {d : FineCodeData M.X S.charts.right S.charts.left} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

/-- **The letters acting on `Vᵛ` commute with the cut `Q_W = l(p_c) r(p_c)` of `H`** (Lemma 15.61). -/
theorem loopHatH_comm_returning (hpc : IsPlace M bundleSort pc) (b : Bool) (w : stringWire d (loopWord b)) :
    returning (shoreKindCharts M) bundleSort pc [false] * loopHatH d b w =
      loopHatH d b w * returning (shoreKindCharts M) bundleSort pc [false] := by
  unfold returning returnProj
  rw [Matrix.mul_assoc]
  erw [loopHatH_comm_legHs hpc b w]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  exact kron_one_comm_vdualAct _ _


theorem vLegAct_eq_kron (A : Matrix (Fin q) (Fin q) ℂ) :
    vLegAct (G := CodeFamily.Tup (shoreFamily M) bundleSort) A =
      (1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort) (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ) ⊗ₖ
        vM A := by
  ext o i
  simp only [vLegAct, vM, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The left action of a letter on `V` commutes with the right action of a point of the lists at a distinguished
class (the `M`-side of Lemma 15.61). -/
theorem loopHatM_comm_slot (b : Bool) (w : stringWire d (loopWord b)) (k : Fin 2)
    (x : (shoreFamily M).X (bundleSort k))
    (hx : (bundleSort k = false ∧ HEq x S.charts.left.referenceClass) ∨
      (bundleSort k = true ∧ HEq x S.charts.right.referenceClass)) :
    vLegAct (loopHat d b w) * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true])
        (listGamma (shoreFamily M) bundleSort k x) =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true])
        (listGamma (shoreFamily M) bundleSort k x) * vLegAct (loopHat d b w) := by
  rw [vLegAct_eq_kron]
  show _ * rightActM _ _ _ = rightActM _ _ _ * _
  rw [SymPlGH.Evaluation.Odd.Codes.FrameChain.rightActM_slotPoint (shoreFamily M) bundleSort
    ((shoreKindCharts M).strCarrier [true]) k x]
  refine one_kron_comm_sum _ _ _ fun x' => ?_
  obtain ⟨hc, hh⟩ := loopHat_comm_L1_refFirst b w (bundleSort k) x hx x'
  rw [strCarrier_true_block, vM_conjTranspose, hh, vM_mul, vM_mul, hc]

/-- **The letters acting on `V` commute with the cut `Q_V = l(p_c) r(p_c)` of `M`** (Lemma 15.61, the `M`-side). -/
theorem loopHatM_comm_returning (hpc : IsPlace M bundleSort pc) (b : Bool) (w : stringWire d (loopWord b)) :
    returning (shoreKindCharts M) bundleSort pc [true] * vLegAct (loopHat d b w) =
      vLegAct (loopHat d b w) * returning (shoreKindCharts M) bundleSort pc [true] := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have h1 := loopHatM_comm_slot b w lnum a (Or.inl ⟨hl, ha⟩)
  have h2 := loopHatM_comm_slot b w rnum b' (Or.inr ⟨hr, hb⟩)
  unfold returning returnProj
  rw [place, adjRight_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc _ (vLegAct _), ← h2]
  simp only [← Matrix.mul_assoc]
  congr 2
  exact kron_one_comm_vLegAct _ _

end LetterCutPlace


section Junction

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {d : FineCodeData M.X charts.right charts.left}

/-- **The lift at the junction of `Vᵛ V`, cut from either side, under an action of the objects** (Lemma 15.17(b),
Step 6): the left cut with the object closing `Vᵛ` is the right cut with `Vᵛ` traced. -/
theorem junction_act (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (hpc : IsPlace M bundleSort pc)
    (hκ : ∃ κ : Matrix Xo Y.Λ.L ℂ,
      (∀ x (c v : Fin q) m, ∑ g, (liftPastDual Y * (bundlePass Y [false])ᴴ) ((g, (c, ())), x) ((v, ()), m) =
        if c = v then κ x m else 0) ∧
      (∀ x (c w : Fin q) m, ∑ g, (liftPastLegInv Y * bundlePass Y [true]) (x, (g, (c, ()))) (m, (w, ())) =
        if c = w then κ x m else 0))
    (A : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (m : Y.Λ.L) (v₂ w₂ : Fin q) :
    ∑ v₁ : Fin q, ∑ g, ∑ c : Fin q, ∑ x, (liftPastDual Y * (bundlePass Y [false])ᴴ) ((g, (c, ())), x) ((v₁, ()), m) *
        A x (v₁, v₂) (c, w₂) =
      ∑ o : Fin q, ∑ g, ∑ c : Fin q, ∑ x, (liftPastLegInv Y * bundlePass Y [true]) (x, (g, (c, ()))) (m, (w₂, ())) *
        A x (o, v₂) (o, c) := by
  obtain ⟨κ, hl, hr⟩ := hκ
  have swap3 : ∀ (F : CodeFamily.Tup (shoreFamily M) bundleSort → Fin q → Xo → ℂ), ∑ g, ∑ c, ∑ x, F g c x = ∑ c, ∑ x, ∑ g, F g c x := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have eL : ∀ v₁ : Fin q, ∑ g, ∑ c : Fin q, ∑ x,
      (liftPastDual Y * (bundlePass Y [false])ᴴ) ((g, (c, ())), x) ((v₁, ()), m) * A x (v₁, v₂) (c, w₂) =
      ∑ x, κ x m * A x (v₁, v₂) (v₁, w₂) := by
    intro v₁
    rw [swap3]
    simp only [← Finset.sum_mul, hl, ite_mul, zero_mul]
    rw [Finset.sum_eq_single v₁ (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have eR : ∀ o : Fin q, ∑ g, ∑ c : Fin q, ∑ x,
      (liftPastLegInv Y * bundlePass Y [true]) (x, (g, (c, ()))) (m, (w₂, ())) * A x (o, v₂) (o, c) =
      ∑ x, κ x m * A x (o, v₂) (o, w₂) := by
    intro o
    rw [swap3]
    simp only [← Finset.sum_mul, hr, ite_mul, zero_mul]
    rw [Finset.sum_eq_single w₂ (fun c _ hc => by simp [hc]) (by simp)]
    simp
  simp only [eL, eR]

/-- **The lift at the junction under the action of the pairs**: `junction_act` for the action of the pairs. -/
theorem junction_pairHat_of_sides (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (hpc : IsPlace M bundleSort pc)
    (hκ : ∃ κ : Matrix Xo Y.Λ.L ℂ,
      (∀ x (c v : Fin q) m, ∑ g, (liftPastDual Y * (bundlePass Y [false])ᴴ) ((g, (c, ())), x) ((v, ()), m) =
        if c = v then κ x m else 0) ∧
      (∀ x (c w : Fin q) m, ∑ g, (liftPastLegInv Y * bundlePass Y [true]) (x, (g, (c, ()))) (m, (w, ())) =
        if c = w then κ x m else 0))
    (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (m : Y.Λ.L) (v₂ w₂ : Fin q) :
    ∑ v₁ : Fin q, ∑ g, ∑ c : Fin q, ∑ x, (liftPastDual Y * (bundlePass Y [false])ᴴ) ((g, (c, ())), x) ((v₁, ()), m) *
        pairHatAct d true ι x (v₁, v₂) (c, w₂) =
      ∑ o : Fin q, ∑ g, ∑ c : Fin q, ∑ x, (liftPastLegInv Y * bundlePass Y [true]) (x, (g, (c, ()))) (m, (w₂, ())) *
        pairHatAct d true ι x (o, v₂) (o, c) :=
  junction_act Y hpc hκ _ m v₂ w₂

end Junction

section JunctionRight

variable {n L G X : Type} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X]

/-- **The junction sum from the right** (the algebra of `υ′`): if the left cut closed by the first letter is the right
cut with the first letter traced, the partial trace `Σ R_V conj(s Σ Kl A)` is `conj(s Σ (Kr R_V^*) A)` traced over the
doubled wire. -/
theorem junction_sum_right (Rt : Matrix ((n × Unit) × L) (L × (n × Unit)) ℂ)
    (Kl : Matrix ((G × (n × Unit)) × X) ((n × Unit) × L) ℂ) (Kr : Matrix (X × (G × (n × Unit))) (L × (n × Unit)) ℂ)
    (A : X → Matrix (n × n) (n × n) ℂ) (sc : ℂ)
    (hJ : ∀ m v₂ w₂, ∑ v₁, ∑ g, ∑ c, ∑ x, Kl ((g, (c, ())), x) ((v₁, ()), m) * A x (v₁, v₂) (c, w₂) =
      ∑ o, ∑ g, ∑ c, ∑ x, Kr (x, (g, (c, ()))) (m, (w₂, ())) * A x (o, v₂) (o, c)) (a : L) :
    ∑ v₁, ∑ v₂, ∑ w₂, ∑ m, Rt ((v₂, ()), a) (m, (w₂, ())) *
        star (sc * ∑ g, ∑ c, ∑ x, Kl ((g, (c, ())), x) ((v₁, ()), m) * A x (v₁, v₂) (c, w₂)) =
      star (sc * ∑ o : n × n, ∑ g, ∑ c, ∑ x, (Kr * Rtᴴ) (x, (g, (c, ()))) ((o.2, ()), a) * A x o (o.1, c)) := by
  have e1 : ∑ v₁, ∑ v₂, ∑ w₂, ∑ m, Rt ((v₂, ()), a) (m, (w₂, ())) *
        star (sc * ∑ g, ∑ c, ∑ x, Kl ((g, (c, ())), x) ((v₁, ()), m) * A x (v₁, v₂) (c, w₂)) =
      ∑ v₂, ∑ w₂, ∑ m, Rt ((v₂, ()), a) (m, (w₂, ())) *
        star (sc * ∑ v₁, ∑ g, ∑ c, ∑ x, Kl ((g, (c, ())), x) ((v₁, ()), m) * A x (v₁, v₂) (c, w₂)) := by
    simp only [star_mul', star_sum, Finset.mul_sum]
    simp only [← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv
      { toFun := fun x => (x.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2)
        invFun := fun y => (y.2.2.2.1, y.1, y.2.1, y.2.2.1, y.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun x => ?_
    rfl
  rw [e1]
  simp only [hJ]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_unique, star_mul',
    star_sum, star_star, Finset.mul_sum, Finset.sum_mul]
  simp only [← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.2.2.1, x.2.1)
      invFun := fun y => (y.2.1, y.2.2.2.2.2.2, y.2.2.2.2.2.1, y.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  have hu : (default : Unit) = () := rfl
  rw [hu]
  ring

end JunctionRight

section Bundles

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The trace form of the centre** (Lemma 15.17(b), Step 6, `h_Z`): the conjugate trace over the leg of the action of
the lift of the centre, read through the first letter, with the factors of the action of `J`. -/
def centreTraceVec : (centreWithProduct M xfer roots conj keep positive d hpc).code.H → ℂ :=
  fun μ => star ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ *
    (((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
      ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
        legTrace (liftPastDual (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
          (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ)))

/-- **`h = f̲(h_Z)`** (Lemma 15.17(b), Step 6): the vector of the conjugate traces of the slices of `υ_J` is the image of
the trace form of the centre under the lift of the left insertion. -/
theorem trace_slices_eq_centreJLift :
    (fun l : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H =>
        star (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l).trace) =
      centreJLift M xfer roots conj keep positive d hpc *ᵥ centreTraceVec M xfer roots conj keep positive d hpc := by
  funext l
  rw [trace_slice_bundlePairAct, star_sum]
  simp only [Matrix.mulVec, dotProduct, star_mul', insLiftAdj, Matrix.conjTranspose_apply, star_star, centreTraceVec]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- The lift of the left insertion of the centre is a homomorphism of the bundled products. -/
theorem centreJLift_code_mul :
    HMul.hMul (centreJLift M xfer roots conj keep positive d hpc)
        (centreWithProduct M xfer roots conj keep positive d hpc).code.m =
      HMul.hMul (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m
        (centreJLift M xfer roots conj keep positive d hpc ⊗ₖ centreJLift M xfer roots conj keep positive d hpc) :=
  bundleCode_hom_mul (W := centreWithProduct M xfer roots conj keep positive d hpc)
    (W' := pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (centreJLift_isLift M xfer roots conj keep positive d hpc) centreLeftMap_mul

/-- **`m̲_J(h ⊗ h) = d h`** for the vector `h` of the conjugate traces of the slices of `υ_J`, when the Gram of the
slices is `d` times an idempotent and `d` is real (Lemma 15.17(b), Step 6). -/
theorem trace_slices_mul_self (lxfer : LocalToFine D period M.X hl hr) {r : ℂ} (hr : star r = r)
    {Pm : Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H ℂ} (hPm : Pm * Pm = Pm)
    (hg : famGram (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true)) = r • Pm) :
    prodSq (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m
        (fun l => star (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l).trace) =
      r • fun l => star (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l).trace := by
  funext b
  have h := (bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true).sum_m_traceAdj_mul_self hr
    hPm hg b
  simp only [Matrix.trace_conjTranspose] at h
  simpa [prodSq] using h

/-- **The other end projection from the right insertion** (Lemma 15.17(b), Step 6): if the Gram of the slices of
`υ_J` is `r` times an idempotent with `r` real, the image `g̲(h_Z)` of the trace form of the centre under a lift `g̲`
of the right insertion satisfies `m̲_J(g̲ h_Z ⊗ g̲ h_Z) = r g̲ h_Z`. -/
theorem prodSq_of_rightLift (lxfer : LocalToFine D period M.X hl hr)
    {gl : Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (centreWithProduct M xfer roots conj keep positive d hpc).code.H ℂ}
    (hgl : IsLiftOf (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      (centreRightMap M xfer roots conj keep positive d hpc) gl)
    {r : ℂ} (hr : star r = r)
    {Pm : Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H ℂ} (hPm : Pm * Pm = Pm)
    (hg : famGram (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true)) = r • Pm) :
    prodSq (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m
        (gl *ᵥ centreTraceVec M xfer roots conj keep positive d hpc) =
      r • (gl *ᵥ centreTraceVec M xfer roots conj keep positive d hpc) := by
  have hh : prodSq (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m
      (centreJLift M xfer roots conj keep positive d hpc *ᵥ centreTraceVec M xfer roots conj keep positive d hpc) =
      r • (centreJLift M xfer roots conj keep positive d hpc *ᵥ centreTraceVec M xfer roots conj keep positive d hpc) := by
    rw [← trace_slices_eq_centreJLift]
    exact trace_slices_mul_self M xfer roots conj keep positive d hpc lxfer hr hPm hg
  have hf := centreJLift_code_mul M xfer roots conj keep positive d hpc
  have hgm := bundleCode_hom_mul (W := centreWithProduct M xfer roots conj keep positive d hpc)
    (W' := pairLoopsWithProduct M xfer roots conj keep positive d hpc true) hgl centreRightMap_mul
  have hff := centreJLift_gram (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  exact prodSq_right_of_left (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m
    (centreWithProduct M xfer roots conj keep positive d hpc).code.m hf hgm
    (centreGramScale_ne M xfer roots conj keep positive d hpc) hff (centreTraceVec M xfer roots conj keep positive d hpc)
    (d := r) hh

/-- The passage of `J` through the doubled wire, read in the family of Lemma 15.67(a). -/
theorem doubledCarrier_pass_pieceSort (lxfer : LocalToFine D period M.X hl hr) :
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass pieceSort =
      bundlePassB M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true)
        [false, true] := rfl

/-- **The trace form of the carried fibres, expanded at the junction** (Lemma 15.17(b), Step 6, `υ′ = υ c^*`): with the
passage `c = (1 ⊗ R̲_V)(R̲_{Vᵛ} ⊗ 1)`, the lift carried back past `Vᵛ` by `R̲_{Vᵛ}^*` meets the passage past `Vᵛ` inside
`υ`, `h′_a = Σ R̲_V(v₂, a; m, w₂) conj(c^{-1/2} Σ (ψ̃ R̲_{Vᵛ}^*)((g, c), x; v₁, m) â(x)(v₁ v₂; c w₂))`. -/
theorem carriedTrace_eq_junction (lxfer : LocalToFine D period M.X hl hr)
    (a : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H) :
    FrobCodeFamily.Coords.FrameResolution.carriedTrace (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        (pieceAction M xfer roots conj keep positive d lxfer hpc) a =
      ∑ v₁ : Fin q, ∑ v₂ : Fin q, ∑ w₂ : Fin q, ∑ m : (pairLoopsBundle M xfer roots conj keep positive d hpc true).L,
        bundlePassB M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true) [true]
            ((v₂, ()), a) (m, (w₂, ())) *
          star ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ *
            ∑ g, ∑ c : Fin q, ∑ x,
              (liftPastDual (pairLoopsBundle M xfer roots conj keep positive d hpc true).base *
                  (bundlePass (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [false])ᴴ)
                  ((g, (c, ())), x) ((v₁, ()), m) *
                pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl x (v₁, v₂)
                  (c, w₂)) := by
  rw [carriedTrace_eq_sum, doubledCarrier_pass_pieceSort]
  refine junction_sum _ _ _ (fun v₁ v₂ w₁ w₂ a l =>
    bundleAppendPass_split M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true)
      v₁ v₂ w₁ w₂ a l) _ _ _ _ (fun v₁ v₂ l w₁ w₂ => ?_) a
  rfl

/-- **The trace form of the carried fibres is the trace of the action entering from the right** (Lemma 15.17(b), Step 6,
`υ′ = υ c^*` is carried past `V` alone): `h′_a = conj(c^{-1/2} Σ_o υ′(o; o, a))`. -/
theorem carriedTrace_eq_rightAct (lxfer : LocalToFine D period M.X hl hr)
    (a : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H) :
    FrobCodeFamily.Coords.FrameResolution.carriedTrace (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        (pieceAction M xfer roots conj keep positive d lxfer hpc) a =
      star ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ *
        ∑ o, liftPairActRight (pairLoopsBundle M xfer roots conj keep positive d hpc true).base
          (pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl) o (o, a)) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hu := (bundlePass_unitary hM (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [true]).2
  have hK : liftPastLegInv (pairLoopsBundle M xfer roots conj keep positive d hpc true).base *
      bundlePass (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [true] *
      (bundlePass (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [true])ᴴ =
      liftPastLegInv (pairLoopsBundle M xfer roots conj keep positive d hpc true).base := by
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [carriedTrace_eq_junction M xfer roots conj keep positive d hpc lxfer a]
  refine (junction_sum_right
    (bundlePass (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [true])
    (liftPastDual (pairLoopsBundle M xfer roots conj keep positive d hpc true).base *
      (bundlePass (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [false])ᴴ)
    (liftPastLegInv (pairLoopsBundle M xfer roots conj keep positive d hpc true).base *
      bundlePass (pairLoopsBundle M xfer roots conj keep positive d hpc true).base [true])
    (pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl) _
    (fun m v₂ w₂ => junction_pairHat_of_sides (pairLoopsBundle M xfer roots conj keep positive d hpc true).base hpc
      (junction_cut_local_bundle M lxfer xfer roots conj keep positive d hpc
        (pairLoopsBundle M xfer roots conj keep positive d hpc true))
      (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl m v₂ w₂) a).trans ?_
  rw [hK]
  rfl

/-- **The two forms on the centre are one** (Lemma 15.17(b), Step 6, `tr b = tr b′`): the trace over `Vᵛ` of the
lift of the centre entering from the left and acting on `H` from the right is the trace over `V` of the lift entering
from the right by the inverse passage and acting on `M` from the left. -/
theorem centre_legTrace_eq_legTraceR :
    legTrace (liftPastDual (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
        (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) =
      legTraceR (liftPastLegInv (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
        (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) :=
  liftJunction_trace_eq _ hpc _ _

/-- **`h′ = g̲(h_Z)`** (Lemma 15.17(b), Step 6): the trace form of the carried fibres of `υ_J` on the doubled wire is
the image of the trace form of the centre under the lift of the right insertion. -/
theorem carriedTrace_eq_rightLift (lxfer : LocalToFine D period M.X hl hr)
    {gl : Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (centreWithProduct M xfer roots conj keep positive d hpc).code.H ℂ}
    (hgl : IsLiftOf (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      (centreRightMap M xfer roots conj keep positive d hpc) gl) :
    FrobCodeFamily.Coords.FrameResolution.carriedTrace (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        (pieceAction M xfer roots conj keep positive d lxfer hpc) =
      gl *ᵥ centreTraceVec M xfer roots conj keep positive d hpc := by
  have hg : gl = centreJLiftRight M xfer roots conj keep positive d hpc :=
    isLiftOf_unique hpc hgl (centreJLiftRight_isLift M xfer roots conj keep positive d hpc)
  subst hg
  funext a
  rw [carriedTrace_eq_rightAct M xfer roots conj keep positive d hpc lxfer a]
  erw [trace_slice_rightAct a]
  rw [← centre_legTrace_eq_legTraceR M xfer roots conj keep positive d hpc]
  simp only [Matrix.mulVec, dotProduct, centreTraceVec, star_mul', star_sum, insLiftAdjRight,
    Matrix.conjTranspose_apply, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

end Bundles

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps


variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "Fq" => jointFamily Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option hygiene false in
local notation "Vd" => doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc

set_option hygiene false in
local notation "ρd" => pieceAction Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc

/-- **Lemma 15.17(b), Step 6, the other end projection**: the trace form `h′` of the carried fibres of the action
`υ_J` on the doubled wire satisfies `m̲_J(h′ ⊗ h′) = d h′`, `d` the block dimension of the host of the cell. -/
theorem carriedTrace_mul_self (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    (b : ((Fq).code pieceSort).H) :
    ∑ h, ∑ h', ((Fq).code pieceSort).m b (h, h') *
        FrobCodeFamily.Coords.FrameResolution.carriedTrace (Vd) (ρd) h *
        FrobCodeFamily.Coords.FrameResolution.carriedTrace (Vd) (ρd) h' =
      (Yc.hostDB : ℂ) * FrobCodeFamily.Coords.FrameResolution.carriedTrace (Vd) (ρd) b := by
  obtain ⟨gl, hgl⟩ := BundleData.lift_exists_of_smul Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc (B := (centreWithProduct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).B)
    (B' := (pairLoopsWithProduct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc true).B)
    (centreRightMap_F0 (M := Yc.M) (xfer := Yc.xfer) (roots := Yc.roots) (conj := Yc.conj) (keep := Yc.keep)
      (positive := Yc.positive) (d := Yc.d.conjMirror) (hpc := hpc))
  have hr : star (Yc.hostDB : ℂ) = (Yc.hostDB : ℂ) := by simp
  have hg := pieceAction_gram Yc hper Hg Hz comp kc Dd L a hpc
  have hsq := prodSq_of_rightLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc Yc.lxfer
    hgl hr (kerProj_isOrthProjection _).idempotent hg
  have hc := carriedTrace_eq_rightLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc Yc.lxfer hgl
  have e := congrFun hsq b
  simp only [prodSq, Pi.smul_apply, smul_eq_mul] at e
  rw [hc]
  exact e

end RNatCell

end SymPlGH.Paper.Section15
