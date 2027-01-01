module

public import SymPlGH.Paper.Section15StepsLiftsCups
public import SymPlGH.Paper.Section15StepsLiftsPlacesShore
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsSeedTransparent
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Paper.Section15StepsStringPassages

/-!
# Section 15.11, Lemma 15.45 (10a): the lift passes the cups of a leg, and their caps

* `frameProd_eq_listRight`, `listRight_apply_single`: the right multiplication of the list algebra.
* `seedIns_adjLeft`, `seedIns_adjRight`: the insertion `η ↦ η p_c ⊗ w̃_T` of the seed of a string commutes with
  the two actions.
* `cap_mul_seedIns`, `cap'_mul_seedIns`: the cap after the insertion of the seed is a nonzero multiple of the
  multiplication by `p_c`.
* `cap_adjoint_emptyIns`, `cap'_adjoint_emptyIns`: the adjoint of the cap, read on `𝒩`, is the cup.
* `lift_cups`: the lift passes the two cups of a leg unchanged and the passages respect their caps.
* `places_cups`, `places_cups_shore`: Lemma 15.45 (at a place of the distinguished classes the passage through
  the empty string is the identification).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frame

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The product of the list algebra is the right multiplication**: `v w = r(w) v`. -/
theorem frameProd_eq_listRight (v w : F.Tup sort → ℂ) : F.frameProd sort v w = listRight F sort w *ᵥ v := by
  funext z
  simp only [CodeFamily.frameProd, listRight, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem listRight_apply_single (η : F.Tup sort → ℂ) (z a : F.Tup sort) :
    listRight F sort η z a = (listRight F sort η *ᵥ Pi.single a 1) z := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end Frame

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

/-! ### The insertion of the seed -/

/-- **The insertion of the seed commutes with the left action.** -/
theorem seedIns_adjLeft (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) {T : List Bool} (w : strType q T → ℂ)
    (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    seedIns M sort pc w * listLeft (shoreFamily M) sort η = adjLeft (Y := strType q T) (shoreFamily M) sort η *
      seedIns M sort pc w := by
  ext ⟨z, t⟩ η₀
  simp only [seedIns, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, adjLeft,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e := congrFun (congrFun (listLeft_listRight_comm (shoreFamily M) sort η pc) z) η₀
  simp only [Matrix.mul_apply] at e
  rw [show (∑ x, listRight (shoreFamily M) sort pc z x * w t * listLeft (shoreFamily M) sort η x η₀) =
    (∑ x, listRight (shoreFamily M) sort pc z x * listLeft (shoreFamily M) sort η x η₀) * w t by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The insertion of the seed of a string commutes with the right action**, for a central `p_c`: the seed is
transparent for the coarse label wires. -/
theorem seedIns_adjRight (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hcen : ListCentral M sort pc)
    (T : List Bool) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    seedIns M sort pc (Corner.strSeed M T) * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * seedIns M sort pc (Corner.strSeed M T) := by
  ext ⟨z, t⟩ η₀
  have hc := congrFun (seedCoarse M sort T (listRight (shoreFamily M) sort pc *ᵥ Pi.single η₀ 1) η) (z, t)
  have hcol : (fun p : CodeFamily.Tup (shoreFamily M) sort × strType q T => seedIns M sort pc (Corner.strSeed M T) p η₀) =
      fun p => (listRight (shoreFamily M) sort pc *ᵥ Pi.single η₀ 1) p.1 * Corner.strSeed M T p.2 := by
    funext p
    simp only [seedIns, Matrix.of_apply, ← listRight_apply_single]
  have hR : (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * seedIns M sort pc (Corner.strSeed M T))
      (z, t) η₀ = (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η *ᵥ
        fun p => (listRight (shoreFamily M) sort pc *ᵥ Pi.single η₀ 1) p.1 * Corner.strSeed M T p.2) (z, t) := by
    rw [← hcol]; rfl
  rw [hR, hc]
  simp only [seedIns, Matrix.mul_apply, Matrix.of_apply]
  rw [show (∑ x, listRight (shoreFamily M) sort pc z x * Corner.strSeed M T t * listRight (shoreFamily M) sort η x η₀) =
      (listRight (shoreFamily M) sort pc * listRight (shoreFamily M) sort η) z η₀ * Corner.strSeed M T t by
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
  congr 1
  rw [frameProd_eq_listRight, Matrix.mulVec_mulVec, ← listRight_mul, ← listRight_mul, hcen η,
    listRight_apply_single]

/-! ### The caps after the seeds -/

theorem sum_strType_cons (b : Bool) (T : List Bool) (f : strType q (b :: T) → ℂ) :
    ∑ t, f t = ∑ x : Fin q, ∑ t : strType q T, f (x, t) :=
  Fintype.sum_prod_type f

theorem sum_strType_nil (f : strType q [] → ℂ) : ∑ t, f t = f () := by
  show ∑ t : Unit, f t = f ()
  exact Finset.sum_singleton f ()

theorem cap_mul_seedIns (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    cap M sort * seedIns M sort pc (Corner.strSeed M [false, true]) =
      (∑ x, star (Corner.legSeed M x) * Corner.legSeed M x) •
        (emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc) := by
  ext ⟨g, u⟩ η
  simp only [cap, cupMap, insertVec, legCupVec, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, seedIns, emptyIns, Corner.strSeed, Matrix.smul_apply, smul_eq_mul,
    sum_strType_cons, sum_strType_nil, id]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_one, Bool.false_eq_true, ite_false, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem cap'_mul_seedIns (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    cap' M sort * seedIns M sort pc (Corner.strSeed M [true, false]) =
      (∑ x, Corner.legSeed M x * star (Corner.legSeed M x)) •
        (emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc) := by
  ext ⟨g, u⟩ η
  simp only [cap', cupMap', insertVec, legCupVec, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, seedIns, emptyIns, Corner.strSeed, Matrix.smul_apply, smul_eq_mul,
    sum_strType_cons, sum_strType_nil, id]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_one, Bool.false_eq_true, ite_false, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The adjoint of a map read on `𝒩 ⊗ ∅` and then inserted, read on `𝒩`. -/
theorem adjoint_submatrix_emptyIns {T : List Bool}
    (f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) (CodeFamily.Tup (shoreFamily M) sort) ℂ) :
    (fᴴ.submatrix Prod.fst id :
        Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q []) (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)ᴴ *
      emptyIns (M := M) (sort := sort) (q := q) = f := by
  ext p η
  simp [Matrix.mul_apply, Fintype.sum_prod_type, emptyIns, Matrix.conjTranspose_apply]

/-! ### Nonzero seeds -/

theorem normSq_sum_ne_zero {X : Type} [Fintype X] (v : X → ℂ) (hv : v ≠ 0) :
    (∑ x, star (v x) * v x) ≠ 0 ∧ (∑ x, v x * star (v x)) ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, v x ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  have e : ∀ x, star (v x) * v x = ((Complex.normSq (v x) : ℝ) : ℂ) := by
    intro x; rw [Complex.normSq_eq_conj_mul_self]; rfl
  have e' : ∀ x, v x * star (v x) = ((Complex.normSq (v x) : ℝ) : ℂ) := by
    intro x; rw [mul_comm]; exact e x
  have pos : 0 < ∑ x, Complex.normSq (v x) :=
    Finset.sum_pos' (fun x _ => Complex.normSq_nonneg _) ⟨x₀, Finset.mem_univ _, Complex.normSq_pos.mpr hx₀⟩
  refine ⟨?_, ?_⟩
  · simp only [e]; rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr pos.ne'
  · simp only [e']; rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr pos.ne'

theorem legSeed_ne_of_seed (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (b b' : Bool)
    (h : Corner.stringSeedAt M sort pc [b, b'] ≠ 0) : Corner.legSeed M ≠ 0 ∧ pc ≠ 0 := by
  refine ⟨fun hl => h ?_, fun hp => h ?_⟩
  · funext z
    simp [Corner.stringSeedAt, Corner.strSeed, hl]
  · funext z
    simp [Corner.stringSeedAt, hp]

theorem emptyIns_listRight_ne (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hp : pc ≠ 0) :
    emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ : ∃ z, pc z ≠ 0 := by
    by_contra h; push_neg at h; exact hp (funext h)
  apply hz
  rw [← listRight_rowSum sort pc z]
  refine Finset.sum_eq_zero fun g _ => ?_
  have := congrFun (congrFun h0 (z, ())) g
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, emptyIns] using this

/-! ### The cups -/

variable {d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The lift passes the two cups of a leg unchanged, and the passages respect their caps** (Lemma 15.45,
(15.cuppass)): by the anchor rule (L5) for the cap and the insertion of the seed of `Vᵛ V` (resp. `V Vᵛ`), which the
lift passes by (L3), the cap carrying it to a nonzero multiple of the multiplication by `p_c`. -/
theorem lift_cups {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (hL3 : rule_L3 Y FPc)
    (hL5 : rule_L5 Y) (hR0 : liftPassage_empty_statement Y) (hpc : RealisableCentralProjection M sort pc)
    (hseed : ∀ T : List Bool, ((FPc T).seed : CodeFamily.Tup (shoreFamily M) sort × strType q T → ℂ) =
      Corner.stringSeedAt M sort pc T)
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr) (positive : 0 < q) (hper : 0 < period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort) ∧
      LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort) ∧
      anchorRule Y [false, true] [] (cap M sort) ∧ anchorRule Y [true, false] [] (cap' M sort) := by
  have hcen : ListCentral M sort pc := hpc.1
  have hpl : Y.Λ.bim.l pc = Y.Λ.bim.r pc := hL3.2.2.1
  obtain ⟨hfR, hfR'⟩ := capRealisable sort hl hr xfer positive hper conj keep
  obtain ⟨hfA, hfA'⟩ := capActs M sort
  have hne : ∀ T : List Bool, Corner.stringSeedAt M sort pc T ≠ 0 := fun T => by
    rw [← hseed T]; exact (FPc T).seed_ne
  have hco : ∀ T : List Bool, ∀ a, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single a 1) *ᵥ
      (fun z => pc z.1 * Corner.strSeed M T z.2) =
        fun z => (shoreFamily M).frameProd sort pc (Pi.single a 1) z.1 * Corner.strSeed M T z.2 :=
    fun T a => seedCoarse M sort T pc (Pi.single a 1)
  have hg : ∀ T : List Bool, LiftPassesUnchanged Y T (seedIns M sort pc (Corner.strSeed M T)) := fun T =>
    lift_passes_seed Y FPc hL3 hpc T (Corner.strSeed M T) (hseed T) (hco T)
  obtain ⟨hls, hp⟩ := legSeed_ne_of_seed pc false true (hne [false, true])
  obtain ⟨hc1, hc2⟩ := normSq_sum_ne_zero (Corner.legSeed M) hls
  have h0 := emptyIns_listRight_ne pc hp
  have k1 := lift_anchor_cut Y hL5 hR0 hpl hcen (cap M sort) (seedIns M sort pc (Corner.strSeed M [false, true]))
    hfR hfA (seedIns_adjLeft pc _) (seedIns_adjRight pc hcen [false, true]) _ hc1 (cap_mul_seedIns pc) h0
    (hg [false, true])
  have k2 := lift_anchor_cut Y hL5 hR0 hpl hcen (cap' M sort) (seedIns M sort pc (Corner.strSeed M [true, false]))
    hfR' hfA' (seedIns_adjLeft pc _) (seedIns_adjRight pc hcen [true, false]) _ hc2 (cap'_mul_seedIns pc) h0
    (hg [true, false])
  refine ⟨?_, ?_, k1.1, k2.1⟩
  · have e := adjoint_submatrix_emptyIns (M := M) (sort := sort) (cupMap (shoreFamily M) (q := q) sort)
    unfold cap at k1
    rw [e] at k1
    exact k1.2
  · have e := adjoint_submatrix_emptyIns (M := M) (sort := sort) (cupMap' (shoreFamily M) (q := q) sort)
    unfold cap' at k2
    rw [e] at k2
    exact k2.2

/-- **Lemma 15.45 ((10a) Places and cups pass every lift).** -/
theorem places_cups {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (hL1 : rule_L1 Y)
    (hL3 : rule_L3 Y FPc) (hL4 : rule_L4 Y) (hL5 : rule_L5 Y) (hR0 : liftPassage_empty_statement Y)
    (hpc : RealisableCentralProjection M sort pc)
    (hseed : ∀ T : List Bool, ((FPc T).seed : CodeFamily.Tup (shoreFamily M) sort × strType q T → ℂ) =
      Corner.stringSeedAt M sort pc T)
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr) (positive : 0 < q) (hper : 0 < period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    places_cups_statement Y := by
  obtain ⟨c1, c2, c3, c4⟩ := lift_cups Y FPc hL3 hL5 hR0 hpc hseed xfer positive hper conj keep
  exact ⟨fun y hy => lift_places Y hL4 hR0 y hy, fun y hy S S' => lift_junctions Y hL1 hL4 hR0 y hy S S', c1, c2,
    c3, c4⟩

/-- **Lemma 15.45 at a place of the distinguished classes**: the passage of the lift through the empty string is
the identification, so the hypothesis on it is dropped. -/
theorem places_cups_shore {lnum rnum : Fin N} (hsl : sort lnum = false) (hsr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d)
      (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) (padded T)}
    {X : GradeZeroRange M d sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) FP'} (Y : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d)
      (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) T) (hL1 : rule_L1 Y)
    (hL3 : rule_L3 Y FPc) (hL4 : rule_L4 Y) (hL5 : rule_L5 Y)
    (hpc : RealisableCentralProjection M sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b))
    (hseed : ∀ T : List Bool, ((FPc T).seed : CodeFamily.Tup (shoreFamily M) sort × strType q T → ℂ) =
      Corner.stringSeedAt M sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) T)
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr) (positive : 0 < q) (hper : 0 < period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    places_cups_statement Y :=
  places_cups Y FPc hL1 hL3 hL4 hL5 (liftPassage_empty_shore M hsl hsr ha hb Y) hpc hseed xfer positive hper conj keep

end SymPlGH.Paper.Section15Steps
