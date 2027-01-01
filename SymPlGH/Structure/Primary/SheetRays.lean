module

public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Assembly.Sheet
public import SymPlGH.FiniteType.SheetAlgebra
public import SymPlGH.FiniteType.Powers
public import SymPlGH.FiniteType.TwoMarkGadgets
public import SymPlGH.FiniteType.Neutral
public import SymPlGH.Problem.OrientedBinaryFrame
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.TypedBoundaryPadding
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion
public import SymPlGH.Problem.Actual.ActualTwinIndicators
public import SymPlGH.Problem.ProductBoundaryFrame
public import SymPlGH.Problem.NormalizedMomentBoundary

/-!
# Finite unmarked rays of the normalized palette from physical finite type

Theorem 29.1 and Section 6 (moment diagrams): at a sorted
sheet `B = κ · (phased block of D)` with physical finite raw type, the
normalized completed palette of `D` has finitely many unmarked rays at every
boundary word.

The route is the product boundary frame
(`finite_unmarkedCompletedProductRays_of_nativeFrame`), whose input is a
finite ordered frame of the native palette with the two twin indicators.
That frame follows from a finite binary frame of the two oriented native
tables (`finite_orderedBoundaryGraphRays_of_exactBinaryFrame`), and the
twin indicators are actual gadgets (`leftNativeTwinIndicator_actual`). The
new step is the binary frame from physical finite type:

* `typed_doubleTable_eq`: a typed value of the native table is `κ^{-|E|}`
  times the typed value of the physical double table;
* `typed_parallel`, `gadgetValues_pow`: parallel copies of a plane
  two-terminal gadget give the entrywise powers;
* `finite_nativeOrientedBinaryRays_of_sortedFRT`: so every native binary
  value has torsion ratios (parallel powers), which gives the binary frame
  (`finite_ambientBinaryFrame_of_sortForcing`).

`coreLaws_of_gauge` reads the orthogonality of the core in the coefficient
field from the complex Hadamard core of the lift, and
`finite_unmarkedNormalizedRays_of_lift` states the result at the lift data of
`PrimaryNecessity`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Primary

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted PlanarHom SymPlGH.FiniteType
open scoped Classical Matrix BigOperators ComplexConjugate

/-- For an `h`-th root of unity `z`, `z^(h-1)` is the conjugate of `z`. -/
theorem pow_pred_eq_star {h : ℕ} (hPos : 0 < h) {z : ℂ} (hz : z ^ h = 1) :
    z ^ (h - 1) = star z := by
  have n1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hPos.ne'
  have z0 : z ≠ 0 := fun e => by rw [e, norm_zero] at n1; exact zero_ne_one n1
  rw [show star z = z⁻¹ from (Complex.inv_eq_conj n1).symm]
  apply eq_inv_of_mul_eq_one_right
  rw [← pow_succ', Nat.sub_add_cancel hPos, hz]

/-- Roots of unity have modulus one. -/
theorem mul_star_of_pow {h : ℕ} (hPos : 0 < h) {z : ℂ} (hz : z ^ h = 1) : z * star z = 1 := by
  rw [← pow_pred_eq_star hPos hz, ← pow_succ', Nat.sub_add_cancel hPos, hz]

/-- The core read in the coefficient field from a complex Hadamard core up to
torsion gauges (for Lemma 9.1): its entries are `h`-torsion, and its rows
and columns are orthogonal for the pairing `z ↦ z^{h-1}`. -/
theorem coreLaws_of_gauge {F : ExactFieldPresentation} {q h : ℕ} (hPos : 0 < h)
    (core : Fin q → Fin q → F.K) (L : Matrix (Fin q) (Fin q) ℂ)
    (had : L * L.conjTranspose = (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (Ltors : ∀ a b, L a b ^ h = 1) (ρ σ : Fin q → ℂ) (hρ : ∀ a, ρ a ^ h = 1)
    (hσ : ∀ b, σ b ^ h = 1)
    (gauge : ∀ a b, F.complexEmbedding (core a b) = ρ a * L a b * σ b) :
    (∀ i j, core i j ^ h = 1) ∧
    (∀ i i', ∑ j, core i j * core i' j ^ (h - 1) = if i = i' then (q : F.K) else 0) ∧
    (∀ j j', ∑ i, core i j * core i j' ^ (h - 1) = if j = j' then (q : F.K) else 0) := by
  have inj : Function.Injective F.complexEmbedding := F.complexEmbedding_injective
  have tors (a b : Fin q) : F.complexEmbedding (core a b) ^ h = 1 := by
    rw [gauge, mul_pow, mul_pow, hρ, Ltors, hσ, one_mul, one_mul]
  have conjE (a b : Fin q) : F.complexEmbedding (core a b ^ (h - 1)) = star (ρ a) * star (L a b) * star (σ b) := by
    rw [map_pow, pow_pred_eq_star hPos (tors a b), gauge, star_mul, star_mul]; ring
  have hadC : L.conjTranspose * L = (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rcases Nat.eq_zero_or_pos q with q0 | qpos
    · subst q0; ext a; exact a.elim0
    have qc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qpos.ne'
    have one : L * ((q : ℂ)⁻¹ • L.conjTranspose) = 1 := by
      rw [Matrix.mul_smul, had, smul_smul, inv_mul_cancel₀ qc, one_smul]
    have := mul_eq_one_comm.mp one
    rw [Matrix.smul_mul] at this
    calc L.conjTranspose * L = (q : ℂ) • ((q : ℂ)⁻¹ • (L.conjTranspose * L)) := by
          rw [smul_smul, mul_inv_cancel₀ qc, one_smul]
      _ = _ := by rw [this]
  refine ⟨fun i j => inj (by rw [map_pow, tors, map_one]), fun i i' => inj ?_, fun j j' => inj ?_⟩
  · have entry := congrFun (congrFun had i) i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at entry
    rw [map_sum]
    simp only [map_mul, gauge, conjE]
    have : ∀ j, ρ i * L i j * σ j * (star (ρ i') * star (L i' j) * star (σ j)) =
        ρ i * star (ρ i') * (L i j * star (L i' j)) * (σ j * star (σ j)) := fun j => by ring
    simp only [this, mul_star_of_pow hPos (hσ _), mul_one, ← Finset.mul_sum, entry]
    by_cases e : i = i'
    · subst e; simp only [ite_true, mul_one]; rw [mul_star_of_pow hPos (hρ i), one_mul, map_natCast]
    · simp [e]
  · have entry := congrFun (congrFun hadC j') j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at entry
    rw [map_sum]
    simp only [map_mul, gauge, conjE]
    have : ∀ i, ρ i * L i j * σ j * (star (ρ i) * star (L i j') * star (σ j')) =
        σ j * star (σ j') * (star (L i j') * L i j) * (ρ i * star (ρ i)) := fun i => by ring
    simp only [this, mul_star_of_pow hPos (hρ _), mul_one, ← Finset.mul_sum, entry]
    by_cases e : j = j'
    · subst e; simp only [ite_true, mul_one]; rw [mul_star_of_pow hPos (hσ j), one_mul, map_natCast]
    · simp [e, Ne.symm e]

/-- Parallel composition of two-terminal gadgets multiplies typed values. -/
theorem typed_parallel {C S K : Type} [Fintype C] [Field K] {V W E E' : Type} [Fintype V]
    [Fintype W] [Fintype E] [Fintype E'] (G : TwoTerminal V E) (H : TwoTerminal W E')
    (M : Matrix C C K) (tag : C → S) (sG : Bool ⊕ V → S) (sH : Bool ⊕ W → S)
    (same : ∀ b, sG (.inl b) = sH (.inl b)) (x : Bool → C) :
    typedBoundaryGraphValue (TwoTerminal.parallel G H) (fun _ => M) tag
        (Sum.elim (sG ∘ Sum.inl) (Sum.elim (sG ∘ Sum.inr) (sH ∘ Sum.inr))) x =
      typedBoundaryGraphValue G (fun _ => M) tag sG x *
        typedBoundaryGraphValue H (fun _ => M) tag sH x := by
  by_cases fits : ∀ i, tag (x i) = sG (.inl i)
  · have fitsH : ∀ i, tag (x i) = sH (.inl i) := fun i => (fits i).trans (same i)
    rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits,
      typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fitsH,
      typedBoundaryGraphValue_eq_pinned _ _ _ _ _ (by exact fits), Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Eq.trans ?_ (Fintype.sum_equiv (M := K) (Equiv.sumArrowEquivProdArrow V W C)
      (fun f : V ⊕ W → C => (∏ v, if tag (f v) = Sum.elim (sG ∘ Sum.inl)
        (Sum.elim (sG ∘ Sum.inr) (sH ∘ Sum.inr)) (.inr v) then (1 : K) else 0) *
        ∏ e, M (Sum.elim x f ((TwoTerminal.parallel G H).src e))
          (Sum.elim x f ((TwoTerminal.parallel G H).dst e))) _ (fun f => ?_))
    · congr 1
      congr 1
      exact Subsingleton.elim _ _
    have e1 : ((Equiv.sumArrowEquivProdArrow V W C) f).1 = f ∘ Sum.inl := rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow V W C) f).2 = f ∘ Sum.inr := rfl
    rw [e1, e2]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    have left (v : Bool ⊕ V) : Sum.elim x f (TwoTerminal.parallelLeft v) =
        Sum.elim x (f ∘ Sum.inl) v := by rcases v with b | v <;> rfl
    have right (v : Bool ⊕ W) : Sum.elim x f (TwoTerminal.parallelRight v) =
        Sum.elim x (f ∘ Sum.inr) v := by rcases v with b | v <;> rfl
    simp only [TwoTerminal.parallel, Sum.elim_inl, Sum.elim_inr, left, right]
    simp only [mul_assoc, mul_left_comm]
    congr 1
  · obtain ⟨i, wrong⟩ := not_forall.mp fits
    rw [typedBoundaryGraphValue_zero_of_wrongPin (TwoTerminal.parallel G H) _ _ _ _ i wrong,
      typedBoundaryGraphValue_zero_of_wrongPin G _ _ _ _ i wrong, zero_mul]

end SymPlGH.Structure.Primary

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Structure.Primary
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- The native colour tag is the shore of the colour. -/
theorem nativeColourTag_eq_shoreOf (x : Fin (l + r)) :
    nativeColourTag x = shoreOf (finSumFinEquiv.symm x) := by
  unfold nativeColourTag colourSide shoreOf
  rcases h : finSumFinEquiv.symm x with a | b <;> simp

/-- If a table is a scalar multiple of the sheet's normal form, its doubled symmetric table is that
    scalar times the native table. -/
theorem doubleTable_eq_nativeTable {B : Fin l → Fin r → F.K} (κ : F.K)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (p p' : Fin l ⊕ Fin r) :
    doubleTable (Matrix.of B) p p' = κ * D.nativeTable (finSumFinEquiv p) (finSumFinEquiv p') := by
  change _ = κ * symmetricBlock (phasedBlock D.leftClass D.rightClass D.core D.leftPhase
    D.rightPhase) _ _
  unfold symmetricBlock phasedBlock
  rcases p with a | b <;> rcases p' with a' | b' <;>
    simp [doubleTable, scaled]

/-- The typed value of the double table of `B = κ · (phased block)` is
`κ^{|E|}` times the typed value of the native table, after renumbering
the colours. -/
theorem typed_doubleTable_eq {B : Fin l → Fin r → F.K} (κ : F.K)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    {I V E : Type} [Fintype I] [Fintype V] [Fintype E] (G : MultiGraph (I ⊕ V) E)
    (sort : I ⊕ V → Fin 2) (x : I → Fin (l + r)) :
    typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf sort
        (finSumFinEquiv.symm ∘ x) =
      κ ^ Fintype.card E * typedBoundaryGraphValue G (fun _ => Matrix.of D.nativeTable)
        nativeColourTag sort x := by
  by_cases fits : ∀ i, nativeColourTag (x i) = sort (.inl i)
  · have fits' : ∀ i, shoreOf ((finSumFinEquiv.symm ∘ x) i) = sort (.inl i) := fun i => by
      rw [← fits i, nativeColourTag_eq_shoreOf]; rfl
    rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits',
      typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) finSumFinEquiv.symm) _ _
      (fun f => ?_)
    have col (v : I ⊕ V) : Sum.elim (finSumFinEquiv.symm ∘ x)
        ((Equiv.arrowCongr (Equiv.refl V) finSumFinEquiv.symm) f) v =
        finSumFinEquiv.symm (Sum.elim x f v) := by
      rcases v with i | v <;> rfl
    simp only [col, doubleTable_eq_nativeTable D κ scaled, Equiv.apply_symm_apply,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Matrix.of_apply]
    have tag (v : V) : shoreOf ((Equiv.arrowCongr (Equiv.refl V) finSumFinEquiv.symm) f v) =
        nativeColourTag (f v) := by
      rw [nativeColourTag_eq_shoreOf]; rfl
    simp only [tag]
    rw [mul_left_comm]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.prod_congr rfl fun v _ => by congr
  · obtain ⟨i, wrong⟩ := not_forall.mp fits
    have wrong' : shoreOf ((finSumFinEquiv.symm ∘ x) i) ≠ sort (.inl i) := by
      rw [Function.comp_apply, ← nativeColourTag_eq_shoreOf]; exact wrong
    rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i wrong',
      typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i wrong, mul_zero]

/-- Typed values of the native table on plane two-terminal gadgets with
prescribed terminal sorts. -/
def gadgetValues (w : Bool → Fin 2) : Set ((Bool → Fin (l + r)) → F.K) :=
  {T | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : TwoTerminal V E),
    TwoTerminal.PlanarEdgeGadget G ∧ ∃ sort : Bool ⊕ V → Fin 2, (∀ b, sort (.inl b) = w b) ∧
      T = typedBoundaryGraphValue G (fun _ => Matrix.of D.nativeTable)
        nativeColourTag sort}

/-- Gadget values are closed under products. -/
theorem gadgetValues_mul {w : Bool → Fin 2} {T T' : (Bool → Fin (l + r)) → F.K}
    (hT : T ∈ D.gadgetValues w) (hT' : T' ∈ D.gadgetValues w) :
    (fun x => T x * T' x) ∈ D.gadgetValues w := by
  obtain ⟨V, E, _, _, G, plane, sG, hG, rfl⟩ := hT
  obtain ⟨W, E', _, _, H, plane', sH, hH, rfl⟩ := hT'
  refine ⟨V ⊕ W, E ⊕ E', inferInstance, inferInstance, TwoTerminal.parallel G H,
    plane.parallel plane', Sum.elim (sG ∘ Sum.inl) (Sum.elim (sG ∘ Sum.inr) (sH ∘ Sum.inr)),
    fun b => hG b, ?_⟩
  funext x
  exact (typed_parallel G H _ _ sG sH (fun b => (hG b).trans (hH b).symm) x).symm

/-- Gadget values are closed under positive powers. -/
theorem gadgetValues_pow {w : Bool → Fin 2} {T : (Bool → Fin (l + r)) → F.K}
    (hT : T ∈ D.gadgetValues w) : ∀ j : ℕ, (fun x => T x ^ (j + 1)) ∈ D.gadgetValues w
  | 0 => by simpa using hT
  | j + 1 => by
    have := D.gadgetValues_mul (gadgetValues_pow hT j) hT
    simpa only [← pow_succ] using this

/-- Read a two-mark sorted tensor of the physical edge on the native colours. -/
def nativePairRead : ((Fin 2 → Fin l ⊕ Fin r) → F.K) →ₗ[F.K] ((Bool → Fin (l + r)) → F.K) where
  toFun g x := g (finSumFinEquiv.symm ∘ x ∘ finTwoEquiv)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Theorem 29.1 at two marks: a native gadget value is, up to a nonzero
scalar, the native reading of a physical sorted tensor. -/
theorem gadgetValues_ray {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (w : Bool → Fin 2) {T : (Bool → Fin (l + r)) → F.K}
    (hT : T ∈ D.gadgetValues w) :
    ∃ g ∈ sortedMarkedTensors (Matrix.of B) (w ∘ finTwoEquiv),
      projectiveRay F.K T = projectiveRay F.K (nativePairRead g) := by
  obtain ⟨V, E, _, _, G, plane, sort, hsort, rfl⟩ := hT
  let A : Gad := ⟨V, E, G, plane⟩
  refine ⟨_, ⟨V, E, inferInstance, inferInstance, A.toGraph, A.toGraph_drawing, sort ∘ Sum.inr,
    rfl⟩, ?_⟩
  have split : sort = Sum.elim w (sort ∘ Sum.inr) := by
    funext v; rcases v with b | v
    · exact hsort b
    · rfl
  have read : nativePairRead (typedBoundaryGraphValue A.toGraph (fun _ => doubleTable (Matrix.of B))
      shoreOf (Sum.elim (w ∘ finTwoEquiv) (sort ∘ Sum.inr))) =
      (κ ^ Fintype.card E) • typedBoundaryGraphValue G (fun _ => Matrix.of D.nativeTable)
        nativeColourTag sort := by
    funext x
    change typedBoundaryGraphValue A.toGraph _ shoreOf _ (finSumFinEquiv.symm ∘ x ∘ finTwoEquiv) = _
    rw [typedBoundaryGraphValue_portMap G A.toGraph finTwoEquiv.symm finTwoEquiv.symm.surjective
      (fun _ => rfl) (fun _ => rfl)]
    have hx : (finSumFinEquiv.symm ∘ x ∘ finTwoEquiv) ∘ finTwoEquiv.symm = finSumFinEquiv.symm ∘ x := by
      funext b; simp
    have hs : (Sum.elim (fun i => (w ∘ finTwoEquiv) (finTwoEquiv.symm i)) (sort ∘ Sum.inr)) = sort := by
      rw [split]; funext v; rcases v with b | v <;> simp
    rw [hx, hs, typed_doubleTable_eq D κ scaled]
    rfl
  rw [read, projectiveRay_smul_nonzero F.K _ (pow_ne_zero _ live)]

/-- Finite raw type of the physical edge gives finitely many rays of the
native gadget values at each pair of terminal sorts. -/
theorem finite_gadgetValueRays {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (frt : SortedFRT (Matrix.of B)) (w : Bool → Fin 2) :
    (projectiveRay F.K '' D.gadgetValues w).Finite := by
  have source := (sortedFRT_iff_distinct (Matrix.of B)).mp frt 2 (w ∘ finTwoEquiv)
  apply finite_projectiveRay_of_linear_cover _ _ (fun _ : Unit => nativePairRead) source
  intro T hT
  obtain ⟨g, hg, ray⟩ := D.gadgetValues_ray live scaled w hT
  exact ⟨(), g, hg, ray⟩

/-- Parallel powers: every native gadget value has torsion ratios. -/
theorem gadgetValues_hasTorsionRatios {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (frt : SortedFRT (Matrix.of B)) {w : Bool → Fin 2}
    {T : (Bool → Fin (l + r)) → F.K} (hT : T ∈ D.gadgetValues w) : HasTorsionRatios T := by
  apply hasTorsionRatios_of_finite_powerRays
  apply (D.finite_gadgetValueRays live scaled frt w).subset
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, D.gadgetValues_pow hT j, rfl⟩

/-- Theorem 29.1, binary part: finite raw type of the physical edge gives a
finite binary frame of the two oriented native tables. -/
theorem finite_nativeOrientedBinaryRays_of_sortedFRT [Nonempty (Fin l)] [Nonempty (Fin r)]
    {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (frt : SortedFRT (Matrix.of B)) :
    (projectiveRay F.K '' {M | PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) M}).Finite := by
  let _ : NumberField F.K := F.numberField
  have inhabited (s : Fin 2) : Nonempty {x : Fin (l + r) // nativeColourTag x = s} := by
    fin_cases s
    · exact ⟨⟨finSumFinEquiv (.inl (Classical.arbitrary _)), by
        rw [nativeColourTag_eq_shoreOf, Equiv.symm_apply_apply]; rfl⟩⟩
    · exact ⟨⟨finSumFinEquiv (.inr (Classical.arbitrary _)), by
        rw [nativeColourTag_eq_shoreOf, Equiv.symm_apply_apply]; rfl⟩⟩
  have ambient : 0 < Fintype.card (Fin (l + r)) := by
    obtain ⟨⟨x, _⟩⟩ := inhabited 0
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  refine finite_ambientBinaryFrame_of_sortForcing D.nativeOrientedTable nativeColourTag id
    (fun s => 1 - s) D.nativeOrientedTable_support ambient inhabited ?_
  intro V E _ _ G plane labels sort valid
  rw [D.typedBoundaryGraphValue_nativeOriented G labels sort valid]
  exact D.gadgetValues_hasTorsionRatios live scaled frt
    ⟨V, E, inferInstance, inferInstance, G, plane, sort, fun _ => rfl, rfl⟩

/-- A class with `size` colours has zeroth moment `size`. -/
theorem classMoment_zero_of_card {K : Type} [Field K] {colours classes : ℕ}
    (classOf : Fin colours → Fin classes) (amplitude : Fin colours → K) (i : Fin classes)
    {size : ℕ} (card : Fintype.card {x // classOf x = i} = size) :
    classMoment classOf amplitude i 0 = (size : K) := by
  unfold classMoment
  simp only [pow_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← card, Fintype.card_subtype]

/-- Row orthogonality of the core excludes proportional distinct rows. -/
theorem eq_of_proportional_rows {K ι κ : Type} [Field K] [CharZero K] [Fintype κ] [DecidableEq ι]
    {M : ι → κ → K} {e q : ℕ} (qPos : 0 < q)
    (ortho : ∀ i i', ∑ j, M i j * M i' j ^ e = if i = i' then (q : K) else 0)
    (i i' : ι) (s : K) (sLive : s ≠ 0) (prop : ∀ k, M i k = s * M i' k) : i = i' := by
  by_contra ne
  have h := ortho i i'
  rw [ite_eq_right ne] at h
  simp only [prop, mul_assoc, ← Finset.mul_sum] at h
  rw [ortho i' i', ite_eq_left rfl] at h
  exact mul_ne_zero sLive (Nat.cast_ne_zero.mpr qPos.ne') h

/-- Theorem 29.1 (with Section 6): finite raw type of the physical
edge `B = κ · (phased block of D)` gives finitely many unmarked rays of the
normalized completed palette at every boundary word. The core is
orthogonal with order `q`, the classes have one size on each shore and the
coupon exponent is the period. -/
theorem finite_unmarkedNormalizedRays_of_sortedFRT {q : ℕ}
    (D : TwinPhaseCompletionData F l r q q) {B : Fin l → Fin r → F.K} {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (frt : SortedFRT (Matrix.of B))
    (coupon : D.couponExponent = D.period) (wide : 2 ≤ D.period) (qPos : 0 < q)
    {leftSize rightSize : ℕ} (leftPos : 0 < leftSize) (rightPos : 0 < rightSize)
    (leftCard : ∀ i, Fintype.card {x // D.leftClass x = i} = leftSize)
    (rightCard : ∀ j, Fintype.card {y // D.rightClass y = j} = rightSize)
    (periodic : ∀ i j, D.core i j ^ D.period = 1)
    (rows : ∀ i i', ∑ j, D.core i j * D.core i' j ^ (D.period - 1) = if i = i' then (q : F.K) else 0)
    (columns : ∀ j j', ∑ i, D.core i j * D.core i j' ^ (D.period - 1) =
      if j = j' then (q : F.K) else 0)
    {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite := by
  let _ : CharZero F.K := F.charZero
  have nonemptyClass {m k : ℕ} (cls : Fin m → Fin k) {size : ℕ} (pos : 0 < size)
      (card : ∀ i, Fintype.card {x // cls x = i} = size) : Function.Surjective cls := fun i => by
    have : 0 < Fintype.card {x // cls x = i} := (card i).symm ▸ pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have leftOnto := nonemptyClass D.leftClass leftPos leftCard
  have rightOnto := nonemptyClass D.rightClass rightPos rightCard
  have : Nonempty (Fin l) := ⟨(leftOnto ⟨0, qPos⟩).choose⟩
  have : Nonempty (Fin r) := ⟨(rightOnto ⟨0, qPos⟩).choose⟩
  have entryLive (i j : Fin q) : D.core i j ≠ 0 := fun z => by
    have := periodic i j
    rw [z, zero_pow (by omega)] at this
    exact zero_ne_one this
  have reduced : D.HasReducedCore := D.hasReducedCore_of_shores leftOnto rightOnto
    (fun i => ⟨⟨0, qPos⟩, entryLive _ _⟩) (fun j => ⟨⟨0, qPos⟩, entryLive _ _⟩)
    (fun i i' s sLive prop => eq_of_proportional_rows qPos rows i i' s sLive prop)
    (fun j j' s sLive prop => eq_of_proportional_rows (M := fun j i => D.core i j) qPos columns
      j j' s sLive prop)
  have qLive : (q : F.K) ≠ 0 := Nat.cast_ne_zero.mpr qPos.ne'
  let Z : D.UniformZerothMoments :=
    { left := Units.mk0 (leftSize : F.K) (Nat.cast_ne_zero.mpr leftPos.ne')
      right := Units.mk0 (rightSize : F.K) (Nat.cast_ne_zero.mpr rightPos.ne')
      leftMoment := fun i => classMoment_zero_of_card _ _ i (leftCard i)
      rightMoment := fun j => classMoment_zero_of_card _ _ j (rightCard j) }
  have exponentPos : 0 < D.period - 1 := by omega
  have exponentSucc : D.period - 1 + 1 = D.period := by omega
  have balance {m k : ℕ} (cls : Fin m → Fin k) {size : ℕ}
      (card : ∀ i, Fintype.card {x // cls x = i} = size) (i : Fin k) :
      (∑ x : Fin m with cls x = i, (1 : F.K)) = size := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card i, Fintype.card_subtype]
  have leftTwin := D.leftNativeTwinIndicator_actual (rightSize : F.K) (q : F.K)
    (Nat.cast_ne_zero.mpr rightPos.ne') qLive (D.period - 1) exponentPos
    (fun b => by rw [exponentSucc]; exact D.rightPhase_pow b) (balance D.rightClass rightCard) rows
  have rightTwin := D.rightNativeTwinIndicator_actual (leftSize : F.K) (q : F.K)
    (Nat.cast_ne_zero.mpr leftPos.ne') qLive (D.period - 1) exponentPos
    (fun a => by rw [exponentSucc]; exact D.leftPhase_pow a) (balance D.leftClass leftCard) columns
  let source := Set.range D.nativeOrientedTable
  let extra : Set (Matrix (Fin (l + r)) (Fin (l + r)) F.K) :=
    {D.leftNativeTwinIndicator, D.rightNativeTwinIndicator}
  have base := D.finite_nativeOrientedBinaryRays_of_sortedFRT live scaled frt
  have allowed (A : Matrix (Fin (l + r)) (Fin (l + r)) F.K) (mem : A ∈ source ∪ extra) :
      PlanarBinaryGraphValue source A := by
    rcases mem with primary | additional
    · exact .of_label source A primary
    · simp only [extra, Set.mem_insert_iff, Set.mem_singleton_iff] at additional
      rcases additional with rfl | rfl
      · exact leftTwin
      · exact rightTwin
  have enlarged := finite_binaryGraphRays_of_actualLabels source (source ∪ extra) allowed base
  let colour : Fin (l + r) := finSumFinEquiv (.inl (Classical.arbitrary _))
  have : Nonempty (Fin (l + r)) := ⟨colour⟩
  have frame := finite_orderedBoundaryGraphRays_of_exactBinaryFrame F (insert 1 (source ∪ extra))
    (((Set.finite_range D.nativeOrientedTable).union (by simp [extra])).insert _)
    (finite_planarBinaryGraphRays_insert_equality _ colour enlarged) n
  have completed := D.finite_unmarkedCompletedProductRays_of_nativeFrame word reduced Z
    (by rw [coupon]; exact D.period_pos) (by rw [coupon]; exact periodic) frame
  exact completed.subset (D.unmarkedNormalizedRays_subset_completed (word := word))

/-- Lemma 9.1 at the lift data of `PrimaryNecessity`: for a multiple `h`
of the lift period and the dephased lift `D` of `exists_twinPhaseData`,
physical finite raw type gives finite unmarked rays of the normalized
completed palette at every boundary word. -/
theorem finite_unmarkedNormalizedRays_of_lift {B : Fin l → Fin r → F.K}
    (L : SymPlGH.Assembly.PeriodicLift fun x y => F.complexEmbedding (B x y))
    (frt : SortedFRT (Matrix.of B)) {h : ℕ} (hpos : 0 < h) (hdiv : L.period ∣ h)
    (D : TwinPhaseCompletionData F l r L.order L.order) (κ : F.K)
    (period : D.period = h) (coupon : D.couponExponent = h)
    (left : D.leftClass = L.rowClass) (right : D.rightClass = L.colClass) (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (gauge : ∃ ρ σ : Fin L.order → ℂ, (∀ a, ρ a ^ h = 1) ∧ (∀ b, σ b ^ h = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * L.core a b * σ b)
    {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite := by
  obtain ⟨ρ, σ, hρ, hσ, read⟩ := gauge
  have Ltors (a b : Fin L.order) : L.core a b ^ h = 1 := by
    obtain ⟨k, rfl⟩ := hdiv
    rw [pow_mul, L.core_pow_period, one_pow]
  obtain ⟨periodic, rows, columns⟩ :=
    coreLaws_of_gauge hpos D.core L.core L.hadamard Ltors ρ σ hρ hσ read
  have wide : 2 ≤ h := L.two_le_period.trans (Nat.le_of_dvd hpos hdiv)
  subst period
  exact D.finite_unmarkedNormalizedRays_of_sortedFRT live scaled frt coupon wide L.order_pos
    L.rowSize_pos L.colSize_pos (fun i => by rw [left]; exact L.row_card i)
    (fun j => by rw [right]; exact L.col_card j) periodic rows columns word

end SymPlGH.TwoSorted.TwinPhaseCompletionData
