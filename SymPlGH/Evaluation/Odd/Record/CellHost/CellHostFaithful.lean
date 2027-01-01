module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Decision.Spaces.Pair.CornerSum
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host of the vacua at the cell is faithful, and its components cover the unit (Lemma 15.16)

Section 15 (a realization of a probe carries its unit to a nonzero multiple of the nested
cup, whose squared norm is a nonzero multiple of the identity of the unit), Lemma 15.17, Lemma 15.16 (the
twisted vacuum of the two lifts and the components of the endomorphisms of the unit).

* `Pair.eq_zero_of_lact_eq_zero`: if a state `η` of an object `H` has `η η' = c · 1` for some `η'` and `c ≠ 0`, then
  a closed arrow acting by zero on `H` is zero (`z η = η (z · 1_H)`); `Pair.eq_sum_of_lact_eq_sum`: so closed arrows
  with equal actions on `H` are equal.
* `UnitRealization.unit_norm`: the unit of a realized probe has squared norm `κ κ̄ n` times the identity;
  `LiftVacuum.alg_unit_norm`: the unit of the vacuum algebra of a lift has squared norm `k'(s)² c` when the unit of
  its probe has squared norm `c`; `liftHost_unit_norm`: the unit of the twisted host of the two vacua has squared
  norm the product of the two.
* `liftHost_faithful`: **the twisted host is faithful**: a closed arrow acting by zero on it is zero;
  `liftHost_eq_sum_of_lact`: a natural projection covered on the host by closed arrows is their sum.
* At the cell: `cellHost_faithful`; `cellLast_pos_eq_sum`: the components of the position of the cell
  (`cellLast_components`) sum to the position; `cellLast_components_one`: the components of the whole unit carry
  nonzero vacua and sum to the identity of the unit.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Faithfulness from a state of full support -/

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

without_info_trees
variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]

/-- **A closed arrow acting by zero on an object with a state of full support is zero**: if `η η' = c · 1` with
`c ≠ 0`, then `c z = z η η' = η (z · 1_H) η' = 0`. -/
theorem eq_zero_of_lact_eq_zero {H : K} (η : 𝟙_ K ⟶ H) (η' : H ⟶ 𝟙_ K) {c : ℂ} (hc : c ≠ 0)
    (hη : η ≫ η' = c • 𝟙 (𝟙_ K)) {z : 𝟙_ K ⟶ 𝟙_ K} (hz : lact z H = 0) : z = 0 := by
  have h1 : z ≫ η = η ≫ lact z H := by
    have h := lact_natural z η
    rwa [lact_unit] at h
  have h2 : c • z = 0 := by
    calc c • z = z ≫ η ≫ η' := by rw [hη, Linear.comp_smul, Category.comp_id]
      _ = 0 := by rw [← Category.assoc, h1, hz, Limits.comp_zero, Limits.zero_comp]
  exact (smul_eq_zero.mp h2).resolve_left hc

/-- **Closed arrows with equal actions on an object with a state of full support are equal**, in the form needed for a
cover by finitely many closed arrows. -/
theorem eq_sum_of_lact_eq_sum {H : K} (η : 𝟙_ K ⟶ H) (η' : H ⟶ 𝟙_ K) {c : ℂ} (hc : c ≠ 0)
    (hη : η ≫ η' = c • 𝟙 (𝟙_ K)) {ι : Type} (s : Finset ι) (e : 𝟙_ K ⟶ 𝟙_ K) (o : ι → (𝟙_ K ⟶ 𝟙_ K))
    (h : lact e H = ∑ i ∈ s, lact (o i) H) : e = ∑ i ∈ s, o i := by
  have h0 : lact (e - ∑ i ∈ s, o i) H = 0 := by
    have hadd := lact_add (e - ∑ i ∈ s, o i) (∑ i ∈ s, o i) H
    rw [sub_add_cancel, lact_sum, h] at hadd
    have h' := congrArg (fun f => f - ∑ i ∈ s, lact (o i) H) hadd
    simp only [sub_self, add_sub_cancel_right] at h'
    exact h'.symm
  exact sub_eq_zero.mp (eq_zero_of_lact_eq_zero η η' hc hη h0)

end SymPlGH.Decision.Spaces.Pair

/-! ### The units of the probes, of the vacua and of the twisted host -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- **The unit of a realized probe has squared norm `κ κ̄ n` times the identity** (Section 15): the realization is an
isometry carrying the unit to `κ` times the nested cup, whose squared norm is `n` times the identity. -/
theorem UnitRealization.unit_norm {D : ChainData d act} {s : D.ProbeSide} (U : D.UnitRealization s) :
    s.probe.unit ≫ d.adjoint s.probe.unit = (U.κ * (starRingEnd ℂ) U.κ * U.n) • 𝟙 (𝟙_ C) := by
  have hadj : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), d.adjoint (c • f) = (starRingEnd ℂ) c • d.adjoint f :=
    fun c f => LinearMap.map_smulₛₗ _ _ _
  calc s.probe.unit ≫ d.adjoint s.probe.unit
      = (s.probe.unit ≫ U.incl) ≫ d.adjoint (s.probe.unit ≫ U.incl) := by
        rw [d.adjoint_comp, Category.assoc, reassoc_of% U.incl_iso]
    _ = (U.κ • D.nestedCup U.pos) ≫ d.adjoint (U.κ • D.nestedCup U.pos) := by rw [U.unit_eq]
    _ = (U.κ * (starRingEnd ℂ) U.κ * U.n) • 𝟙 (𝟙_ C) := by
        rw [hadj, Linear.smul_comp, Linear.comp_smul, U.norm_eq, smul_smul, smul_smul, mul_assoc]

/-- The squared norm of the unit of a realized probe is nonzero. -/
theorem UnitRealization.unit_norm_ne {D : ChainData d act} {s : D.ProbeSide} (U : D.UnitRealization s) :
    U.κ * (starRingEnd ℂ) U.κ * U.n ≠ 0 :=
  mul_ne_zero (mul_ne_zero U.κ_ne ((map_ne_zero _).mpr U.κ_ne)) U.n_ne

/-- **The tensor of two states of squared norms `a 1` and `b 1` has squared norm `a b 1`**, read through the left
unitor of the unit. -/
theorem unitTensor_norm_of {A B : C} (u : 𝟙_ C ⟶ A) (u' : 𝟙_ C ⟶ B) {a b : ℂ}
    (hu : u ≫ d.adjoint u = a • 𝟙 (𝟙_ C)) (hu' : u' ≫ d.adjoint u' = b • 𝟙 (𝟙_ C)) :
    ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u')) ≫ d.adjoint ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u')) = (a * b) • 𝟙 (𝟙_ C) := by
  have hlu : d.adjoint (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have htens : d.adjoint (u ⊗ₘ u') = d.adjoint u ⊗ₘ d.adjoint u' := by
    simp only [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
    exact whisker_exchange (d.adjoint u) (d.adjoint u')
  rw [d.adjoint_comp, hlu, htens, Category.assoc, ← Category.assoc (u ⊗ₘ u'),
    MonoidalCategory.tensorHom_comp_tensorHom, hu, hu', smul_tensorHom_left, smul_tensorHom_right, smul_smul,
    MonoidalCategory.id_tensorHom_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

section HostUnit

without_info_trees
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x)

/-- **The unit of the vacuum algebra of a lift has squared norm `k'(s)² c`** when the unit of its probe has squared
norm `c`: the unit is `k'(s)` times the unit of the probe read on the vacuum range, which the unit of the probe lies
in. -/
theorem LiftVacuum.alg_unit_norm {x : Bool} (W : LiftVacuum X x) {c : ℂ}
    (hc : (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c • 𝟙 (𝟙_ C)) :
    W.alg.unit.hom ≫ d.adjoint W.alg.unit.hom =
      (RangeClosure.k' W.s * RangeClosure.k' W.s * c) • 𝟙 (𝟙_ C) := by
  have hadj : ∀ {Y Z : C} (a : ℂ) (f : Y ⟶ Z), d.adjoint (a • f) = (starRingEnd ℂ) a • d.adjoint f :=
    fun a f => LinearMap.map_smulₛₗ _ _ _
  have hk : (starRingEnd ℂ) (RangeClosure.k' W.s) = RangeClosure.k' W.s := Complex.conj_ofReal _
  have hu : (S (side x)).probe.unit ≫ d.adjoint W.ι ≫ W.ι = (S (side x)).probe.unit := by
    rw [← Category.assoc, W.unit]
    exact W.state
  change (RangeClosure.k' W.s • ((S (side x)).probe.unit ≫ d.adjoint W.ι)) ≫
      d.adjoint (RangeClosure.k' W.s • ((S (side x)).probe.unit ≫ d.adjoint W.ι)) = _
  rw [hadj, hk, d.adjoint_comp, d.adjoint_adjoint, Linear.smul_comp, Linear.comp_smul, smul_smul,
    Category.assoc, reassoc_of% hu, hc, smul_smul]

/-- The squared norm of the unit of the vacuum algebra of a lift is nonzero when that of its probe is. -/
theorem LiftVacuum.alg_unit_norm_ne {x : Bool} (W : LiftVacuum X x) {c : ℂ} (hc : c ≠ 0) :
    RangeClosure.k' W.s * RangeClosure.k' W.s * c ≠ 0 := by
  have hs : (RangeClosure.k' W.s) ≠ 0 := by
    change ((Real.sqrt W.s : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr W.closure.pos).ne'
  exact mul_ne_zero (mul_ne_zero hs hs) hc

without_info_trees
variable (symm : LiftSymm real X)

/-- **The unit of the twisted host of the two vacua has squared norm the product of the squared norms of the units of
the two vacua** (Lemma 15.17): the twisted unit is `λ⁻¹ (η_true ⊗ η_false)`. -/
theorem liftHost_unit_norm {c : Bool → ℂ}
    (hc : ∀ x, (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c x • 𝟙 (𝟙_ C)) :
    (liftHost real ru X hru fix hut law V symm).unit ≫
        (AWords.dagger d (lobj X)).adjoint (liftHost real ru X hru fix hut law V symm).unit =
      ((RangeClosure.k' (V true).s * RangeClosure.k' (V true).s * c true) *
        (RangeClosure.k' (V false).s * RangeClosure.k' (V false).s * c false)) • 𝟙 _ := by
  apply InducedCategory.hom_ext
  have ht := LiftVacuum.alg_unit_norm X (V true) (hc true)
  have hf := LiftVacuum.alg_unit_norm X (V false) (hc false)
  change ((λ_ (𝟙_ C)).inv ≫ ((V true).alg.unit.hom ⊗ₘ (V false).alg.unit.hom)) ≫
      d.adjoint ((λ_ (𝟙_ C)).inv ≫ ((V true).alg.unit.hom ⊗ₘ (V false).alg.unit.hom)) = _
  exact unitTensor_norm_of _ _ ht hf

/-- **A closed arrow covered on the twisted host by finitely many closed arrows is their sum** (faithfulness of the
host). -/
theorem liftHost_eq_sum_of_lact {c : Bool → ℂ}
    (hc : ∀ x, (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c x • 𝟙 (𝟙_ C)) (hc0 : ∀ x, c x ≠ 0)
    {ι : Type} (s : Finset ι) (e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)))
    (o : ι → (𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))))
    (h : lact e (liftHost real ru X hru fix hut law V symm).obj =
      ∑ i ∈ s, lact (o i) (liftHost real ru X hru fix hut law V symm).obj) : e = ∑ i ∈ s, o i :=
  eq_sum_of_lact_eq_sum (liftHost real ru X hru fix hut law V symm).unit _
    (mul_ne_zero (LiftVacuum.alg_unit_norm_ne X (V true) (hc0 true))
      (LiftVacuum.alg_unit_norm_ne X (V false) (hc0 false)))
    (liftHost_unit_norm real ru X hru fix hut law V symm hc) s e o h

end HostUnit

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### At the cell of the last pair of slots -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.Strand_2

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped Notation.Pos

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **Closed arrows of the cell covering one another on the host are equal** (faithfulness of the host). -/
theorem cellHost_eq_sum_of_lact {ι : Type} (s : Finset ι)
    (e : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj)))
    (o : ι → (𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))))
    (h : lact e (HostN).obj = ∑ i ∈ s, lact (o i) (HostN).obj) : e = ∑ i ∈ s, o i :=
  Detectors.Alpha.liftHost_eq_sum_of_lact (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
    (c := fun b => ((UReal) b).κ * (starRingEnd ℂ) ((UReal) b).κ * ((UReal) b).n)
    (fun b => Detectors.Alpha.UnitRealization.unit_norm ((UReal) b))
    (fun b => Detectors.Alpha.UnitRealization.unit_norm_ne ((UReal) b)) s e o h

end SymPlGH.Evaluation.Odd.Record
