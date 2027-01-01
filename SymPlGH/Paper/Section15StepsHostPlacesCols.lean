module

public import SymPlGH.Paper.Section15StepsBothSidesAssembly
public import SymPlGH.Paper.Section15StepsHostPlaces
public import SymPlGH.Paper.Section15StepsRangeLemmaOnRange
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsListBanksRange

/-!
# Section 15.11, Lemma 15.51 ((10g)): every place survives in the host, columns

The action `r₁(y)` of a place `y = p_{c₁}` at the inner junction of the host `(V Vᵛ)^c` is a realisable projection
commuting with the projection `l(p_c) r(p_c)` of the host, and `r₁(y) l(p_c) r(p_c)` fixes the vector
`p_c p_{c₁} ⊗ w̃ ⊗ w̃̄`, which is transparent for the passage `c_R` of the fine classes of columns through the host: the
product of two places is transparent for the passage `ρ'` of the fine classes of columns through the lists, and the
seed for the passage through the string. By the range lemma (Lemma 13.3) the projection commutes with `c_R`, and
so does `r₁(y)` (15.hostplaces).

* `junctionAction_place_herm`, `junctionAction_place_idem`, `junctionAction_place_realisable`: the action of a place
  at a junction is a realisable projection;
* `junctionAction_seed`: `r_{|S|}(y) (ξ ⊗ w̃_{S S'}) = ξ y ⊗ w̃_{S S'}`;
* `frameProd_place_ne`, `rhoPassR_placeProd_transparent`: the product of two places is not zero and is transparent
  for `ρ'`;
* `Corner.bothSides_hostPlacesCols`: (15.hostplaces) for the fine classes of columns, `HostPlacesCols`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z']

/-- Relabelling the coordinates on both sides is a reindexing. -/
theorem coordRelabel_mul_mul_coordRelabel (e : Y ≃ Z) (A : Matrix Z Z' ℂ) (f : Z' ≃ Y') :
    coordRelabel e * A * coordRelabel f = A.submatrix e f.symm := by
  ext y y'
  rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm y')]
  · rw [coordRelabel_apply, Equiv.apply_symm_apply, if_pos rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (e y)]
    · rw [coordRelabel_apply, if_pos rfl, one_mul]; rfl
    · intro z _ hz; rw [coordRelabel_apply, if_neg (Ne.symm hz), zero_mul]
    · simp
  · intro z _ hz
    rw [coordRelabel_apply, if_neg (fun h => hz (by rw [← h, Equiv.symm_apply_apply])), mul_zero]
  · simp

/-- Relabelling the coordinates twice on both sides is a reindexing. -/
theorem coordRelabel_two_mul_two {A B Cc E F' H : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Cc] [DecidableEq Cc] [Fintype E] [DecidableEq E] [Fintype F'] [DecidableEq F'] [Fintype H] [DecidableEq H]
    (e1 : A ≃ B) (e2 : B ≃ Cc) (K : Matrix Cc E ℂ) (e3 : E ≃ F') (e4 : F' ≃ H) :
    coordRelabel e1 * coordRelabel e2 * K * coordRelabel e3 * coordRelabel e4 =
      K.submatrix (e1.trans e2) (e3.trans e4).symm := by
  rw [coordRelabel_mul_coordRelabel, Matrix.mul_assoc _ (coordRelabel e3), coordRelabel_mul_coordRelabel,
    coordRelabel_mul_mul_coordRelabel]

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The action of a place at a junction is self-adjoint.** -/
theorem junctionAction_place_herm (S S' : List Bool) {y : G → ℂ} (hy : IsPlace M sort y) :
    (junctionAction (shoreKindCharts M) sort S S' y)ᴴ = junctionAction (shoreKindCharts M) sort S S' y := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hy
  rw [junctionAction, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    adjRight_place_herm sort _ (shore_flipsL M hl ha) (shore_flipsR M hr hb)]

/-- **The action of a place at a junction is idempotent.** -/
theorem junctionAction_place_idem (S S' : List Bool) {y : G → ℂ} (hy : IsPlace M sort y) :
    junctionAction (shoreKindCharts M) sort S S' y * junctionAction (shoreKindCharts M) sort S S' y =
      junctionAction (shoreKindCharts M) sort S S' y := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hy
  rw [junctionAction, ← submatrix_equiv_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    adjRight_place_idem sort _ (shore_flipsL M hl ha) (shore_flipsR M hr hb)]

/-- **The action at a junction on a vector beside the seed**: the seed is transparent for the coarse label wires,
so `r_{|S|}(y) (ξ ⊗ w̃_{S S'}) = ξ y ⊗ w̃_{S S'}`. -/
theorem junctionAction_seed (S S' : List Bool) (ξ y : G → ℂ) :
    junctionAction (shoreKindCharts M) sort S S' y *ᵥ tensorVec ξ (Corner.strSeed M (S ++ S')) =
      tensorVec ((shoreFamily M).frameProd sort ξ y) (Corner.strSeed M (S ++ S')) := by
  have hsplit : ∀ t : strType q (S ++ S'), Corner.strSeed M (S ++ S') t =
      Corner.strSeed M S (strAppendEquiv S S' t).1 * Corner.strSeed M S' (strAppendEquiv S S' t).2 := by
    induction S with
    | nil =>
      intro t
      change Corner.strSeed M S' t = 1 * Corner.strSeed M S' t
      rw [one_mul]
    | cons b S ih =>
      intro t
      obtain ⟨u, t'⟩ := t
      change (if b then Corner.legSeed M u else star (Corner.legSeed M u)) * Corner.strSeed M (S ++ S') t' = _
      rw [ih t']
      show (if b then Corner.legSeed M u else star (Corner.legSeed M u)) *
          (Corner.strSeed M S (strAppendEquiv S S' t').1 * Corner.strSeed M S' (strAppendEquiv S S' t').2) =
        ((if b then Corner.legSeed M u else star (Corner.legSeed M u)) *
          Corner.strSeed M S (strAppendEquiv S S' t').1) * Corner.strSeed M S' (strAppendEquiv S S' t').2
      ring
  have hv : tensorVec ξ (Corner.strSeed M (S ++ S')) ∘ (strSplit sort S S').symm =
      tensorVec (tensorVec ξ (Corner.strSeed M S)) (Corner.strSeed M S') := by
    funext ⟨⟨g, s⟩, s'⟩
    simp only [Function.comp_apply, tensorVec, strSplit, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
      Prod.map_apply, id_eq, hsplit, Equiv.apply_symm_apply, mul_assoc]
  have hv' : tensorVec ((shoreFamily M).frameProd sort ξ y) (Corner.strSeed M (S ++ S')) =
      tensorVec (tensorVec ((shoreFamily M).frameProd sort ξ y) (Corner.strSeed M S)) (Corner.strSeed M S') ∘
        strSplit sort S S' := by
    funext ⟨g, t⟩
    simp only [Function.comp_apply, tensorVec, strSplit, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply, hsplit, mul_assoc]
  have hc := seedCoarse M sort S ξ y
  rw [junctionAction, Matrix.submatrix_mulVec_equiv, hv, kronecker_mulVec_tensorVec, Matrix.one_mulVec, hv']
  congr 1
  exact congrArg (fun w => tensorVec w (Corner.strSeed M S')) hc

/-- **The product of two places is not zero**: the tuple of the reference classes lies in both. -/
theorem frameProd_place_ne {pc y : G → ℂ} (hpc : IsPlace M sort pc) (hy : IsPlace M sort y) :
    (shoreFamily M).frameProd sort pc y ≠ 0 := by
  let refAt : (s : Bool) → (shoreFamily M).X s := fun s =>
    Bool.rec (motive := fun s => (shoreFamily M).X s) charts.left.referenceClass charts.right.referenceClass s
  let z0 : G := fun i => refAt (sort i)
  have keyL : ∀ (i : Fin N) (hi : sort i = false) (a : (shoreFamily M).X (sort i)),
      HEq a charts.left.referenceClass → z0 i = a := by
    intro i hi a ha
    apply eq_of_heq
    refine HEq.trans ?_ ha.symm
    change HEq (refAt (sort i)) charts.left.referenceClass
    rw [hi]
    exact HEq.rfl
  have keyR : ∀ (i : Fin N) (hi : sort i = true) (a : (shoreFamily M).X (sort i)),
      HEq a charts.right.referenceClass → z0 i = a := by
    intro i hi a ha
    apply eq_of_heq
    refine HEq.trans ?_ ha.symm
    change HEq (refAt (sort i)) charts.right.referenceClass
    rw [hi]
    exact HEq.rfl
  have hz : ∀ {w : G → ℂ}, IsPlace M sort w → w z0 = 1 ∧ ∀ ξ : G → ℂ,
      (shoreFamily M).frameProd sort w ξ z0 = ξ z0 := by
    intro w hw
    obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hw
    have fa := shore_flipsL M hl ha
    have fb := shore_flipsR M hr hb
    have hL := listLeft_place (F := shoreFamily M) sort fa fb
    have hl0 := keyL lnum hl a ha
    have hr0 := keyR rnum hr b hb
    have hind : placeInd sort lnum rnum a b z0 = 1 := by simp [placeInd, hl0, hr0]
    have h1 : ∀ ξ : G → ℂ, (shoreFamily M).frameProd sort (place (shoreFamily M) sort lnum rnum a b) ξ z0 = ξ z0 := by
      intro ξ
      rw [← listLeft_mulVec, hL, Matrix.mulVec_diagonal, hind, one_mul]
    refine ⟨?_, h1⟩
    have hu := h1 ((shoreFamily M).frameUnit sort)
    have e : (shoreFamily M).frameProd sort (place (shoreFamily M) sort lnum rnum a b) ((shoreFamily M).frameUnit sort) =
        place (shoreFamily M) sort lnum rnum a b := by
      rw [← listLeft_mulVec]
      funext z
      simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
      exact listLeft_rowSum sort _ z
    rw [e] at hu
    rw [hu]
    simp [CodeFamily.frameUnit]
  intro h0
  have e1 := (hz hpc).2 y
  rw [h0, (hz hy).1] at e1
  exact zero_ne_one e1

end Shores

section Concrete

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

open WordChart

include xfer roots conj keep positive in
/-- **The action of a place at a junction is realisable**: the string is split at the junction, the place acts
from the right on the first part beside the identity of the second, and the parts are joined again. -/
theorem junctionAction_place_realisable {N : ℕ} (sort : Fin (N + 1) → Bool) (S₁ S₂ : List Bool)
    {y : (shoreFamily M).Tup sort → ℂ} (hy : IsPlace M sort y) :
    (shoreKindCharts M).Realisable sort (S₁ ++ S₂) (S₁ ++ S₂) (junctionAction (shoreKindCharts M) sort S₁ S₂ y) := by
  have hA := (kindList_place_actions_realisable M xfer roots sort conj keep hy ((shoreKindCharts M).strCarrier S₁)
    ((shoreKindCharts M).legString S₁) (legString_wire (M := M) C positive S₁)
    (fun s => strCarrier_pass_mem_side M xfer C positive s S₁)).2
  have hLw := listChart_wire (M := M) xfer positive sort
  have hVw := legString_wire (M := M) C positive S₁
  have hWw := legString_wire (M := M) C positive S₂
  have h3 := hA.tensor hWw
  have s1 := hLw.tensor (legString_split_realisable M positive S₁ S₂)
  have s2 := Realisable.assocL hLw hVw hWw
  have s4 := Realisable.assocR hLw hVw hWw
  have s5 := hLw.tensor (legString_join_realisable M positive S₁ S₂)
  refine (s1.comp (s2.comp (h3.comp (s4.comp s5)))).of_eq ?_
  rw [one_kron_coordRelabel, one_kron_coordRelabel]
  rw [coordRelabel_two_mul_two, junctionAction]
  congr 1

/-- **The action of a central element at a junction keeps the string returning to a place.** -/
theorem junctionAction_returning_comm {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (S₁ S₂ : List Bool) {y : (shoreFamily M).Tup sort → ℂ}
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    junctionAction (shoreKindCharts M) sort S₁ S₂ y * returning (shoreKindCharts M) sort pc (S₁ ++ S₂) =
      returning (shoreKindCharts M) sort pc (S₁ ++ S₂) * junctionAction (shoreKindCharts M) sort S₁ S₂ y := by
  change junctionAction (shoreKindCharts M) sort S₁ S₂ y *
      (adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S₁ ++ S₂)) pc) =
    adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S₁ ++ S₂)) pc *
      junctionAction (shoreKindCharts M) sort S₁ S₂ y
  rw [← Matrix.mul_assoc, junctionAction_adjLeft_comm, Matrix.mul_assoc, junctionAction_adjRight_comm S₁ S₂ y hy,
    Matrix.mul_assoc]

include positive in
/-- **The product of two places is transparent for the passage `ρ'`** of the fine classes of columns through the
lists: `ρ'` respects the product of the lists, and each place is transparent. -/
theorem rhoPassR_placeProd_transparent {N : ℕ} (sort : Fin N → Bool) {pc y : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (hy : IsPlace M sort y) :
    Transparent (listRhoPass (shoreFamily M) sort M.DR) ((shoreFamily M).frameProd sort pc y) := by
  have h := (Transparent.successive (rhoPassR_place_transparent M sort hpc)
    (rhoPassR_place_transparent M sort hy)).map (rhoPass_mul (shoreFamily M) sort M.DR)
  have e : (shoreFamily M).frameMul sort *ᵥ Evaluation.Frames.tensorVec pc y = (shoreFamily M).frameProd sort pc y := by
    funext z
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Evaluation.Frames.tensorVec, CodeFamily.frameProd,
      mul_assoc]
  rwa [e] at h

namespace Corner

include xfer roots conj keep positive d in
/-- **Every place survives in the host, columns** (Lemma 15.51, (15.hostplaces)): the action of every place `p_{c₁}`
at the inner junction of the host `(V Vᵛ)^c` commutes with the passage `c_R` of the fine classes of columns through
the host. -/
theorem bothSides_hostPlacesCols {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    HostPlacesCols M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T) := by
  intro y hy
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  set c := colsPass M sort pc [true, false] with hcdef
  set R := returning (shoreKindCharts M) sort pc [true, false] with hRdef
  set J : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) ((shoreFamily M).Tup sort × strType q [true, false]) ℂ :=
    junctionAction (shoreKindCharts M) sort [true] [false] y with hJdef
  change c * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ J) =
    (J ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c
  have hc : PassageOnRange R c := colsPass_onRange M xfer roots conj keep positive d hfinC sort hpc [true, false]
  have hRh : Rᴴ = R := returning_herm M hpc [true, false]
  have hRR : R * R = R := returning_idem' M hpc [true, false]
  have hJh : Jᴴ = J := junctionAction_place_herm M sort [true] [false] hy
  have hJJ : J * J = J := junctionAction_place_idem M sort [true] [false] hy
  have hJR : J * R = R * J :=
    junctionAction_returning_comm M sort [true] [false] (isPlace_letterFacts M sort y hy).2.1
  -- the projection `r₁(y) l(p_c) r(p_c)`
  have hP : IsOrthProjection (J * R) := by
    refine ⟨?_, ?_⟩
    · calc J * R * (J * R) = J * J * (R * R) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, ← hJR]; simp only [Matrix.mul_assoc]
        _ = J * R := by rw [hJJ, hRR]
    · rw [conjTranspose_mul, hRh, hJh, hJR]
  have hPQ : J * R * R = J * R := by rw [Matrix.mul_assoc, hRR]
  -- the anchor `p_c y ⊗ w̃ ⊗ w̃̄`
  set v := Evaluation.Frames.tensorVec ((shoreFamily M).frameProd sort pc y) (strSeed M [true, false]) with hvdef
  have hRv : R *ᵥ v = v := by
    obtain ⟨A, -, -, hAs, e⟩ := returning_place_split M hpc [true, false]
    rw [hvdef, hRdef, e, kronecker_mulVec_tensorVec', ← Matrix.mulVec_mulVec, hAs, refBlock_seed, ← listLeft_mulVec,
      Matrix.mulVec_mulVec, (listLeft_isPlace M hpc).2.1]
  have hJv : J *ᵥ v = v := by
    have hyy := (isPlace_letterFacts M sort y hy).1
    have e := junctionAction_seed M sort [true] [false] ((shoreFamily M).frameProd sort pc y) y
    refine e.trans ?_
    congr 1
    rw [frameProd_eq_listRight, frameProd_eq_listRight, Matrix.mulVec_mulVec, ← listRight_mul, hyy]
  have hPv : (J * R) *ᵥ v = v := by rw [← Matrix.mulVec_mulVec, hRv, hJv]
  have hv0 : v ≠ 0 := by
    obtain ⟨⟨z, t⟩, hzt⟩ := Function.ne_iff.mp (stringSeedAt_ne M sort hpc [true, false])
    have hst : strSeed M [true, false] t ≠ 0 := fun h0 => hzt (by simp [stringSeedAt, h0])
    obtain ⟨z', hz'⟩ := Function.ne_iff.mp (frameProd_place_ne M sort hpc hy)
    intro h0
    have := congrFun h0 (z', t)
    simp only [hvdef, Evaluation.Frames.tensorVec, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact hz' h
    · exact hst h
  -- the anchor is transparent
  have hvt : Transparent c v := by
    have ht : Transparent (colListPass M sort [true, false]) v :=
      Transparent.successive (rhoPassR_placeProd_transparent M positive sort hpc hy) (stripPassC_seed M hfinC [true, false])
    have h := (colsTheta_data M sort hpc [true, false]).transparent hRv ht
    rwa [hRv] at h
  -- finite type
  have hfin : FinitePowerRays (transportedProjection c (J * R)) := by
    obtain ⟨Mi⟩ := exists_localComplexMirror C
    let Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period) :=
      ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
    have hmem := (colsPass_realisable M xfer roots conj keep positive d hfinC sort hpc [true, false]).adjoint C conj keep
    erw [conjTranspose_conjTranspose] at hmem
    have hJr := junctionAction_place_realisable M xfer roots conj keep positive sort [true] [false] hy
    have hRr := kindList_returning_realisable M xfer roots conj keep sort positive hpc [true, false]
    have hPr := hRr.comp hJr
    haveI : Nonempty (shoreFineWires M d).SR := inferInstanceAs (Nonempty pair.leftSupport)
    exact finitePowerRays_transportedProjection_of_passage Ad (shoreFineWires M d).wordR.iso
      (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true, false])).iso
      (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true, false])).iso
      (C.finite_markedRays_of_rawType finite _) hmem (fineWireR_wire xfer d) hPr
  have key := passOnRange_proj_comm hc hRh hRR hP hPQ hv0 hPv hvt hfin
  calc c * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ J)
      = c * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ J) := by rw [passOnRange_mul_range hc]
    _ = c * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (J * R)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJR]
    _ = ((J * R) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c := key
    _ = (J ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c := by
        rw [← Matrix.mul_one (1 : Matrix pair.leftSupport pair.leftSupport ℂ), Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_assoc, passOnRange_range_mul hc]

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
