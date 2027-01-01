module

public import SymPlGH.Evaluation.Odd.Record.RouteMono

/-!
# The adjacent exchange of a monomial

See Section 15.

The neutral exchange of the letters at the positions `j, j + 1` of a word (`exchMap`, the operator of `exchange_sTen`)
acts on the tensor product of the letter elements of a monomial through the cabled symmetry of the two exchanged letter
elements, the prefix and the suffix unchanged (`exch_ltenM`). Under the cut by the component `e` only the cut of the
exchanged pair matters (`ocut_sTen_sTen_congr`), and the cut passes products and corner projections by actual states
(`sMul_ocut_right`, `cornerL_ocut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-- **The neutral exchange of the letters `a c` between the neutral projections of `P` and `Q`** (the operator of
`exchange_sTen`). -/
def exchMap (P : List (Fin W.pieces)) (a c : Fin W.pieces) (Q : List (Fin W.pieces)) :
    R.OMap (R.jflat W.base (P ++ a :: c :: Q)) (R.jflat W.base (P ++ c :: a :: Q)) :=
  ocast R (jflat_append W.base P (a :: c :: Q)).symm (jflat_append W.base P (c :: a :: Q)).symm
    (otensor laws (projWord laws W.proj P)
      (ocast R (jflat_append W.base [a, c] Q).symm (jflat_append W.base [c, a] Q).symm
        (otensor laws (W.symm0 a c) (projWord laws W.proj Q))))

/-! ## The cut by the component -/

/-- The state tensor product with a cut on the left is the cut of the tensor product. -/
theorem sTen_ocut_left {K K' : List (Fin W.pieces)} (x : W.St laws K) (y : W.St laws K') :
    W.sTen (ocut R W.comp x) y = ocut R W.comp (W.sTen x y) := by
  unfold sTen
  rw [otensor_ocut_left laws W.comp_central, ocut_ocast]

/-- The state tensor product with a cut on the right is the cut of the tensor product. -/
theorem sTen_ocut_right {K K' : List (Fin W.pieces)} {x : W.St laws K} (hx : W.IsOE K x) (y : W.St laws K') :
    W.sTen x (ocut R W.comp y) = ocut R W.comp (W.sTen x y) := by
  have h := W.tensJ_ocut_right_isOE (U' := []) (W' := K') (X := []) (Y := K ++ K') rfl rfl hx y
  exact h

/-- The state product with a cut on the right is the cut of the state product. -/
theorem sMul_ocut_right (K : List (Fin W.pieces)) {x : W.St laws K} (hx : W.IsOE K x) (y : W.St laws K) :
    W.sMul K x (ocut R W.comp y) = ocut R W.comp (W.sMul K x y) := by
  have hb := W.obimod_neutral (W.wordMul0_mem K)
  unfold sMul
  rw [W.sTen_ocut_right hx, ocomp_ocut_right laws W.comp_central _ _ hb.1 hb.2.1]

/-- **The corner projection by a cut corner element ignores the cut of its argument.** -/
theorem cornerL_ocut (K : List (Fin W.pieces)) {D : W.St laws K} (hD : W.IsOE K D) (hDc : ocut R W.comp D = D)
    (Y : W.St laws K) : W.cornerL D (ocut R W.comp Y) = W.cornerL D Y := by
  calc W.cornerL D (ocut R W.comp Y) = ocut R W.comp (W.sMul K (W.sMul K D Y) D) := by
        rw [cornerL_apply, W.sMul_ocut_right K hD, W.sMul_ocut_left K]
    _ = W.sMul K (W.sMul K (ocut R W.comp D) Y) D := by rw [W.sMul_ocut_left K, W.sMul_ocut_left K]
    _ = W.cornerL D Y := by rw [hDc, cornerL_apply]

/-- **Under the cut, a pair in the middle of a tensor product only matters through its cut.** -/
theorem ocut_sTen_sTen_ocut {P K Q : List (Fin W.pieces)} {yP : W.St laws P} (hP : W.IsOE P yP) (Z : W.St laws K)
    (yQ : W.St laws Q) :
    ocut R W.comp (W.sTen yP (W.sTen (ocut R W.comp Z) yQ)) = ocut R W.comp (W.sTen yP (W.sTen Z yQ)) := by
  rw [W.sTen_ocut_left, W.sTen_ocut_right hP, W.ocut_comp_comp]

/-- Cuts of tensor products with equal cut middle factors agree. -/
theorem ocut_sTen_sTen_congr {P K Q : List (Fin W.pieces)} {yP : W.St laws P} (hP : W.IsOE P yP)
    {Z Z' : W.St laws K} (h : ocut R W.comp Z = ocut R W.comp Z') (yQ : W.St laws Q) :
    ocut R W.comp (W.sTen yP (W.sTen Z yQ)) = ocut R W.comp (W.sTen yP (W.sTen Z' yQ)) := by
  rw [← W.ocut_sTen_sTen_ocut hP Z, h, W.ocut_sTen_sTen_ocut hP Z']

/-! ## The exchange of a monomial -/

variable {W} {xs : (b : Fin W.pieces) → ℕ → W.St laws [b]} {ue : Fin W.pieces → List L.K}

/-- **The exchange of the letters at the positions `j, j + 1` of the tensor product of a monomial** (Lemma 15.24, the
bounded exchange on the sibling space): the exchanged pair is acted on by the cabled symmetry, the prefix and the
suffix are unchanged (`exchange_sTen`). -/
theorem exch_ltenM (hxs : ∀ b g, W.IsOE [b] (xs b g)) (a : ℕ → Fin W.pieces) (μ : List (Option ℕ))
    {E₀ : W.St laws (pfx a 0)} (hE₀ : W.IsOE (pfx a 0) E₀) (j m : ℕ)
    (hw : pfx a (j + (m + 2)) = pfx a j ++ a j :: a (j + 1) :: CombExt.sfx a (j + 2) m) :
    ocomp laws (W.exchMap (pfx a j) (a j) (a (j + 1)) (CombExt.sfx a (j + 2) m))
        (W.castW hw (W.ltenM xs ue a μ E₀ (j + (m + 2)))) =
      W.sTen (W.ltenM xs ue a μ E₀ j)
        (W.sTen (ocomp laws (W.symm0 (a j) (a (j + 1)))
            (W.sTen (W.mLetter xs ue (a j) (μ.getD j none)) (W.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none))))
          (W.rtenS xs ue a μ (j + 2) m)) := by
  have hsplit : W.castW hw (W.ltenM xs ue a μ E₀ (j + (m + 2))) =
      W.sTen (W.ltenM xs ue a μ E₀ j)
        (W.sTen (W.sTen (W.mLetter xs ue (a j) (μ.getD j none)) (W.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
          (W.rtenS xs ue a μ (j + 2) m)) := by
    apply eq_of_heq
    refine (W.castW_heq hw _).trans ?_
    exact (ltenM_split hxs a μ hE₀ j (m + 2)).trans
      (W.heq_sTen rfl (CombExt.sfx_two a j m) HEq.rfl (rtenS_two hxs a μ j m))
  rw [hsplit]
  exact W.exchange_sTen (pfx a j) (CombExt.sfx a (j + 2) m) (a j) (a (j + 1)) _ _ _ (isOE_ltenM hxs a μ hE₀ j)
    (W.isOE_sTen _ _ _ _ (isOE_mLetter hxs _ _) (isOE_mLetter hxs _ _)).2.1 (isOE_rtenS hxs a μ (j + 2) m)

/-! ## The exchange of a pair of letters -/

variable (W) in
/-- The context of a pair: `Z ↦ e (y_P ⊗ (Z ⊗ y_Q))`, linear. -/
def ctxMap {P K Q : List (Fin W.pieces)} (yP : W.St laws P) (yQ : W.St laws Q) :
    W.St laws K →ₗ[L.K] W.St laws (P ++ (K ++ Q)) where
  toFun Z := ocut R W.comp (W.sTen yP (W.sTen Z yQ))
  map_add' Z Z' := by rw [W.sTen_add_left, W.sTen_add_right, ocut_add]
  map_smul' c Z := by rw [W.sTen_smul_left, W.sTen_smul_right, ocut_smul]; rfl

/-- The context map inserts `Z` between `yP` and `yQ` and cuts. -/
theorem ctxMap_apply {P K Q : List (Fin W.pieces)} (yP : W.St laws P) (yQ : W.St laws Q) (Z : W.St laws K) :
    W.ctxMap yP yQ Z = ocut R W.comp (W.sTen yP (W.sTen Z yQ)) := rfl

/-- Setting positions `j` and `j + 1` and reading at `j` gives the first value. -/
theorem getD_set_set_left (μ : List (Option ℕ)) (j : ℕ) (hj : j + 1 < μ.length) (v w : Option ℕ) :
    ((μ.set j v).set (j + 1) w).getD j none = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  rfl

/-- Setting positions `j` and `j + 1` and reading at `j + 1` gives the second value. -/
theorem getD_set_set_right (μ : List (Option ℕ)) (j : ℕ) (hj : j + 1 < μ.length) (v w : Option ℕ) :
    ((μ.set j v).set (j + 1) w).getD (j + 1) none = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hj)]
  rfl

/-- **The bounded exchange of a pair of letters in context** (Lemma 15.24, the exchange tables): under the cut, the
cabled symmetry of the letter elements of the positions `j, j + 1` of a monomial is the combination of the exchanged
monomials of `CChain.exch`: by the exchange tables `E` when both letters are members, by the passage of the unit
otherwise. -/
theorem exchPair_cut (hxs : ∀ b g, W.IsOE [b] (xs b g))
    (hU : ∀ b, W.mLetter xs ue b none = RecordDatum.unitState laws W.proj [b]) {d : ℕ}
    (E : ℕ → ℕ → ℕ → ℕ → L.K) (α γ : Fin W.pieces)
    (hE : ∀ g h, g < d → h < d → ocomp laws (W.symm0 α γ) (W.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' => E g h h' g' • W.sTen (xs γ h') (xs α g')).sum)
    {P Q : List (Fin W.pieces)} {yP : W.St laws P} (hP : W.IsOE P yP) (yQ : W.St laws Q)
    (μ : List (Option ℕ)) (hμ : CChain.ValidMono d μ) (j : ℕ) (hj : j + 1 < μ.length) :
    W.ctxMap yP yQ (ocomp laws (W.symm0 α γ)
        (W.sTen (W.mLetter xs ue α (μ.getD j none)) (W.mLetter xs ue γ (μ.getD (j + 1) none)))) =
      ((CChain.exch d E j μ).map fun x => x.1 • W.ctxMap yP yQ
        (W.sTen (W.mLetter xs ue γ (x.2.getD j none)) (W.mLetter xs ue α (x.2.getD (j + 1) none)))).sum := by
  cases h1 : μ.getD j none with
  | none =>
    simp only [CChain.exch, h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul,
      getD_set_set_left μ j hj, getD_set_set_right μ j hj]
    rw [hU α, W.symm0_sTen_unit_left α γ (isOE_mLetter hxs γ _)]
  | some g =>
    cases h2 : μ.getD (j + 1) none with
    | none =>
      simp only [CChain.exch, h1, h2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul,
        getD_set_set_left μ j hj, getD_set_set_right μ j hj]
      rw [ctxMap_apply, ctxMap_apply, hU γ]
      exact W.ocut_sTen_sTen_congr hP (W.symm0_sTen_unit_right_cut α γ (hxs α g)) yQ
    | some h =>
      have hg : g < d := hμ g (CChain.mem_of_getD_eq_some h1)
      have hh : h < d := hμ h (CChain.mem_of_getD_eq_some h2)
      simp only [CChain.exch, h1, h2]
      show W.ctxMap yP yQ (ocomp laws (W.symm0 α γ) (W.sTen (xs α g) (xs γ h))) = _
      rw [hE g h hg hh, map_list_sum, List.map_flatMap, List.map_flatMap]
      simp only [List.map_map, Function.comp_def, map_smul, getD_set_set_left μ j hj, getD_set_set_right μ j hj]
      rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
