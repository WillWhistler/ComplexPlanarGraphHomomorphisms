module

public import SymPlGH.Evaluation.Odd.Record.CombLaws
public import SymPlGH.Evaluation.Odd.Record.RouteTransfer

/-!
# The absorption and unit laws of the chain of a word

Lemma 15.24 (at each join the full compression absorbs the child compressions by subgroup inclusion on
both sides).

For the corners `D_k` of the prefixes of a word (the class averages of a class map refining the letters), the corner
of a prefix extended by a letter absorbs the tensor of the corner of the prefix with the unit of the letter on both
sides (`corner_sTen_unit`, from `wordProd_corner_tensor`). Hence the projected tensors of the chain of the prefixes
absorb the inner corner projections (`absorbLaw_comb`, the `AbsorbLaw` of the chain: `(D_k Y D_k) ⊗ x` is
`(D_k ⊗ u)(Y ⊗ x)(D_k ⊗ u)` by the product of tensor products and the unit laws), and the identity of every level is
the projected tensor of the identity of the level below with the unit of the letter (`corner_unit_law`, the
hypothesis of `unitOK_of`).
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
open VerShared (classAverageOp_of_length_le_one)
open VerShared (classAverageOp clsL clsR opCoords opCoords_one)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## The unit laws as products -/

/-- The unit is a right unit for the state product on elements. -/
theorem sMul_unit_right {U : List (Fin V.pieces)} (hU : V.UnitLaws U) {x : V.St laws U} (hx : V.IsOE U x) :
    V.sMul U x (RecordDatum.unitState laws V.proj U) = x :=
  UnitLaws.mul_unit V hU hx

/-- The unit is a left unit for the state product on elements. -/
theorem sMul_unit_left {U : List (Fin V.pieces)} (hU : V.UnitLaws U) {x : V.St laws U} (hx : V.IsOE U x) :
    V.sMul U (RecordDatum.unitState laws V.proj U) x = x :=
  UnitLaws.unit_mul V hU hx

/-! ## Products with cut elements -/

/-- If `y` is fixed by the cut and the cut of the state product of `y` and `z` is `y`, then that
    product is `y`. -/
theorem sMul_eq_of_cut_left {U : List (Fin V.pieces)} {y z : V.St laws U} (hy : ocut R V.comp y = y)
    (h : ocut R V.comp (V.sMul U y z) = y) : V.sMul U y z = y := by
  have e : V.sMul U y z = ocut R V.comp (V.sMul U y z) := by
    calc V.sMul U y z = V.sMul U (ocut R V.comp y) z := by rw [hy]
      _ = ocut R V.comp (V.sMul U y z) := V.sMul_ocut_left U y z
  rw [e, h]

/-- If `z` is an element, `y` is fixed by the cut, and the cut of the state product of `z` and `y`
    is `y`, then that product is `y`. -/
theorem sMul_eq_of_cut_right {U : List (Fin V.pieces)} {y z : V.St laws U} (hz : V.IsOE U z)
    (hy : ocut R V.comp y = y) (h : ocut R V.comp (V.sMul U z y) = y) : V.sMul U z y = y := by
  have e : V.sMul U z y = ocut R V.comp (V.sMul U z y) := by
    calc V.sMul U z y = V.sMul U z (ocut R V.comp y) := by rw [hy]
      _ = ocut R V.comp (V.sMul U z y) := V.sMul_ocut_right U hz y
  rw [e, h]

/-! ## The corner of a prefix extended by a letter -/

/-- **The corner of a prefix extended by a letter absorbs the corner of the prefix tensored with the unit of the
letter, on both sides** (Lemma 15.24, subgroup inclusion). -/
theorem corner_sTen_unit {A : List (Fin V.pieces)} {b : Fin V.pieces} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ [b]).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ [b]).get i = (A ++ [b]).get j)
    (D : V.NMor [] (A ++ [b])) (hD : D.ω = opCoords (A ++ [b]) (V.classAverageOp (A ++ [b]) cls))
    (D₁ : V.NMor [] A) (hD₁ : D₁.ω = opCoords A (V.classAverageOp A (clsL A [b] cls))) :
    V.sMul (A ++ [b]) D.1 (V.sTen D₁.1 (RecordDatum.unitState laws V.proj [b])) = D.1 ∧
      V.sMul (A ++ [b]) (V.sTen D₁.1 (RecordDatum.unitState laws V.proj [b])) D.1 = D.1 := by
  have hD₂ : (V.unitState [b]).ω = opCoords [b] (V.classAverageOp [b] (clsR A [b] cls)) := by
    rw [classAverageOp_of_length_le_one (V := V.toShared) (by simp), opCoords_one]
    exact V.ω_unitState [b] (VerComp.LiveWord.right (liveWord_of_corner hcls hD))
  obtain ⟨h1, h2⟩ := V.wordProd_corner_tensor A [b] cls hcls D hD D₁ (V.unitState [b]) hD₁ hD₂
  have hT : (D₁.tensor (V.unitState [b])).1 = ocut R V.comp (V.sTen D₁.1 (RecordDatum.unitState laws V.proj [b])) :=
    ((V.tensor_val D₁ (V.unitState [b])).trans
      (congrArg (fun t => V.sTen D₁.1 t) (V.unitState_val [b]))).trans (V.sTen_ocut_right (V.isOE_nmor D₁) _)
  have hDc : ocut R V.comp D.1 = D.1 := V.actual_cut _ _ _ D.2
  have hz := V.isOE_sTen _ _ D₁.1 (RecordDatum.unitState laws V.proj [b]) (V.isOE_nmor D₁) (V.isOE_unitJ [b])
  constructor
  · refine V.sMul_eq_of_cut_left hDc ?_
    have e1 : ocut R V.comp (V.sMul (A ++ [b]) D.1 (D₁.tensor (V.unitState [b])).1) = D.1 :=
      (V.wordProd_val D (D₁.tensor (V.unitState [b]))).symm.trans (congrArg Subtype.val h1)
    have e2 := (congrArg (fun t => ocut R V.comp (V.sMul (A ++ [b]) D.1 t)) hT).symm.trans e1
    have e3 := (congrArg (ocut R V.comp) (V.sMul_ocut_right (A ++ [b]) (V.isOE_nmor D) _)).symm.trans e2
    exact (V.ocut_comp_comp _).symm.trans e3
  · refine V.sMul_eq_of_cut_right hz hDc ?_
    have e1 : ocut R V.comp (V.sMul (A ++ [b]) (D₁.tensor (V.unitState [b])).1 D.1) = D.1 :=
      (V.wordProd_val (D₁.tensor (V.unitState [b])) D).symm.trans (congrArg Subtype.val h2)
    have e2 := (congrArg (fun t => ocut R V.comp (V.sMul (A ++ [b]) t D.1)) hT).symm.trans e1
    have e3 := (congrArg (ocut R V.comp) (V.sMul_ocut_left (A ++ [b]) _ D.1)).symm.trans e2
    exact (V.ocut_comp_comp _).symm.trans e3

/-! ## The absorption by the projected tensors -/

/-- **The absorption of the inner corner by a projected tensor**, for elements: if the corner `D'` of the extended
word absorbs `D ⊗ u` on both sides and `D` is the cut of a neutral state, then
`D' ((D Y D) ⊗ x) D' = D' (Y ⊗ x) D'`. -/
theorem absorb_core (snake : R.Snake) {A : List (Fin V.pieces)} {b : Fin V.pieces} (hUb : V.UnitLaws [b])
    {D : V.St laws A} {D' : V.St laws (A ++ [b])} (hD : V.IsOE A D) (hD' : V.IsOE (A ++ [b]) D')
    {s₀ : V.St laws A} (hs₀ : s₀ ∈ V.neutral [] A) (hDs : D = ocut R V.comp s₀)
    (hl : V.sMul (A ++ [b]) D' (V.sTen D (RecordDatum.unitState laws V.proj [b])) = D')
    (hr : V.sMul (A ++ [b]) (V.sTen D (RecordDatum.unitState laws V.proj [b])) D' = D')
    {x : V.St laws [b]} (hx : V.IsOE [b] x) {Y : V.St laws A} (hY : V.IsOE A Y) :
    V.sMul (A ++ [b]) (V.sMul (A ++ [b]) D' (V.sTen (V.sMul A (V.sMul A D Y) D) x)) D' =
      V.sMul (A ++ [b]) (V.sMul (A ++ [b]) D' (V.sTen Y x)) D' := by
  set u := RecordDatum.unitState laws V.proj [b] with hu
  have huo : V.IsOE [b] u := V.isOE_unitJ [b]
  have hT := V.isOE_sTen _ _ D u hD huo
  have hZ := V.isOE_sTen _ _ Y x hY hx
  have hDY := V.isOE_sMul _ _ _ hD hY
  have e1 : V.sMul (A ++ [b]) (V.sTen D u) (V.sTen Y x) = V.sTen (V.sMul A D Y) x := by
    rw [V.sMul_sTen_sTen A [b] hD hY huo hx (V.moveBlock0_sTen_unit A b hY), V.sMul_unit_left hUb hx]
  have hcross : ocomp laws (V.moveBlock0 A [b]) (V.sTen x D) = V.sTen D x := by
    rw [hDs]
    exact V.moveBlock0_sTen_cut A b hs₀ hx
  have e2 : V.sMul (A ++ [b]) (V.sTen (V.sMul A D Y) x) (V.sTen D u) = V.sTen (V.sMul A (V.sMul A D Y) D) x := by
    rw [V.sMul_sTen_sTen A [b] hDY hD hx huo hcross, V.sMul_unit_right hUb hx]
  have hsplit : V.sTen (V.sMul A (V.sMul A D Y) D) x =
      V.sMul (A ++ [b]) (V.sMul (A ++ [b]) (V.sTen D u) (V.sTen Y x)) (V.sTen D u) := by
    rw [e1, e2]
  have hSl : V.sAct (A ++ [b]) D' * V.sAct (A ++ [b]) (V.sTen D u) = V.sAct (A ++ [b]) D' := by
    have h := congrArg (V.sAct (A ++ [b])) hl
    rw [V.sAct_sMul_right snake _ _ _ hD' hT] at h
    exact h
  have hSr : V.sAct (A ++ [b]) (V.sTen D u) * V.sAct (A ++ [b]) D' = V.sAct (A ++ [b]) D' := by
    have h := congrArg (V.sAct (A ++ [b])) hr
    rw [V.sAct_sMul_right snake _ _ _ hT hD'] at h
    exact h
  rw [hsplit]
  have hTZ := V.isOE_sMul _ _ _ hT hZ
  have hTZT := V.isOE_sMul _ _ _ hTZ hT
  refine V.eq_of_sAct_eq snake (V.isOE_sMul _ _ _ (V.isOE_sMul _ _ _ hD' hTZT) hD')
    (V.isOE_sMul _ _ _ (V.isOE_sMul _ _ _ hD' hZ) hD') ?_
  rw [V.sAct_sMul_right snake _ _ _ (V.isOE_sMul _ _ _ hD' hTZT) hD', V.sAct_sMul_right snake _ _ _ hD' hTZT,
    V.sAct_sMul_right snake _ _ _ hTZ hT, V.sAct_sMul_right snake _ _ _ hT hZ,
    V.sAct_sMul_right snake _ _ _ (V.isOE_sMul _ _ _ hD' hZ) hD', V.sAct_sMul_right snake _ _ _ hD' hZ]
  simp only [← Matrix.mul_assoc]
  rw [hSl, Matrix.mul_assoc (V.sAct (A ++ [b]) D' * V.sAct (A ++ [b]) (V.sTen Y x)) (V.sAct (A ++ [b]) (V.sTen D u))
    (V.sAct (A ++ [b]) D'), hSr]

/-! ## The laws of the chain of a word -/

variable {a : ℕ → Fin V.pieces} {C : Type} [Fintype C] [DecidableEq C] {cl : ℕ → C}

/-- **The identity of a level is the projected tensor of the identity of the level below with the unit of the
letter** (Section 15): `D_{k+1} (D_k ⊗ u) D_{k+1} = D_{k+1}`. -/
theorem corner_unit_law (snake : R.Snake) (hcl : ∀ i j, cl i = cl j → a i = a j) (Dn : ∀ k, V.NMor [] (pfx a k))
    (hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) (k : ℕ) :
    V.cornerL (Dn (k + 1)).1 (V.sTen (Dn k).1 (RecordDatum.unitState laws V.proj [a k])) = (Dn (k + 1)).1 :=
  (V.cornerL_apply _ _).trans
    ((congrArg (fun t => V.sMul (pfx a (k + 1)) t (Dn (k + 1)).1)
      (V.corner_sTen_unit (A := pfx a k) (b := a k) (clsPfx cl a (k + 1)) (clsPfx_refines cl a hcl (k + 1))
        (Dn (k + 1)) (hD (k + 1)) (Dn k) (hD k)).1).trans
      (V.sMul_corner_self snake (Dn (k + 1))
        (V.stateMat_corner_idem (V.actMul snake) (clsPfx cl a (k + 1)) (clsPfx_refines cl a hcl (k + 1))
          (Dn (k + 1)) (hD (k + 1)))))

/-- **The projected tensors of the chain of the prefixes absorb the inner corner projections** (Lemma 15.24, the
`AbsorbLaw`): `D_{k+1} ((D_k Y D_k) ⊗ x) D_{k+1} = D_{k+1} (Y ⊗ x) D_{k+1}` for open-end elements `Y` and letter
elements `x`, under the unit laws of the letters. -/
theorem absorbLaw_comb (snake : R.Snake) (hU : ∀ b : Fin V.pieces, V.UnitLaws [b])
    (hcl : ∀ i j, cl i = cl j → a i = a j) (Dn : ∀ k, V.NMor [] (pfx a k))
    (hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k)))
    (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (hxs : ∀ b g, V.IsOE [b] (xs b g)) :
    V.AbsorbLaw a (fun k => (Dn k).1) xs := by
  refine ⟨hxs, fun k g Y hY => ?_⟩
  obtain ⟨s₀, hs₀, hDs₀⟩ := V.corner_uncut (clsPfx cl a k) (clsPfx_refines cl a hcl k) (Dn k) (hD k)
  obtain ⟨hl, hr⟩ := V.corner_sTen_unit (A := pfx a k) (b := a k) (clsPfx cl a (k + 1))
    (clsPfx_refines cl a hcl (k + 1)) (Dn (k + 1)) (hD (k + 1)) (Dn k) (hD k)
  exact V.absorb_core snake (hU (a k)) (V.isOE_nmor (Dn k)) (V.isOE_nmor (Dn (k + 1))) hs₀ hDs₀ hl hr
    (hxs (a k) g) hY

end VerificationData

end SymPlGH.Evaluation.Odd.Record
