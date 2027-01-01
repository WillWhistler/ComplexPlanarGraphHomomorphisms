module

public import SymPlGH.Evaluation.Odd.Record.RouteTransferAt
public import SymPlGH.Evaluation.Odd.Record.NeutralBlockAt
public import SymPlGH.Evaluation.Odd.Record.ElemCombStepAt

/-!
# The absorption and the unit crossings of the chain of a word at a member

Lemma 15.24 (at each join the full compression absorbs the child compressions by subgroup inclusion on
both sides; the unit passage of the moving input; the unit used in the recursion).

At a member `C` of the phase calculation over an abstract action, with the cut of the member passing the ranges of the
letter algebras (`PhaseComp.CompPasses`), on words of read pieces:

* `PhaseComp.NMor.ω_eq_zero_of_odd`: an actual state vanishes on the odd coordinates (the fibre is even).
* `PhaseComp.NMor.moveBlock_state`: **an actual state crosses a block**, `σ_{W,U} (1_W ⊗ f) = f ⊗ 1_W`.
* `PhaseComp.moveBlock_sTen_unit`, `PhaseComp.moveBlock_sTen_state`: the unit of a letter and an actual state cross
  an open-end element, under the cut of the member.
* `PhaseComp.sMul_sTen_sTen`: **the product of two tensor products is the tensor product of the products**, when the
  right factor of the first crosses the left factor of the second (Lemma 15.24, the product of a concatenation).
* `PhaseComp.sMul_unit_left`, `PhaseComp.sMul_unit_right`: the unit laws of a letter on open-end elements.
* `PhaseComp.absorb_core`, `PhaseComp.absorbLaw_comb`: **the projected tensors of the chain of the prefixes absorb the
  inner corner projections** (the `AbsorbLaw`), for the corners of the prefixes of a word of read pieces, the corners
  after its length replaced by zero.
* `PhaseComp.NMor.moveBlock_single`, `PhaseComp.unitCross`: the block of one letter carried past one letter is the
  symmetry of the pair, and **the units of read letters cross the letter elements** (the `UnitCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx parityOp sgn)
open RecordDatum
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## Actual states are even -/

/-- **An actual state vanishes on the odd coordinates** (the fibre of the member is even). -/
theorem NMor.ω_eq_zero_of_odd {U : List (Fin V.pieces)} (f : C.NMor [] U)
    (u : WordSiteIdx (pieceSites V.spin V.parity) U) (hu : Overlap.wordParity (pieceSites V.spin V.parity) u ≠ 0)
    (z : WordSiteIdx (pieceSites V.spin V.parity) []) : f.ω u z = 0 := by
  show C.omega [] U (cplx f.1) u z = 0
  have e : ∑ k, C.omega [] U (cplx f.1) u k * parityOp (𝕜 := ℂ) (S := pieceSites V.spin V.parity) [] k z =
      ∑ k, parityOp (𝕜 := ℂ) (S := pieceSites V.spin V.parity) U u k * C.omega [] U (cplx f.1) k z :=
    congrFun (congrFun (C.omega_even f.1 f.2) u) z
  rw [Finset.sum_eq_single z (fun k _ hk => absurd (by cases k; cases z; rfl) hk)
      (fun h => absurd (Finset.mem_univ z) h),
    Finset.sum_eq_single u (fun v _ hv => by simp [parityOp, Matrix.diagonal_apply_ne _ (Ne.symm hv)])
      (fun h => absurd (Finset.mem_univ u) h)] at e
  simp only [parityOp, Matrix.diagonal_apply_eq, Overlap.wordParity, sgn, hu, ↓reduceIte, mul_one] at e
  have h2 : (2 : ℂ) * C.omega [] U (cplx f.1) u z = 0 := by linear_combination e
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

/-! ## An actual state crosses a block -/

/-- **An actual state of a word crosses a block** (the block swap is natural for even maps):
`σ_{W,U} (1_W ⊗ f) = f ⊗ 1_W` for an actual state `f` of `U`, on words of read pieces. -/
theorem NMor.moveBlock_state (W U : List (Fin V.pieces)) (hW : C.LiveWord W) (hU : C.LiveWord U) (f : C.NMor [] U) :
    (NMor.moveBlock C W U).comp ((NMor.id C W).tensor f) =
      NMor.castSrc C (List.append_nil W) (f.tensor (NMor.id C W)) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨w, ⟨⟩⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W []).symm.surjective x
  obtain ⟨⟨u₀, w₀⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm.surjective y
  rw [NMor.ω_comp, Matrix.mul_apply, sum_site_append W U, NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id,
    cast_site_append_nil]
  simp only [NMor.ω_moveBlock W hW U hU, NMor.ω_tensor, NMor.ω_id W hW, siteKron, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single w₀ (fun w' _ hw' => Finset.sum_eq_zero fun u' _ => by simp [Ne.symm hw'])
    (by simp)]
  rw [Finset.sum_eq_single u₀ (fun u' _ hu' => by simp [Ne.symm hu']) (by simp)]
  have hsplit : ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) [] W) w) = ((), w) := rfl
  simp only [hsplit, true_and, ↓reduceIte]
  by_cases hp : Overlap.wordParity (pieceSites V.spin V.parity) u₀ = 0
  · simp [hp, sgn, mul_comm]
  · rw [NMor.ω_eq_zero_of_odd f u₀ hp]
    simp

/-- **The block of one letter carried past one letter is the symmetry of the pair**, on read letters. -/
theorem NMor.moveBlock_single (α γ : Fin V.pieces) (hα : C.Live α) (hγ : C.Live γ) :
    NMor.moveBlock C [α] [γ] = NMor.symm C α γ := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨w, u⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) [α] [γ]).symm.surjective x
  rw [NMor.ω_moveBlock [α] (liveWord_single hα) [γ] (liveWord_single hγ), NMor.ω_symm α γ hα hγ]
  obtain ⟨w₁, ⟨⟩⟩ := w
  obtain ⟨u₁, ⟨⟩⟩ := u
  obtain ⟨y₁, y₂, ⟨⟩⟩ := y
  simp [Overlap.siteSwap, Overlap.siteAppendEquiv, Overlap.wordParity, Prod.ext_iff, and_comm]

/-! ## The unit state of a letter -/

/-- **The unit state of a one-letter word is the unit of the letter**, under the passing of the cut. -/
theorem unitWord_single_val (hA : A.Laws) (hpass : C.CompPasses) (b : Fin V.pieces) :
    (NMor.unitWord C [b]).1 = (NMor.unit C b).1 := by
  show A.sTen (NMor.unit C b).1 (ocut R C.comp (A.projWord [])) = _
  rw [sTen_ocut_right hA hpass (isOE_nmor hA (NMor.unit C b)),
    eq_of_heq (PhaseAction.sTen_projNil_right hA _ (isOE_nmor hA (NMor.unit C b)).1),
    C.actual_cut _ _ _ (NMor.unit C b).2]

/-! ## Crossings of open-end elements -/

/-- **The unit of a letter crosses an open-end element**, under the cut of the member, on a word of read pieces. -/
theorem moveBlock_sTen_unit (hA : A.Laws) (hpass : C.CompPasses) (b : Fin V.pieces) {U : List (Fin V.pieces)}
    (hU : C.LiveWord U) {Y : A.St U} (hY : A.IsOE U Y) :
    ocomp laws (NMor.moveBlock C [b] U).1 (A.sTen (NMor.unit C b).1 Y) =
      ocut R C.comp (A.sTen Y (NMor.unit C b).1) := by
  have hσ := C.actual_bimodule _ (NMor.moveBlock C [b] U).2
  have hu := isOE_nmor hA (NMor.unit C b)
  have hY₀ : A.sTen (A.projWord []) Y = Y := eq_of_heq (PhaseAction.sTen_projNil_left hA Y hY.1)
  have eL : ocomp laws ((NMor.moveBlock C [b] U).comp ((NMor.unit C b).tensor (NMor.id C U))).1 Y =
      ocomp laws (NMor.moveBlock C [b] U).1 (A.sTen (NMor.unit C b).1 Y) := by
    show ocomp laws (ocomp laws (NMor.moveBlock C [b] U).1 ((NMor.unit C b).tensor (NMor.id C U)).1) Y = _
    rw [← ocomp_assoc]
    conv_lhs => rw [← hY₀]
    rw [RouteAt.nmor_tensor_sTen _ _ (PhaseAction.isOE_projWord_nil hA).2.1,
      (PhaseWire.projWord_comp_actual hA (NMor.unit C b).2).2, RouteAt.id_ocomp_isOE hY,
      sTen_ocut_right hA hpass hu, ocomp_ocut_right laws C.comp_central _ _ hσ.1 hσ.2.1, ocut_ocomp,
      C.actual_cut _ _ _ (NMor.moveBlock C [b] U).2]
  have eR : ocomp laws (NMor.castSrc C (List.append_nil U).symm ((NMor.id C U).tensor (NMor.unit C b))).1 Y =
      ocut R C.comp (A.sTen Y (NMor.unit C b).1) := by
    have e1 : HEq (ocomp laws (NMor.castSrc C (List.append_nil U).symm
        ((NMor.id C U).tensor (NMor.unit C b))).1 Y)
        (ocomp laws ((NMor.id C U).tensor (NMor.unit C b)).1 (A.sTen Y (A.projWord []))) :=
      heq_ocomp rfl (congrArg A.nw (List.append_nil U)).symm rfl (NMor.heq_castSrc _ _)
        (PhaseAction.sTen_projNil_right hA Y hY.1).symm
    refine (eq_of_heq e1).trans ?_
    rw [RouteAt.nmor_tensor_sTen _ _ hY.2.1, RouteAt.id_ocomp_isOE hY,
      (PhaseWire.projWord_comp_actual hA (NMor.unit C b).2).2, sTen_ocut_left]
  rw [← eL, NMor.moveBlock_unit hA b U hU, eR]

/-- **An actual state crosses an open-end element**, under the cut of the member, on words of read pieces. -/
theorem moveBlock_sTen_state (hA : A.Laws) (hpass : C.CompPasses) {W U : List (Fin V.pieces)} (hW : C.LiveWord W)
    (hU : C.LiveWord U) (f : C.NMor [] U) {x : A.St W} (hx : A.IsOE W x) :
    ocomp laws (NMor.moveBlock C W U).1 (A.sTen x f.1) = ocut R C.comp (A.sTen f.1 x) := by
  have hσ := C.actual_bimodule _ (NMor.moveBlock C W U).2
  have hf := isOE_nmor hA f
  have eL : ocomp laws ((NMor.moveBlock C W U).comp ((NMor.id C W).tensor f)).1 (A.sTen x (A.projWord [])) =
      ocomp laws (NMor.moveBlock C W U).1 (A.sTen x f.1) := by
    show ocomp laws (ocomp laws (NMor.moveBlock C W U).1 ((NMor.id C W).tensor f).1) _ = _
    rw [← ocomp_assoc, RouteAt.nmor_tensor_sTen _ _ hx.2.1, RouteAt.id_ocomp_isOE hx,
      (PhaseWire.projWord_comp_actual hA f.2).2, sTen_ocut_left,
      ocomp_ocut_right laws C.comp_central _ _ hσ.1 hσ.2.1, ocut_ocomp, C.actual_cut _ _ _ (NMor.moveBlock C W U).2]
  have eR : ocomp laws (NMor.castSrc C (List.append_nil W) (f.tensor (NMor.id C W))).1 (A.sTen x (A.projWord [])) =
      ocut R C.comp (A.sTen f.1 x) := by
    have hx₀ : A.sTen (A.projWord []) x = x := eq_of_heq (PhaseAction.sTen_projNil_left hA x hx.1)
    have e1 : HEq (ocomp laws (NMor.castSrc C (List.append_nil W) (f.tensor (NMor.id C W))).1
        (A.sTen x (A.projWord []))) (ocomp laws (f.tensor (NMor.id C W)).1 (A.sTen (A.projWord []) x)) :=
      heq_ocomp rfl (congrArg A.nw (List.append_nil W)) rfl (NMor.heq_castSrc _ _)
        ((PhaseAction.sTen_projNil_right hA x hx.1).trans (heq_of_eq hx₀.symm))
    refine (eq_of_heq e1).trans ?_
    rw [RouteAt.nmor_tensor_sTen _ _ (PhaseAction.isOE_projWord_nil hA).2.1,
      (PhaseWire.projWord_comp_actual hA f.2).2, RouteAt.id_ocomp_isOE hx, sTen_ocut_right hA hpass hf]
  rw [← eL, NMor.moveBlock_state W U hW hU f, eR]

/-! ## The product of tensor products -/

/-- The state tensor product is associative up to heterogeneous equality. -/
theorem heq_sTen_assoc {K₁ K₂ K₃ : List (Fin V.pieces)} (x : A.St K₁) (y : A.St K₂) (z : A.St K₃) :
    HEq (A.sTen (A.sTen x y) z) (A.sTen x (A.sTen y z)) := by
  rw [PhaseAction.sTen_assoc]
  exact A.castW_heq _ _

/-- **The product of two tensor products is the tensor product of the products** (Lemma 15.24, the product of the
neutral algebra of a concatenation), when the right factor of the first crosses the left factor of the second. -/
theorem sMul_sTen_sTen (hA : A.Laws) (hpass : C.CompPasses) {U W : List (Fin V.pieces)} {y₁ z₁ : A.St U}
    {y₂ z₂ : A.St W} (hy₁ : A.IsOE U y₁) (hz₁ : A.IsOE U z₁) (hy₂ : A.IsOE W y₂) (hz₂ : A.IsOE W z₂)
    (hcross : ocomp laws (NMor.moveBlock C W U).1 (A.sTen y₂ z₁) = ocut R C.comp (A.sTen z₁ y₂)) :
    C.sMul (U ++ W) (A.sTen y₁ y₂) (A.sTen z₁ z₂) = A.sTen (C.sMul U y₁ z₁) (C.sMul W y₂ z₂) := by
  have hMb := C.actual_bimodule _
    (NMor.castSrc C (concat_mid_eq U W) ((NMor.wordMul C U).tensor (NMor.wordMul C W))).2
  have hin : ocomp laws ((NMor.id C U).tensor ((NMor.moveBlock C W U).tensor (NMor.id C W))).1
      (A.sTen y₁ (A.sTen (A.sTen y₂ z₁) z₂)) = ocut R C.comp (A.sTen y₁ (A.sTen (A.sTen z₁ y₂) z₂)) := by
    rw [RouteAt.nmor_tensor_sTen _ _ hy₁.2.1, RouteAt.nmor_tensor_sTen _ _ (PhaseAction.isOE_sTen hA hy₂ hz₁).2.1,
      RouteAt.id_ocomp_isOE hy₁, RouteAt.id_ocomp_isOE hz₂, hcross,
      sTen_ocut_left (A.sTen z₁ y₂) (ocut R C.comp z₂), sTen_ocut_right hA hpass (PhaseAction.isOE_sTen hA hz₁ hy₂),
      ocut_ocut_comp, sTen_ocut_left y₁, sTen_ocut_right hA hpass hy₁, ocut_ocut_comp]
  have hout : ocomp laws ((NMor.wordMul C U).tensor (NMor.wordMul C W)).1 (A.sTen (A.sTen y₁ z₁) (A.sTen y₂ z₂)) =
      A.sTen (C.sMul U y₁ z₁) (C.sMul W y₂ z₂) :=
    RouteAt.nmor_tensor_sTen _ _ (PhaseAction.isOE_sTen hA hy₁ hz₁).2.1 _
  have e1 : HEq (A.sTen (A.sTen y₁ y₂) (A.sTen z₁ z₂)) (A.sTen y₁ (A.sTen (A.sTen y₂ z₁) z₂)) :=
    (heq_sTen_assoc y₁ y₂ (A.sTen z₁ z₂)).trans (A.heq_sTen rfl (List.append_assoc W U W).symm HEq.rfl
      (heq_sTen_assoc y₂ z₁ z₂).symm)
  have e2 : HEq (A.sTen y₁ (A.sTen (A.sTen z₁ y₂) z₂)) (A.sTen (A.sTen y₁ z₁) (A.sTen y₂ z₂)) :=
    (A.heq_sTen rfl (List.append_assoc U W W) HEq.rfl (heq_sTen_assoc z₁ y₂ z₂)).trans
      (heq_sTen_assoc y₁ z₁ (A.sTen y₂ z₂)).symm
  have hcut : ocut R C.comp (A.sTen (C.sMul U y₁ z₁) (C.sMul W y₂ z₂)) =
      A.sTen (C.sMul U y₁ z₁) (C.sMul W y₂ z₂) := by
    rw [← sTen_ocut_left, PhaseWire.ocut_sMul]
  have hstep : C.sMul (U ++ W) (A.sTen y₁ y₂) (A.sTen z₁ z₂) =
      ocomp laws ((NMor.castSrc C (concat_mid_eq U W) ((NMor.wordMul C U).tensor (NMor.wordMul C W))).comp
        ((NMor.id C U).tensor ((NMor.moveBlock C W U).tensor (NMor.id C W)))).1
        (A.sTen y₁ (A.sTen (A.sTen y₂ z₁) z₂)) := by
    apply eq_of_heq
    exact heq_ocomp rfl (congrArg A.nw (concat_src_eq U W)) rfl
      ((heq_of_eq (congrArg Subtype.val (NMor.wordMul_append hA U W))).trans (NMor.heq_castSrc _ _)) e1
  rw [hstep]
  show ocomp laws (ocomp laws (NMor.castSrc C (concat_mid_eq U W)
    ((NMor.wordMul C U).tensor (NMor.wordMul C W))).1
    ((NMor.id C U).tensor ((NMor.moveBlock C W U).tensor (NMor.id C W))).1) _ = _
  rw [← ocomp_assoc, hin, ocomp_ocut_right laws C.comp_central _ _ hMb.1 hMb.2.1, ← hcut, ← hout]
  congr 1
  apply eq_of_heq
  exact heq_ocomp rfl (congrArg A.nw (concat_mid_eq U W)) rfl (NMor.heq_castSrc _ _) e2

/-! ## The unit laws of a letter on open-end elements -/

/-- **The unit of a letter is a left unit on its open-end elements**, under the cut of the member. -/
theorem sMul_unit_left (hA : A.Laws) (hpass : C.CompPasses) (b : Fin V.pieces) {x : A.St [b]}
    (hx : A.IsOE [b] x) : C.sMul [b] (NMor.unit C b).1 x = ocut R C.comp x := by
  have hm := C.actual_bimodule _ (NMor.wordMul C [b]).2
  have hx₀ : A.sTen (A.projWord []) x = x := eq_of_heq (PhaseAction.sTen_projNil_left hA x hx.1)
  have h := congrArg (fun F : C.NMor ([] ++ [b]) [b] => ocomp laws F.1 x) (NMor.wordMul_unit_left (C := C) hA b)
  have e1 : ocomp laws ((NMor.wordMul C [b]).comp ((NMor.unit C b).tensor (NMor.id C [b]))).1 x =
      ocomp laws (NMor.wordMul C [b]).1 (A.sTen (NMor.unit C b).1 x) := by
    show ocomp laws (ocomp laws (NMor.wordMul C [b]).1 ((NMor.unit C b).tensor (NMor.id C [b])).1) x = _
    rw [← ocomp_assoc]
    conv_lhs => rw [← hx₀]
    rw [RouteAt.nmor_tensor_sTen _ _ (PhaseAction.isOE_projWord_nil hA).2.1,
      (PhaseWire.projWord_comp_actual hA (NMor.unit C b).2).2, RouteAt.id_ocomp_isOE hx,
      sTen_ocut_right hA hpass (isOE_nmor hA _), ocomp_ocut_right laws C.comp_central _ _ hm.1 hm.2.1, ocut_ocomp,
      C.actual_cut _ _ _ (NMor.wordMul C [b]).2]
  show ocomp laws (NMor.wordMul C [b]).1 (A.sTen (NMor.unit C b).1 x) = _
  rw [← e1, h, RouteAt.id_ocomp_isOE hx]

/-- **The unit of a letter is a right unit on its open-end elements**, under the cut of the member. -/
theorem sMul_unit_right (hA : A.Laws) (b : Fin V.pieces) {x : A.St [b]} (hx : A.IsOE [b] x) :
    C.sMul [b] x (NMor.unit C b).1 = ocut R C.comp x := by
  have hm := C.actual_bimodule _ (NMor.wordMul C [b]).2
  have hx₀ : A.sTen x (A.projWord []) = x := eq_of_heq (PhaseAction.sTen_projNil_right hA x hx.1)
  have h := congrArg (fun F : C.NMor ([b] ++ []) [b] => ocomp laws F.1 x) (NMor.wordMul_unit_right (C := C) hA b)
  have e1 : ocomp laws ((NMor.wordMul C [b]).comp ((NMor.id C [b]).tensor (NMor.unit C b))).1 x =
      ocomp laws (NMor.wordMul C [b]).1 (A.sTen x (NMor.unit C b).1) := by
    show ocomp laws (ocomp laws (NMor.wordMul C [b]).1 ((NMor.id C [b]).tensor (NMor.unit C b)).1) x = _
    rw [← ocomp_assoc]
    conv_lhs => rw [← hx₀]
    rw [RouteAt.nmor_tensor_sTen _ _ hx.2.1, RouteAt.id_ocomp_isOE hx,
      (PhaseWire.projWord_comp_actual hA (NMor.unit C b).2).2, sTen_ocut_left,
      ocomp_ocut_right laws C.comp_central _ _ hm.1 hm.2.1, ocut_ocomp, C.actual_cut _ _ _ (NMor.wordMul C [b]).2]
  show ocomp laws (NMor.wordMul C [b]).1 (A.sTen x (NMor.unit C b).1) = _
  rw [← e1, h, RouteAt.id_ocomp_isOE hx]

/-! ## The absorption of the inner corners -/

/-- The state product with zero on the left is zero. -/
theorem sMul_zero_left (K : List (Fin V.pieces)) (y : A.St K) : C.sMul K 0 y = 0 := by
  have h := sMul_smul_left (C := C) K 0 0 y
  rwa [zero_smul, zero_smul] at h

/-- **The identity of a word fixes the cut of an open-end element.** -/
theorem id_ocomp_ocut (hA : A.Laws) {K : List (Fin V.pieces)} {W : A.St K} (hW : A.IsOE K W) :
    ocomp laws (NMor.id C K).1 (ocut R C.comp W) = ocut R C.comp W := by
  have hP := hA.obimod_projWord K
  show ocomp laws (ocut R C.comp (A.projWord K)) (ocut R C.comp W) = _
  rw [← ocut_ocomp, ocomp_ocut_right laws C.comp_central _ _ hP.1 hP.2.1, hW.2.2, ocut_ocut_comp]

/-- Shorter prefixes of a live prefix are live. -/
theorem liveWord_pfx_of_le {a : ℕ → Fin V.pieces} {N k : ℕ} (hlive : C.LiveWord (pfx a N)) (hk : k ≤ N) :
    C.LiveWord (pfx a k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [CombExt.pfx_add] at hlive
  exact fun p hp => hlive p (List.mem_append_left _ hp)

/-- **The absorption of the inner corner by a projected tensor**, for elements (Lemma 15.24): if the corner
`D'` of the word extended by the letter `b` absorbs `D ⊗ u_b` on both sides, then `D' ((D Y D) ⊗ x) D' = D' (Y ⊗ x) D'`
for open-end elements `Y` and `x`, on a word of read pieces. -/
theorem absorb_core (hA : A.Laws) (hpass : C.CompPasses) {A₁ : List (Fin V.pieces)} {b : Fin V.pieces}
    (hlive : C.LiveWord (A₁ ++ [b])) (D : C.NMor [] A₁) (D' : C.NMor [] (A₁ ++ [b]))
    (hl : C.sMul (A₁ ++ [b]) D'.1 (A.sTen D.1 (NMor.unit C b).1) = D'.1)
    (hr : C.sMul (A₁ ++ [b]) (A.sTen D.1 (NMor.unit C b).1) D'.1 = D'.1)
    {x : A.St [b]} (hx : A.IsOE [b] x) {Y : A.St A₁} (hY : A.IsOE A₁ Y) :
    C.cornerL D'.1 (A.sTen (C.cornerL D.1 Y) x) = C.cornerL D'.1 (A.sTen Y x) := by
  have hlA : C.LiveWord A₁ := fun p hp => hlive p (List.mem_append_left _ hp)
  have hb : C.LiveWord [b] := fun p hp => hlive p (List.mem_append_right _ hp)
  have hD := isOE_nmor hA D
  have hD' := isOE_nmor hA D'
  have hu := isOE_nmor hA (NMor.unit C b)
  have hT := PhaseAction.isOE_sTen hA hD hu
  have hW := PhaseAction.isOE_sTen hA hY hx
  have hDY := isOE_sMul (C := C) hA _ hD hY
  have hTc : ocut R C.comp (A.sTen D.1 (NMor.unit C b).1) = A.sTen D.1 (NMor.unit C b).1 := by
    rw [← sTen_ocut_left, C.actual_cut _ _ _ D.2]
  have hfix : ∀ z : A.St A₁, A.IsOE A₁ z → ocut R C.comp z = z →
      A.sTen z (ocut R C.comp x) = A.sTen z x := by
    intro z hz hzc
    rw [sTen_ocut_right hA hpass hz, ← sTen_ocut_left, hzc]
  have e1 : C.sMul (A₁ ++ [b]) (A.sTen D.1 (NMor.unit C b).1) (A.sTen Y x) = A.sTen (C.sMul A₁ D.1 Y) x := by
    rw [sMul_sTen_sTen hA hpass hD hY hu hx (moveBlock_sTen_unit hA hpass b hlA hY), sMul_unit_left hA hpass b hx,
      hfix _ hDY (PhaseWire.ocut_sMul _ _ _)]
  have e2 : C.sMul (A₁ ++ [b]) (A.sTen (C.sMul A₁ D.1 Y) x) (A.sTen D.1 (NMor.unit C b).1) =
      A.sTen (C.cornerL D.1 Y) x := by
    rw [sMul_sTen_sTen hA hpass hDY hD hx hu (moveBlock_sTen_state hA hpass hb hlA D hx), sMul_unit_right hA b hx,
      hfix _ (isOE_sMul (C := C) hA _ hDY hD) (PhaseWire.ocut_sMul _ _ _), cornerL_apply]
  have hidW : ocomp laws (NMor.id C (A₁ ++ [b])).1 (ocut R C.comp (A.sTen Y x)) = ocut R C.comp (A.sTen Y x) :=
    id_ocomp_ocut hA hW
  have hidD' : ocomp laws (NMor.id C (A₁ ++ [b])).1 D'.1 = D'.1 := id_ocomp_of_cut hD' (C.actual_cut _ _ _ D'.2)
  have hidT : ocomp laws (NMor.id C (A₁ ++ [b])).1 (A.sTen D.1 (NMor.unit C b).1) =
      A.sTen D.1 (NMor.unit C b).1 := id_ocomp_of_cut hT hTc
  have hcutW : ∀ X : A.St (A₁ ++ [b]), A.IsOE (A₁ ++ [b]) X →
      C.sMul (A₁ ++ [b]) X (ocut R C.comp (A.sTen Y x)) = C.sMul (A₁ ++ [b]) X (A.sTen Y x) := fun X hX => by
    rw [sMul_ocut_right hA hpass _ hX, PhaseWire.ocut_sMul]
  have hTW := isOE_sMul (C := C) hA _ hT hW
  have hstep1 : C.sMul (A₁ ++ [b]) D'.1 (C.sMul (A₁ ++ [b]) (C.sMul (A₁ ++ [b]) (A.sTen D.1 (NMor.unit C b).1)
      (A.sTen Y x)) (A.sTen D.1 (NMor.unit C b).1)) =
      C.sMul (A₁ ++ [b]) (C.sMul (A₁ ++ [b]) D'.1 (A.sTen Y x)) (A.sTen D.1 (NMor.unit C b).1) := by
    rw [← sMul_assoc hA _ hD'.2.1 hTW.2.1 hidD' hidT, ← hcutW _ hT, ← sMul_assoc hA _ hD'.2.1 hT.2.1 hidD' hidW,
      hl, hcutW _ hD']
  rw [cornerL_apply C D'.1 (A.sTen (C.cornerL D.1 Y) x), cornerL_apply C D'.1 (A.sTen Y x), ← e2, ← e1, hstep1,
    sMul_assoc hA _ (isOE_sMul (C := C) hA _ hD' hW).2.1 hT.2.1 (id_ocomp_sMul hA _ _ _) hidD', hr]

open VerShared (opCoords classAverageOp) in
/-- **The projected tensors of the chain of the prefixes absorb the inner corner projections** (Lemma 15.24, the
`AbsorbLaw`): `D_{k+1} ((D_k Y D_k) ⊗ x) D_{k+1} = D_{k+1} (Y ⊗ x) D_{k+1}`, for the corners of the prefixes of a word
of read pieces of length `N`, the corners after `N` replaced by zero. -/
theorem absorbLaw_comb (hA : A.Laws) (hpass : C.CompPasses) {a : ℕ → Fin V.pieces} {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] {cl : ℕ → Cl} (hcl : ∀ i j, cl i = cl j → a i = a j) (Dn : ∀ k, C.NMor [] (pfx a k))
    (hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) {N : ℕ}
    (hlive : C.LiveWord (pfx a N)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (hxs : ∀ b g, A.IsOE [b] (xs b g)) :
    C.AbsorbLaw a (fun k => if k ≤ N then (Dn k).1 else 0) xs := by
  refine ⟨hxs, fun k g Y hY => ?_⟩
  show C.projTen (if k + 1 ≤ N then (Dn (k + 1)).1 else 0) (xs (a k) g)
      (C.sMul (pfx a k) (C.sMul (pfx a k) (if k ≤ N then (Dn k).1 else 0) Y) (if k ≤ N then (Dn k).1 else 0)) =
    C.projTen (if k + 1 ≤ N then (Dn (k + 1)).1 else 0) (xs (a k) g) Y
  by_cases hk : k + 1 ≤ N
  · have hlk : C.LiveWord (pfx a (k + 1)) := liveWord_pfx_of_le hlive hk
    obtain ⟨hwl, hwr⟩ := wordProd_corner_unit (pfx a k) (a k) (clsPfx cl a (k + 1))
      (clsPfx_refines cl a hcl (k + 1)) hlk (Dn (k + 1)) (hD (k + 1)) (Dn k) (hD k)
    have hl : C.sMul (pfx a (k + 1)) (Dn (k + 1)).1 (A.sTen (Dn k).1 (NMor.unit C (a k)).1) = (Dn (k + 1)).1 := by
      rw [← unitWord_single_val hA hpass]
      exact congrArg Subtype.val hwl
    have hr : C.sMul (pfx a (k + 1)) (A.sTen (Dn k).1 (NMor.unit C (a k)).1) (Dn (k + 1)).1 = (Dn (k + 1)).1 := by
      rw [← unitWord_single_val hA hpass]
      exact congrArg Subtype.val hwr
    have hk' : k ≤ N := by omega
    simp only [hk, hk', ↓reduceIte]
    exact absorb_core hA hpass hlk (Dn k) (Dn (k + 1)) hl hr (hxs (a k) g) hY
  · simp only [hk, ↓reduceIte, projTen_apply, sMul_zero_left]

/-! ## The crossing of the units -/

/-- **The units of read letters cross the letter elements** (`UnitCross`; Lemma 15.24). -/
theorem unitCross (hA : A.Laws) (hpass : C.CompPasses) : C.UnitCross where
  left α γ y hα hγ hy := by
    rw [unitWord_single_val hA hpass, ← NMor.moveBlock_single α γ hα hγ]
    exact moveBlock_sTen_unit hA hpass α (liveWord_single hγ) hy
  right α γ y hα hγ hy := by
    rw [unitWord_single_val hA hpass, ← NMor.moveBlock_single α γ hα hγ]
    exact moveBlock_sTen_state hA hpass (liveWord_single hα) (liveWord_single hγ) (NMor.unit C γ) hy

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
