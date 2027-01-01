module

public import SymPlGH.Evaluation.Odd.Record.NeutralRepAt

/-!
# The opened neutral representation of the right multiplications at a member

Lemma 15.24 (right multiplication uses the reversed direction and the other order of multiplication, for a
reordered neutral list without forming a reordered physical word).

At a member `C` of the phase calculation over an abstract action, a map `z : H_{W₁} → H_{I W₂}` acts on the neutral
values of `I` by right multiplication, the entering wires `W₁` carried past `I` by the symmetry:
`nact z = (m_I ⊗ 1_{W₂}) ∘ (1_I ⊗ z) ∘ σ_{W₁,I}` on words of read pieces, and `(m_I ⊗ 1_{W₂}) ∘ (1_I ⊗ z)` when no
wires enter (`PhaseComp.nWireR`).

* `PhaseComp.nwireRMor`, `PhaseComp.ω_nwireRMor`: the structural part `m_I ⊗ 1_{W₂}` and its fibre image;
  `PhaseComp.nwR`, `PhaseComp.ω_nwR`: the right action of an actual map and its fibre image
  `((i, w₂), (w₁, j)) ↦ (-1)^{|w₁| |j|} ∑_a m(i; j, a) Z((a, w₂), w₁)`.
* `PhaseComp.nWireR_lawsR`: **the laws of the opened representation of the right multiplications**
  (`PhaseComp.NeutralWire.LawsR`): with no wires it is the right multiplication of the word product, and on `I₁ I₂`
  the action of `(1 ⊗ g) z₁` is the action of `z₁` on `I₁`, the read wires crossing the cut leaving it, followed by the
  action of `g` on `I₂`.
* `PhaseComp.nrepR_nWireR`: the representation of a state through it is its right multiplication `nActR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The structural part -/

variable (C) in
/-- **The structural part of the right multiplication with leaving wires**: `m_I ⊗ 1_{W₂}` on `I (I W₂)`. -/
def nwireRMor (I W₂ : List (Fin V.pieces)) : C.NMor (I ++ (I ++ W₂)) (I ++ W₂) :=
  NMor.castSrc C (List.append_assoc I I W₂).symm ((NMor.wordMul C I).tensor (NMor.id C W₂))

/-- **The structural part in the fibre**: `((i, w₂), (a, (b, c))) ↦ m(i; a, b) [w₂ = c]`. -/
theorem ω_nwireRMor (I W₂ : List (Fin V.pieces)) (hI : C.LiveWord I) (hW₂ : C.LiveWord W₂)
    (i a b : WordSiteIdx (pieceSites V.spin V.parity) I) (w₂ c : WordSiteIdx (pieceSites V.spin V.parity) W₂) :
    (nwireRMor C I W₂).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (I ++ W₂)).symm (a,
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (b, c))) =
      VerificationData.mulVal I i a b * (if w₂ = c then 1 else 0) := by
  rw [nwireRMor, NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_tensor,
    NMor.ω_wordMul_eq I hI, NMor.ω_id W₂ hW₂]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    VerificationData.wordMulMat, Matrix.of_apply, Matrix.one_apply]

/-- With no leaving wires the word product beside the identity of the empty word is the word product, on a word of
read pieces. -/
theorem wordMul_tensor_id_nil (U : List (Fin V.pieces)) (hU : C.LiveWord U) :
    (NMor.wordMul C U).tensor (NMor.id C []) =
      NMor.castSrc C (List.append_nil (U ++ U)) (NMor.castTgt C (List.append_nil U).symm (NMor.wordMul C U)) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨i, ⟨⟩⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U []).symm.surjective y
  obtain ⟨⟨a, ⟨⟩⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ U) []).symm.surjective x
  rw [NMor.ω_tensor, NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_append_nil, NMor.ω_castTgt,
    Matrix.submatrix_apply, _root_.id, cast_site_append_nil, NMor.ω_id [] C.liveWord_nil, NMor.ω_wordMul_eq U hU]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply,
    ite_true, mul_one]

/-- With no leaving wires the structural part is the word product, on a word of read pieces. -/
theorem heq_nwireRMor_nil (U : List (Fin V.pieces)) (hU : C.LiveWord U) :
    HEq (nwireRMor C U []).1 (NMor.wordMul C U).1 := by
  show HEq (NMor.castSrc C (List.append_assoc U U []).symm ((NMor.wordMul C U).tensor (NMor.id C []))).1 _
  refine (NMor.heq_castSrc _ _).trans ?_
  rw [wordMul_tensor_id_nil U hU]
  exact (NMor.heq_castSrc _ _).trans (NMor.heq_castTgt _ _)

/-! ## The opened representation -/

variable (C) in
/-- **The entering wires carried past the word** by the symmetry `σ_{W₁,I}`; the opened identity when no wires
enter. -/
def nwireRIn : (W₁ I : List (Fin V.pieces)) → R.OMap (A.nw W₁ ++ A.nw I) (A.nw (I ++ W₁))
  | [], I => ocast R (by rw [A.nw_nil]; rfl) (by rw [List.append_nil]) (oid laws (A.nw I))
  | a :: W₁, I => ocast R (A.nw_append (a :: W₁) I) rfl (NMor.moveBlock C (a :: W₁) I).1

open scoped Classical in
variable (C) in
/-- **The right multiplication with entering and leaving wires** on a word of read pieces:
`z ↦ (m_I ⊗ 1_{W₂}) (1_I ⊗ z) σ_{W₁,I}`; zero when `W₁ I W₂` has a piece not read at the member. -/
def nwireRFun (W₁ I W₂ : List (Fin V.pieces)) (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) :
    R.OMap (A.nw W₁ ++ A.nw I) (A.nw I ++ A.nw W₂) :=
  if C.LiveWord (W₁ ++ (I ++ W₂)) then
    ocast R rfl (A.nw_append I W₂)
      (ocomp laws (nwireRMor C I W₂).1
        (ocomp laws (ocast R (A.nw_append I W₁).symm (A.nw_append I (I ++ W₂)).symm
          (otensor laws (NMor.id C I).1 z)) (nwireRIn C W₁ I)))
  else 0

/-- At a live word the opened right wire function is the transported wire map. -/
theorem nwireRFun_of_live {W₁ I W₂ : List (Fin V.pieces)} (h : C.LiveWord (W₁ ++ (I ++ W₂)))
    (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) :
    nwireRFun C W₁ I W₂ z = ocast R rfl (A.nw_append I W₂)
      (ocomp laws (nwireRMor C I W₂).1
        (ocomp laws (ocast R (A.nw_append I W₁).symm (A.nw_append I (I ++ W₂)).symm
          (otensor laws (NMor.id C I).1 z)) (nwireRIn C W₁ I))) := by
  classical
  unfold nwireRFun
  rw [ite_eq_left h]

/-- At a word that is not live the opened right wire function is zero. -/
theorem nwireRFun_of_not_live {W₁ I W₂ : List (Fin V.pieces)} (h : ¬ C.LiveWord (W₁ ++ (I ++ W₂)))
    (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) : nwireRFun C W₁ I W₂ z = 0 := by
  classical
  unfold nwireRFun
  rw [ite_eq_right h]

variable (C) in
/-- **The opened neutral representation of the right multiplications at the member** (Section 15). -/
def nWireR : C.NeutralWire where
  nact W₁ I W₂ :=
    { toFun := nwireRFun C W₁ I W₂
      map_add' := fun z z' => by
        by_cases h : C.LiveWord (W₁ ++ (I ++ W₂))
        · rw [nwireRFun_of_live h, nwireRFun_of_live h, nwireRFun_of_live h, otensor_add_right, ocast_add,
            ocomp_add_left, ocomp_add_right, ocast_add]
        · rw [nwireRFun_of_not_live h, nwireRFun_of_not_live h, nwireRFun_of_not_live h, add_zero]
      map_smul' := fun c z => by
        by_cases h : C.LiveWord (W₁ ++ (I ++ W₂))
        · rw [nwireRFun_of_live h, nwireRFun_of_live h, otensor_smul_right, ocast_smul, ocomp_smul_left,
            ocomp_smul_right, ocast_smul]
          rfl
        · rw [nwireRFun_of_not_live h, nwireRFun_of_not_live h, smul_zero] }

/-- The neutral action of the opened right wire is the opened right wire function. -/
theorem nWireR_nact (W₁ I W₂ : List (Fin V.pieces)) (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) :
    (nWireR C).nact W₁ I W₂ z = nwireRFun C W₁ I W₂ z := rfl

/-! ## The right action of an actual map -/

variable (C) in
/-- **The right action of an actual map with entering and leaving wires** as an actual map:
`(m_I ⊗ 1_{W₂}) (1_I ⊗ Z) σ_{W₁,I}`. -/
def nwR {W₁ I W₂ : List (Fin V.pieces)} (Z : C.NMor W₁ (I ++ W₂)) : C.NMor (W₁ ++ I) (I ++ W₂) :=
  (nwireRMor C I W₂).comp (((NMor.id C I).tensor Z).comp (NMor.moveBlock C W₁ I))

/-- **The right action of an actual map in the fibre**:
`((i, w₂), (w₁, j)) ↦ (-1)^{|w₁| |j|} ∑_a m(i; j, a) Z((a, w₂), w₁)`, on words of read pieces. -/
theorem ω_nwR {W₁ I W₂ : List (Fin V.pieces)} (hW₁ : C.LiveWord W₁) (hI : C.LiveWord I) (hW₂ : C.LiveWord W₂)
    (Z : C.NMor W₁ (I ++ W₂)) (i j : WordSiteIdx (pieceSites V.spin V.parity) I)
    (w₂ : WordSiteIdx (pieceSites V.spin V.parity) W₂) (w₁ : WordSiteIdx (pieceSites V.spin V.parity) W₁) :
    (nwR C Z).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) =
      sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₁ * Overlap.wordParity (pieceSites V.spin V.parity) j) *
        ∑ a, VerificationData.mulVal I i j a *
          Z.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, w₂)) w₁ := by
  have hId : ∀ (b : WordSiteIdx (pieceSites V.spin V.parity) I)
      (x : WordSiteIdx (pieceSites V.spin V.parity) (I ++ W₂)) (u : WordSiteIdx (pieceSites V.spin V.parity) I)
      (v : WordSiteIdx (pieceSites V.spin V.parity) W₁),
      ((NMor.id C I).tensor Z).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (I ++ W₂)).symm (b, x))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₁).symm (u, v)) =
        (if b = u then 1 else 0) * Z.ω x v := by
    intro b x u v
    rw [NMor.ω_tensor, NMor.ω_id I hI]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply]
  have hMB : ∀ (u : WordSiteIdx (pieceSites V.spin V.parity) I) (v : WordSiteIdx (pieceSites V.spin V.parity) W₁),
      (NMor.moveBlock C W₁ I).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₁).symm (u, v))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) =
        if u = j ∧ v = w₁ then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₁ *
          Overlap.wordParity (pieceSites V.spin V.parity) j) else 0 := by
    intro u v
    rw [NMor.ω_moveBlock W₁ hW₁ I hI]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hT : ∀ (b : WordSiteIdx (pieceSites V.spin V.parity) I)
      (x : WordSiteIdx (pieceSites V.spin V.parity) (I ++ W₂)),
      (((NMor.id C I).tensor Z).comp (NMor.moveBlock C W₁ I)).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (I ++ W₂)).symm (b, x))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) =
        (if b = j then 1 else 0) * (sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₁ *
          Overlap.wordParity (pieceSites V.spin V.parity) j) * Z.ω x w₁) := by
    intro b x
    rw [NMor.ω_comp, Matrix.mul_apply, sum_site_append]
    rw [Finset.sum_eq_single j (fun u _ hu => Finset.sum_eq_zero fun v _ => by
        rw [hMB u v, ite_eq_right (fun h => hu h.1), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single w₁ (fun v _ hv => by rw [hMB j v, ite_eq_right (fun h => hv h.2), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [hMB j w₁, ite_eq_left ⟨rfl, rfl⟩, hId]
    ring
  rw [nwR, NMor.ω_comp, Matrix.mul_apply, sum_site_append]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun x _ => by
      rw [hT b x, ite_eq_right hb, zero_mul, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [sum_site_append, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single w₂ (fun c _ hc => by
      rw [ω_nwireRMor I W₂ hI hW₂, ite_eq_right (fun h => hc h.symm), mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [ω_nwireRMor I W₂ hI hW₂, hT, ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- With no entering wires the symmetry is trivial on the right action of an actual map, on a word of read
pieces. -/
theorem tensor_comp_moveBlock_nil {I W₂ : List (Fin V.pieces)} (hI : C.LiveWord I) (Z : C.NMor [] (I ++ W₂)) :
    ((NMor.id C I).tensor Z).comp (NMor.moveBlock C [] I) =
      NMor.castSrc C (List.append_nil I).symm ((NMor.id C I).tensor Z) := by
  refine NMor.ω_injective ?_
  ext y x
  have hmb : ∀ t : WordSiteIdx (pieceSites V.spin V.parity) (I ++ []),
      (NMor.moveBlock C [] I).ω t x =
        if t = (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I []).symm (x, ()) then 1 else 0 := by
    intro t
    refine (NMor.ω_moveBlock (C := C) [] C.liveWord_nil I hI () x t).trans ?_
    simp [Overlap.wordParity, sgn]
  rw [NMor.ω_comp, NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, Matrix.mul_apply,
    cast_site_append_nil_symm (S := pieceSites V.spin V.parity) I _ x]
  rw [Finset.sum_eq_single ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I []).symm (x, ()))
    (fun t _ ht => by rw [hmb t, ite_eq_right ht, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    hmb, ite_eq_left rfl, mul_one]

/-- On a word of read pieces the opened representation of an actual map is the cast of the right action `nwR`. -/
theorem nwireRFun_eq_cast {W₁ I W₂ : List (Fin V.pieces)} (h : C.LiveWord (W₁ ++ (I ++ W₂)))
    (Z : C.NMor W₁ (I ++ W₂)) :
    nwireRFun C W₁ I W₂ Z.1 = ocast R (A.nw_append W₁ I) (A.nw_append I W₂) (nwR C Z).1 := by
  rw [nwireRFun_of_live h]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  show HEq _ (ocomp laws (nwireRMor C I W₂).1 (((NMor.id C I).tensor Z).comp (NMor.moveBlock C W₁ I)).1)
  cases W₁ with
  | nil =>
    have hI : C.LiveWord I := LiveWord.left (LiveWord.right h)
    rw [tensor_comp_moveBlock_nil hI Z]
    refine heq_ocomp (NeutralWire.nw_nil_append I) rfl rfl HEq.rfl ?_
    refine HEq.trans ?_ (NMor.heq_castSrc _ _).symm
    have hin : HEq (nwireRIn C [] I) (oid laws (A.nw (I ++ []))) := by
      show HEq (ocast R _ _ (oid laws (A.nw I))) _
      exact (heq_ocast _ _ _).trans (heq_oid (by rw [List.append_nil]))
    refine (heq_ocomp (by rw [A.nw_nil, List.nil_append, List.append_nil]) rfl rfl HEq.rfl hin).trans ?_
    rw [ocomp_oid_right]
    exact HEq.rfl
  | cons a W₁ =>
    have hin : HEq (nwireRIn C (a :: W₁) I) (NMor.moveBlock C (a :: W₁) I).1 := by
      show HEq (ocast R _ rfl (NMor.moveBlock C (a :: W₁) I).1) _
      exact heq_ocast _ _ _
    refine heq_ocomp (A.nw_append (a :: W₁) I).symm rfl rfl HEq.rfl ?_
    exact heq_ocomp (A.nw_append (a :: W₁) I).symm rfl rfl HEq.rfl hin

/-! ## No wires: the right multiplication of the word product -/

/-- **With no wires the opened representation is the right multiplication of the word product.** -/
theorem nWireR_nact_nilR (hA : A.Laws) (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)) :
    HEq ((nWireR C).nact [] U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y))
      (ocomp laws (NMor.wordMul C U).1 (ocast R (NeutralWire.nw_append_nw_nil U).symm (A.nw_append U U).symm
        (otensor laws (NMor.id C U).1 Y))) := by
  rw [nWireR_nact]
  by_cases hU : C.LiveWord U
  · have hU' : C.LiveWord ([] ++ (U ++ [])) := by rw [List.nil_append, List.append_nil]; exact hU
    rw [nwireRFun_of_live hU']
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp (NeutralWire.nw_nil_append U) (congrArg A.nw (congrArg (U ++ ·) (List.append_nil U)))
      (congrArg A.nw (List.append_nil U)) (heq_nwireRMor_nil U hU) ?_
    have hin : HEq (nwireRIn C [] U) (oid laws (A.nw U ++ A.nw [])) := by
      show HEq (ocast R _ _ (oid laws (A.nw U))) _
      exact (heq_ocast _ _ _).trans (heq_oid (by rw [A.nw_nil, List.append_nil]))
    refine (heq_ocomp (by rw [A.nw_nil, List.nil_append, List.append_nil]) (A.nw_append U [])
      (A.nw_append U (U ++ [])) (heq_ocast _ _ _) hin).trans ?_
    rw [ocomp_oid_right]
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor rfl rfl rfl (congrArg A.nw (List.append_nil U)) HEq.rfl (heq_ocast _ _ _)
  · have hU' : ¬ C.LiveWord ([] ++ (U ++ [])) := by rw [List.nil_append, List.append_nil]; exact hU
    rw [nwireRFun_of_not_live hU', wordMul_eq_zero_of_not_live hA U hU, PhaseWire.ocomp_zero_left']
    exact heq_zero_omap (NeutralWire.nw_nil_append U) (by rw [A.nw_nil, List.append_nil])

/-! ## The cut law -/

/-- **An actual map absorbs the identity of its source word.** -/
theorem ocomp_id_of_actual (hA : A.Laws) {X U : List (Fin V.pieces)} {f : R.OMap (A.nw X) (A.nw U)}
    (hf : f ∈ C.actual X U) : ocomp laws f (NMor.id C X).1 = f := by
  have hb := C.actual_bimodule _ hf
  show ocomp laws f (ocut R C.comp (A.projWord X)) = f
  rw [ocomp_ocut_right laws C.comp_central _ _ hb.1 hb.2.1, (PhaseWire.projWord_comp_actual hA hf).2,
    C.actual_cut _ _ f hf]

/-- The identity of `M I` is the tensor product of the identities, on a word of read pieces. -/
theorem id_tensor_id_eq (M I : List (Fin V.pieces)) (hMI : C.LiveWord (M ++ I)) :
    (NMor.id C M).tensor (NMor.id C I) = NMor.id C (M ++ I) := by
  refine NMor.ω_injective ?_
  rw [NMor.ω_tensor, NMor.ω_id M (LiveWord.left hMI), NMor.ω_id I (LiveWord.right hMI),
    NMor.ω_id (M ++ I) hMI]
  ext y x
  obtain ⟨⟨m, i⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) M I).symm.surjective y
  obtain ⟨⟨m', i'⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) M I).symm.surjective x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **An actual map absorbs the identity of the right factor of its source**, on a word of read pieces: for `f`
actual on `M I`, `f ∘ (1_M ⊗ id_I) = f`. -/
theorem actual_ocomp_oid_otensor_id (hA : A.Laws) {M I Y : List (Fin V.pieces)} (hMI : C.LiveWord (M ++ I))
    {f : R.OMap (A.nw (M ++ I)) (A.nw Y)} (hf : f ∈ C.actual (M ++ I) Y) {y : List (Fin R.letters)}
    (hy : A.nw Y = y) :
    ocomp laws (ocast R (A.nw_append M I) hy f) (otensor laws (oid laws (A.nw M)) (NMor.id C I).1) =
      ocast R (A.nw_append M I) hy f := by
  have hi := C.actual_bimodule _ (NMor.id C I).2
  have hidem : ocomp laws (NMor.id C I).1 (NMor.id C I).1 = (NMor.id C I).1 := id_ocomp_actual hA (NMor.id C I).2
  have key : ∀ {u u' v' : List (Fin R.letters)} (h : u = u') (hv : A.nw Y = v') (g : R.OMap u (A.nw Y))
      (T : R.OMap u' u'), ocast R h hv (ocomp laws g (ocast R h.symm h.symm T)) = ocomp laws (ocast R h hv g) T := by
    intro u u' v' h hv g T
    subst h hv
    rfl
  have e1 : ocast R (A.nw_append M I) hy f =
      ocomp laws (ocast R (A.nw_append M I) hy f) (otensor laws (NMor.id C M).1 (NMor.id C I).1) := by
    have h := ocomp_id_of_actual hA hf
    rw [← id_tensor_id_eq M I hMI] at h
    conv_lhs => rw [← h]
    exact key (A.nw_append M I) hy f _
  rw [e1, ← ocomp_assoc, otensor_ocomp laws _ _ _ _ (olin_oid _) hi.2.1, ocomp_oid_right, hidem]

/-- The sign rearrangement of the cut law of the right action: with `z a w ≠ 0 → p₁ = |a| + |w|`, the two orders of
summation agree. -/
theorem sum_sign_rearrangeR {ι₁ ι₂ κ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ] (M₁ : ι₁ → ℂ) (M₂ : ι₂ → ℂ)
    (gF : ι₂ → κ → ℂ) (zF : ι₁ → κ → ℂ) (pa : ι₁ → ZMod 2) (pw : κ → ZMod 2) (p₁ q₁ q₂ : ZMod 2)
    (heven : ∀ a w, zF a w ≠ 0 → p₁ = pa a + pw w) :
    sgn ℂ (p₁ * (q₁ + q₂)) * ∑ a₁, ∑ a₂, M₁ a₁ * M₂ a₂ * sgn ℂ (q₂ * pa a₁) * ∑ w, gF a₂ w * zF a₁ w =
      ∑ w, (sgn ℂ (pw w * q₂) * ∑ a₂, M₂ a₂ * gF a₂ w) * (sgn ℂ (p₁ * q₁) * ∑ a₁, M₁ a₁ * zF a₁ w) := by
  have hs : ∀ a w, zF a w * (sgn ℂ (p₁ * (q₁ + q₂)) * sgn ℂ (q₂ * pa a)) =
      zF a w * (sgn ℂ (pw w * q₂) * sgn ℂ (p₁ * q₁)) := by
    intro a w
    by_cases h : zF a w = 0
    · rw [h, zero_mul, zero_mul]
    · have h2 : (2 : ZMod 2) = 0 := rfl
      rw [← sgn_add, ← sgn_add, heven a w h]
      congr 2
      linear_combination (pa a * q₂) * h2
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun w _ => ?_
  linear_combination (M₁ a₁ * M₂ a₂ * gF a₂ w) * hs a₁ w

/-- **The cut law of the right actions in the fibre** (Section 15): on words of read pieces the right action of
`(1 ⊗ g) z₁` on `I₁ I₂` is the right action of `z₁` on `I₁`, the wires `W` leaving it, followed by the right action
of `g` on `I₂`. -/
theorem nwR_append {W₁ I₁ W I₂ W₂ : List (Fin V.pieces)} (hW₁ : C.LiveWord W₁) (hI₁ : C.LiveWord I₁)
    (hI₂ : C.LiveWord I₂) (hW : C.LiveWord W) (hW₂ : C.LiveWord W₂) (z₁ : C.NMor W₁ (I₁ ++ W))
    (g : C.NMor W (I₂ ++ W₂)) :
    nwR C (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor g).comp z₁)) =
      NMor.castSrc C (List.append_assoc W₁ I₁ I₂).symm (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm
        (((NMor.id C I₁).tensor (nwR C g)).comp
          (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwR C z₁).tensor (NMor.id C I₂))))) := by
  have hI : C.LiveWord (I₁ ++ I₂) := LiveWord.append hI₁ hI₂
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨p, w₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm.surjective y
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm.surjective p
  obtain ⟨⟨w₁, q⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ (I₁ ++ I₂)).symm.surjective x
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm.surjective q
  -- the input of the left side
  have hZ : ∀ (a₁ : WordSiteIdx (pieceSites V.spin V.parity) I₁) (a₂ : WordSiteIdx (pieceSites V.spin V.parity) I₂),
      (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor g).comp z₁)).ω
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (a₁, a₂), w₂)) w₁ =
        ∑ w, g.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (a₂, w₂)) w *
          z₁.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (a₁, w)) w₁ := by
    intro a₁ a₂
    rw [NMor.ω_castTgt, Matrix.submatrix_apply, _root_.id, cast_site_assoc_symm, NMor.ω_comp, Matrix.mul_apply,
      sum_site_append]
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [NMor.ω_tensor, NMor.ω_id I₁ hI₁]
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
        Matrix.one_apply, ite_true, one_mul]
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [NMor.ω_tensor, NMor.ω_id I₁ hI₁]
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
        Matrix.one_apply]
      rw [ite_eq_right (fun h => hu h.symm), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the right side as a sum over the crossing wires
  have hR : ∀ (v₁ : WordSiteIdx (pieceSites V.spin V.parity) I₁) (w : WordSiteIdx (pieceSites V.spin V.parity) W)
      (v₃ : WordSiteIdx (pieceSites V.spin V.parity) I₂),
      ((NMor.id C I₁).tensor (nwR C g)).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ (I₂ ++ W₂)).symm
            (i₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (i₂, w₂)))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ (W ++ I₂)).symm
            (v₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, v₃))) *
        (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwR C z₁).tensor (NMor.id C I₂))).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ (W ++ I₂)).symm
            (v₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, v₃)))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (W₁ ++ I₁) I₂).symm
            ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I₁).symm (w₁, j₁), j₂)) =
        (if i₁ = v₁ then 1 else 0) * (if v₃ = j₂ then 1 else 0) *
          ((nwR C g).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (i₂, w₂))
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, v₃)) *
            (nwR C z₁).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (v₁, w))
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I₁).symm (w₁, j₁))) := by
    intro v₁ w v₃
    rw [NMor.ω_castTgt, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_tensor, NMor.ω_tensor,
      NMor.ω_id I₁ hI₁, NMor.ω_id I₂ hI₂]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply]
    ring
  have hRR : (NMor.castSrc C (List.append_assoc W₁ I₁ I₂).symm (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm
      (((NMor.id C I₁).tensor (nwR C g)).comp
        (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwR C z₁).tensor (NMor.id C I₂)))))).ω
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (i₁, i₂), w₂))
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ (I₁ ++ I₂)).symm
        (w₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (j₁, j₂))) =
      ∑ w, (nwR C g).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (i₂, w₂))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, j₂)) *
        (nwR C z₁).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (i₁, w))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I₁).symm (w₁, j₁)) := by
    rw [NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_castTgt, Matrix.submatrix_apply,
      _root_.id, cast_site_assoc_symm, NMor.ω_comp, Matrix.mul_apply, sum_site_append]
    rw [Finset.sum_eq_single i₁ (fun v₁ _ hv => by
        rw [sum_site_append]
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v₃ _ => ?_
        rw [hR v₁ w v₃, ite_eq_right (fun h => hv h.symm), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [sum_site_append]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single j₂ (fun v₃ _ hv => by rw [hR i₁ w v₃, ite_eq_right hv, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hR i₁ w j₂, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
  have hLL : (nwR C (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor g).comp z₁))).ω
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (i₁, i₂), w₂))
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ (I₁ ++ I₂)).symm
        (w₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (j₁, j₂))) =
      sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₁ *
        (Overlap.wordParity (pieceSites V.spin V.parity) j₁ + Overlap.wordParity (pieceSites V.spin V.parity) j₂)) *
        ∑ a₁, ∑ a₂, VerificationData.mulVal I₁ i₁ j₁ a₁ * VerificationData.mulVal I₂ i₂ j₂ a₂ *
          sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) j₂ *
            Overlap.wordParity (pieceSites V.spin V.parity) a₁) *
          ∑ w, g.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (a₂, w₂)) w *
            z₁.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (a₁, w)) w₁ := by
    rw [ω_nwR hW₁ hI hW₂, sum_site_append, SymPlGH.Evaluation.Odd.Record.wordParity_append
      (S := pieceSites V.spin V.parity) I₁ I₂, Equiv.apply_symm_apply]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [hZ a₁ a₂, VerificationData.mulVal_append, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  rw [hLL, hRR]
  refine (Eq.trans ?_ (Finset.sum_congr rfl fun w _ => by rw [ω_nwR hW hI₂ hW₂, ω_nwR hW₁ hI₁ hW]).symm)
  exact sum_sign_rearrangeR (fun a₁ => VerificationData.mulVal I₁ i₁ j₁ a₁)
    (fun a₂ => VerificationData.mulVal I₂ i₂ j₂ a₂)
    (fun a₂ w => g.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (a₂, w₂)) w)
    (fun a₁ w => z₁.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (a₁, w)) w₁)
    (fun a => Overlap.wordParity (pieceSites V.spin V.parity) a)
    (fun w => Overlap.wordParity (pieceSites V.spin V.parity) w)
    _ _ _ (fun a w hne => by
      have hp := NMor.siteEven_ω z₁ _ _ hne
      rw [SymPlGH.Evaluation.Odd.Record.wordParity_append (S := pieceSites V.spin V.parity) I₁ W,
        Equiv.apply_symm_apply] at hp
      exact hp.symm)

/-- **The cut law of the opened neutral representation of the right multiplications** (Section 15): for actual
`z₁ : H_{W₁} → H_{I₁ W}` and `g : H_W → H_{I₂ W₂}` with read wires `W`, the action of `(1 ⊗ g) z₁` on `I₁ I₂` is the
action of `z₁` on `I₁`, the wires `W` leaving it, followed by the action of `g` on `I₂`. -/
theorem nWireR_nact_append (hA : A.Laws) (W₁ I₁ W I₂ W₂ : List (Fin V.pieces))
    (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W))) (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂)))
    (hz : z₁ ∈ C.actual W₁ (I₁ ++ W)) (hg : g ∈ C.actual W (I₂ ++ W₂)) (hW : C.LiveWord W) :
    HEq ((nWireR C).nact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
      (ocomp laws (otensor laws (oid laws (A.nw I₁)) ((nWireR C).nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws ((nWireR C).nact W₁ I₁ W z₁) (oid laws (A.nw I₂))))) := by
  have hsrc : A.nw W₁ ++ A.nw (I₁ ++ I₂) = (A.nw W₁ ++ A.nw I₁) ++ A.nw I₂ := by
    rw [A.nw_append, List.append_assoc]
  have htgt : A.nw (I₁ ++ I₂) ++ A.nw W₂ = A.nw I₁ ++ (A.nw I₂ ++ A.nw W₂) := by
    rw [A.nw_append, List.append_assoc]
  by_cases hL : C.LiveWord (W₁ ++ ((I₁ ++ I₂) ++ W₂))
  · have hW₁ : C.LiveWord W₁ := LiveWord.left hL
    have hR' : C.LiveWord ((I₁ ++ I₂) ++ W₂) := LiveWord.right hL
    have hI₁ : C.LiveWord I₁ := LiveWord.left (LiveWord.left hR')
    have hI₂ : C.LiveWord I₂ := LiveWord.right (LiveWord.left hR')
    have hW₂ : C.LiveWord W₂ := LiveWord.right hR'
    have h₂ : C.LiveWord (W ++ (I₂ ++ W₂)) := LiveWord.append hW (LiveWord.append hI₂ hW₂)
    have h₁ : C.LiveWord (W₁ ++ (I₁ ++ W)) := LiveWord.append hW₁ (LiveWord.append hI₁ hW)
    let z₁N : C.NMor W₁ (I₁ ++ W) := ⟨z₁, hz⟩
    let gN : C.NMor W (I₂ ++ W₂) := ⟨g, hg⟩
    have hLHS : HEq ((nWireR C).nact W₁ (I₁ ++ I₂) W₂
        (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm) (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
        (nwR C (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor gN).comp z₁N))).1 := by
      rw [nWireR_nact, show ocomp laws (PhaseWire.idTensor A I₁ g) z₁ = (((NMor.id C I₁).tensor gN).comp z₁N).1 from
        idTensor_comp_eq hA I₁ gN z₁N, ← NMor.castTgt_val, nwireRFun_eq_cast hL]
      exact heq_ocast _ _ _
    have hGb : R.OBimod laws (ocast R (A.nw_append W₁ I₁) (A.nw_append I₁ W) (nwR C z₁N).1) :=
      obimod_ocast _ _ (C.actual_bimodule _ (nwR C z₁N).2)
    have hFb : R.OBimod laws (ocast R (A.nw_append W I₂) (A.nw_append I₂ W₂) (nwR C gN).1) :=
      obimod_ocast _ _ (C.actual_bimodule _ (nwR C gN).2)
    have hGP : ocomp laws (otensor laws (NMor.id C I₁).1 (oid laws (A.nw W)))
        (ocast R (A.nw_append W₁ I₁) (A.nw_append I₁ W) (nwR C z₁N).1) =
        ocast R (A.nw_append W₁ I₁) (A.nw_append I₁ W) (nwR C z₁N).1 := by
      have e : ∀ {x : List (Fin R.letters)} (hs : A.nw (W₁ ++ I₁) = x),
          ocomp laws (otensor laws (NMor.id C I₁).1 (oid laws (A.nw W)))
            (ocast R hs (A.nw_append I₁ W) (nwR C z₁N).1) = ocast R hs (A.nw_append I₁ W) (nwR C z₁N).1 := by
        intro x hs
        subst hs
        exact id_otensor_oid_ocomp_actual hA (nwR C z₁N).2
      exact e _
    have hFP : ocomp laws (ocast R (A.nw_append W I₂) (A.nw_append I₂ W₂) (nwR C gN).1)
        (otensor laws (oid laws (A.nw W)) (NMor.id C I₂).1) =
        ocast R (A.nw_append W I₂) (A.nw_append I₂ W₂) (nwR C gN).1 :=
      actual_ocomp_oid_otensor_id hA (LiveWord.append hW hI₂) (nwR C gN).2 (A.nw_append I₂ W₂)
    have hRHS : HEq (ocomp laws (otensor laws (oid laws (A.nw I₁)) ((nWireR C).nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws ((nWireR C).nact W₁ I₁ W z₁) (oid laws (A.nw I₂)))))
        (((NMor.id C I₁).tensor (nwR C gN)).comp
          (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwR C z₁N).tensor (NMor.id C I₂)))).1 := by
      rw [nWireR_nact, nWireR_nact, nwireRFun_eq_cast h₂ gN, nwireRFun_eq_cast h₁ z₁N,
        ocomp_oid_otensor_proj _ _ _ _ hGb hFb (C.actual_bimodule _ (NMor.id C I₁).2)
          (C.actual_bimodule _ (NMor.id C I₂).2) hGP hFP]
      show HEq _ (ocomp laws ((NMor.id C I₁).tensor (nwR C gN)).1
        (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwR C z₁N).tensor (NMor.id C I₂))).1)
      refine heq_ocomp (by rw [A.nw_append, A.nw_append]) (by rw [A.nw_append, A.nw_append])
        (by rw [A.nw_append, A.nw_append]) ?_ ?_
      · refine HEq.trans ?_ (heq_ocast _ _ _).symm
        exact heq_otensor rfl rfl (A.nw_append W I₂).symm (A.nw_append I₂ W₂).symm HEq.rfl (heq_ocast _ _ _)
      · rw [NMor.castTgt_val]
        refine (heq_ocast _ _ _).trans (HEq.trans ?_ ((heq_ocast _ _ _).trans (heq_ocast _ _ _)).symm)
        exact heq_otensor (A.nw_append W₁ I₁).symm (A.nw_append I₁ W).symm rfl rfl (heq_ocast _ _ _) HEq.rfl
    refine hLHS.trans (HEq.trans ?_ hRHS.symm)
    rw [nwR_append hW₁ hI₁ hI₂ hW hW₂ z₁N gN]
    exact (NMor.heq_castSrc _ _).trans (NMor.heq_castTgt _ _)
  · rw [nWireR_nact, nwireRFun_of_not_live hL]
    by_cases h₂ : C.LiveWord (W ++ (I₂ ++ W₂))
    · have h₁ : ¬ C.LiveWord (W₁ ++ (I₁ ++ W)) := fun h₁ =>
        hL (LiveWord.append (LiveWord.left h₁) (LiveWord.append (LiveWord.append
          (LiveWord.left (LiveWord.right h₁)) (LiveWord.left (LiveWord.right h₂)))
          (LiveWord.right (LiveWord.right h₂))))
      rw [nWireR_nact W₁ I₁ W, nwireRFun_of_not_live h₁, otensor_zero_left, ocast_zero, ocomp_zero_right]
      exact heq_zero_omap hsrc htgt
    · have hz0 : otensor laws (oid laws (A.nw I₁)) ((nWireR C).nact W I₂ W₂ g) = 0 := by
        rw [nWireR_nact, nwireRFun_of_not_live h₂]
        have := otensor_smul_right (laws := laws) (0 : L.K) (oid laws (A.nw I₁))
          (0 : R.OMap (A.nw W ++ A.nw I₂) (A.nw I₂ ++ A.nw W₂))
        rw [zero_smul, zero_smul] at this
        exact this
      rw [hz0, PhaseWire.ocomp_zero_left']
      exact heq_zero_omap hsrc htgt

/-- **The laws of the opened neutral representation of the right multiplications at the member** (Lemma 15.24;
`PhaseComp.NeutralWire.LawsR`). -/
theorem nWireR_lawsR (hA : A.Laws) : (nWireR C).LawsR where
  nact_append W₁ I₁ W I₂ W₂ z₁ g hz hg hW := nWireR_nact_append hA W₁ I₁ W I₂ W₂ z₁ g hz hg hW
  nact_nilR U Y := nWireR_nact_nilR hA U Y

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
