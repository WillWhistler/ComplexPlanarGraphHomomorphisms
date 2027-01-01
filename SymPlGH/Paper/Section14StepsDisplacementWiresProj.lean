module

public import SymPlGH.Paper.Section14StepsDisplacementWiresStep4

/-!
# The turned tensor of a map on the matrices (Section 14.6, Lemma 14.17 (c))

* `turned_realisableC` : for a realisable map `S` on `V ⊗ V^∨`, the tensor with two of its legs turned,
  `T((p₁, p₂), (q₁, q₂)) = S((q₁, p₁), (q₂, p₂))`, is realisable on `V^∨ ⊗ V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsDisplacementWiresProj

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsWireSystem
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The turned tensor of a realisable map on the matrices is realisable.** -/
theorem turned_realisableC {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty X] (V : ChargedWire D X)
    {S : Matrix (X × X) (X × X) ℂ} (hS : RealisableC (prodC V V.dual) (prodC V V.dual) S) :
    RealisableC (prodC V.dual V) (prodC V.dual V) (Matrix.of fun (p q : X × X) => S (q.1, p.1) (q.2, p.2)) := by
  have cup0 := V.dual.cupS_holds
  have cup : (coordinateCupColumn : Matrix (X × X) Unit ℂ) ∈ D.residuePalette.currentCodeMapBank Fin.elim0
      (prodC V.dual V).word Fin.elim0 (prodC V.dual V).cur emptyPacketChart (prodC V.dual V).chart := by
    have h := D.residuePalette.currentCodeMapBank_series (by
        rw [V.dual.matrices.iso]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) cup0
      (RealisableC.prod (realisableC_id V.dual) (realisableC_dualDual V))
    rw [one_kronecker_one, Matrix.one_mul] at h
    exact h
  have I : RealisableC (prodC V.dual V) (prodC (prodC V.dual V) (prodC V.dual V)) _ :=
    StepsWeightChannel.insertRight_current (prodC V.dual V).unit cup
  have T1 : RealisableC (prodC V.dual V) (prodC V.dual (prodC (prodC V V.dual) V))
      (Matrix.of fun (o : X × ((X × X) × X)) (i : X × X) =>
        if o.1 = i.1 ∧ o.2.1.1 = i.2 ∧ o.2.1.2 = o.2.2 then (1 : ℂ) else 0) := by
    have h := RealisableC.comp (RealisableC.comp I (realisableC_assocR V.dual V (prodC V.dual V)))
      (RealisableC.prod (realisableC_id V.dual) (realisableC_assocL V V.dual V))
    convert h using 1
    ext ⟨x, ⟨y, z⟩, w⟩ ⟨a, b⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
      coordinateCupColumn]
    simp [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
    by_cases h1 : x = a <;> by_cases h2 : y = b <;> by_cases h3 : w = z <;> simp [h1, h2, h3]
  have T2 : RealisableC (prodC V.dual V) (prodC V.dual (prodC (prodC V V.dual) V))
      (Matrix.of fun (o : X × ((X × X) × X)) (i : X × X) => if o.1 = i.1 then S o.2.1 (i.2, o.2.2) else 0) := by
    have h := RealisableC.comp T1 (RealisableC.prod (realisableC_id V.dual) (RealisableC.prod hS (realisableC_id V)))
    convert h using 1
    ext ⟨x, ⟨y, z⟩, w⟩ ⟨a, b⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite]
  have T3 : RealisableC (prodC V.dual V) (prodC (prodC V.dual V) (prodC V.dual V))
      (Matrix.of fun (o : (X × X) × (X × X)) (i : X × X) =>
        if o.1.1 = i.1 then S (o.1.2, o.2.1) (i.2, o.2.2) else 0) := by
    have h := RealisableC.comp (RealisableC.comp T2 (RealisableC.prod (realisableC_id V.dual)
      (realisableC_assocR V V.dual V))) (realisableC_assocL V.dual V (prodC V.dual V))
    convert h using 1
    ext ⟨⟨x, y⟩, ⟨z, w⟩⟩ ⟨a, b⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have cap := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible cup
  have Q0 := D.residuePalette.currentCodeMapBank_parallel cap (prodC V.dual V).unit
  have Q1 := D.residuePalette.currentCodeMapBank_recastCuts Q0 rfl
    (show (prodC V.dual V).len = 0 + (prodC V.dual V).len by omega)
    rfl ?_ rfl ?_ (Equiv.refl _) (Equiv.punitProd (X × X)).symm (v' := (prodC V.dual V).word)
    (q' := (prodC V.dual V).cur) (B' := (prodC V.dual V).chart)
    (u' := (prodC (prodC V.dual V) (prodC V.dual V)).word) (p' := (prodC (prodC V.dual V) (prodC V.dual V)).cur)
    (A' := (prodC (prodC V.dual V) (prodC V.dual V)).chart) rfl ?_
  · have Q2 : RealisableC (prodC (prodC V.dual V) (prodC V.dual V)) (prodC V.dual V) _ := Q1
    have Y := RealisableC.comp T3 Q2
    unfold RealisableC at Y ⊢
    convert Y using 1
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, conjTranspose_apply, coordinateCupColumn,
      Equiv.refl_apply, Equiv.punitProd_symm_apply, id]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite]
  · funext i
    simp only [Function.comp_apply]
    rw [show Fin.cast (show (prodC V.dual V).len = 0 + (prodC V.dual V).len by omega) i = Fin.natAdd 0 i from
      Fin.ext (by simp), Fin.append_right]
  · funext i
    simp only [Function.comp_apply]
    rw [show Fin.cast (show (prodC V.dual V).len = 0 + (prodC V.dual V).len by omega) i = Fin.natAdd 0 i from
      Fin.ext (by simp), Fin.append_right]
  · ext pins x
    rw [Matrix.submatrix_apply]
    simp only [Equiv.punitProd_symm_apply]
    rw [oPC_apply]
    simp only [emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1
    funext k
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp)

section Datum

open SymPlGH.Paper.StepsWeightWireKap

variable (D)

theorem matricesChart_real {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlWire D c).matricesChart.map (starRingEnd ℂ) = (controlWire D c).matricesChart := by
  have real : ∀ x u, star ((controlWire D c).chart x u) = (controlWire D c).chart x u := fun x u => by
    have h := congrFun (congrFun (controlWire_dualChart D c) x) u
    change star ((controlWire D c).chart (x ∘ Fin.rev) u) = _ at h
    rwa [show x ∘ Fin.rev = x from funext fun k => by fin_cases k; rfl] at h
  ext pins ⟨i, j⟩
  simp only [Matrix.map_apply, FramedWire.matricesChart, oPC_apply, map_mul]
  rw [controlWire_dualChart]
  exact congrArg₂ (· * ·) (real _ _) (real _ _)

/-- **The projection onto the wire of a channel on the matrices is realisable** (Lemma 14.17 (c)): the tensor of
the map of `W E_g`, conjugated and with two of its legs turned, is `d` times the projection onto `W 𝒜`. -/
theorem dispProj_of_sop {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)] {r d : ℕ} [NeZero r]
    {A : StepsDisplacement.SideAlgebra (Fin q) r d} (M : StepsDisplacement.DisplacementWire A)
    (hS : RealisableOnMatrices (controlWire D c) (StepsChannel.sop (fun g => M.W * A.E g))) :
    RealisableOnMatrices (controlWire D c) (StepsDisplacementFrame.dispProj M) := by
  have hT : StepsChannel.sop (fun g => M.W * A.E g) ≠ 0 := by
    intro h0
    have e := StepsChannel.sop_mulVec (fun g => M.W * A.E g) 1
    rw [h0, Matrix.zero_mulVec] at e
    have e1 : StepsChannel.kraus (fun g => M.W * A.E g) 1 = 1 := by
      have := StepsOtherPassageChannel.WE_sum_adj M
      simpa [StepsChannel.kraus] using this
    rw [e1] at e
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin q))
    have := congrFun e (x, x)
    simp [StepsChannel.vecE] at this
  obtain ⟨p0, x0, hne⟩ := exists_nonzero_reading (matricesChart_iso (controlWire D c))
    (matricesChart_iso (controlWire D c)) hT
  have hS0 := rescale_current hS p0 x0 hne
  set k := ((controlWire D c).matricesChart * StepsChannel.sop (fun g => M.W * A.E g) *
    (controlWire D c).matricesChartᴴ) p0 x0
  have hC := D.residuePalette.currentCodeMapBank_conjugate c.mirror c.conjugate c.compatible c.edge c.left c.right hS0
  rw [matricesChart_real D c, neg_zero] at hC
  have hSC : RealisableC (prodC (controlWire D c).toCharged (controlWire D c).toCharged.dual)
      (prodC (controlWire D c).toCharged (controlWire D c).toCharged.dual)
      ((k⁻¹ • StepsChannel.sop (fun g => M.W * A.E g)).map (starRingEnd ℂ)) := by
    unfold RealisableC
    change _ ∈ D.residuePalette.currentCodeMapBank _ _ (controlWire D c).toCharged.matrices.cur
      (controlWire D c).toCharged.matrices.cur _ _
    rw [matrices_cur_zero D]
    exact hC
  have hTu := turned_realisableC c _ hSC
  have e : (Matrix.of fun (p q : Fin q × Fin q) =>
      ((k⁻¹ • StepsChannel.sop (fun g => M.W * A.E g)).map (starRingEnd ℂ)) (q.1, p.1) (q.2, p.2)) =
      (star k⁻¹ * (d : ℂ)) • StepsDisplacementFrame.dispProj M := by
    rw [mul_smul, ← StepsDisplacementFrame.choi_WE]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, StepsChannel.sop,
      StepsChannelBridge.choi, map_mul, map_sum, Complex.conj_conj]
    simp only [Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [e] at hTu
  unfold RealisableC at hTu
  have z : (prodC (controlWire D c).toCharged.dual (controlWire D c).toCharged).cur = 0 := by
    change Fin.append (fun i : Fin (controlWire D c).len => -(0 : Fin (controlWire D c).len → D.residuePalette.PortCurrent) i.rev)
      (0 : Fin (controlWire D c).len → D.residuePalette.PortCurrent) = 0
    simp only [Pi.zero_apply, neg_zero]
    exact appendZero
  rw [z] at hTu
  have h0 := neutralBank_of_currentBank hTu
  have hk : star k⁻¹ * (d : ℂ) ≠ 0 := mul_ne_zero (star_ne_zero.mpr (inv_ne_zero hne))
    (Nat.cast_ne_zero.mpr (StepsDisplacementFrame.sideParts_ne_zero A))
  have h1 := D.neutralCodeMapBank_smul h0 _ (inv_ne_zero hk)
  rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at h1
  unfold RealisableOnMatrices FramedWire.matricesWord FramedWire.matricesChart
  rw [controlWire_dualChart, controlWire_dualWord]
  change _ ∈ D.neutralCodeMapBank (Fin.append ((controlWire D c).word ∘ Fin.rev) (controlWire D c).word)
    (Fin.append ((controlWire D c).word ∘ Fin.rev) (controlWire D c).word)
    (orderedProductChart (reverseDualProbeChart (controlWire D c).chart) (controlWire D c).chart)
    (orderedProductChart (reverseDualProbeChart (controlWire D c).chart) (controlWire D c).chart) at h1
  rw [show reverseDualProbeChart (controlWire D c).chart = (controlWire D c).chart from controlWire_dualChart D c,
    show (controlWire D c).word ∘ Fin.rev = (controlWire D c).word from controlWire_dualWord D c] at h1
  exact h1

theorem eq_of_ray_idempotent {Z : Type} [Fintype Z] [DecidableEq Z] {Pm Qm : Matrix Z Z ℂ}
    (hP : Pm * Pm = Pm) (hQ : Qm * Qm = Qm) (hP0 : Pm ≠ 0) (hQ0 : Qm ≠ 0)
    (h : projectiveRay ℂ Pm = projectiveRay ℂ Qm) : Pm = Qm := by
  have hm : Pm ∈ projectiveRay ℂ Qm := by rw [← h]; exact Submodule.mem_span_singleton_self Pm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have e1 : (c * c) • Qm = c • Qm := by
    have := hP
    rw [← hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ] at this
    exact this
  have hc2 : c * c = c := by
    by_contra hne
    apply hQ0
    have e2 : (c * c - c) • Qm = 0 := by rw [sub_smul, e1, sub_self]
    exact (smul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hne)
  have hc1 : c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h0 | h1
    · exfalso; apply hP0; rw [← hc, h0, zero_smul]
    · exact sub_eq_zero.mp h1
  rw [← hc, hc1, one_smul]

theorem dispProj_idem [Nonempty (Fin q)] {r d : ℕ} [NeZero r] {A : StepsDisplacement.SideAlgebra (Fin q) r d}
    (M : StepsDisplacement.DisplacementWire A) :
    StepsDisplacementFrame.dispProj M * StepsDisplacementFrame.dispProj M = StepsDisplacementFrame.dispProj M := by
  simp only [StepsDisplacementFrame.dispProj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (StepsDisplacementFrame.dispBasis M)ᴴ, StepsDisplacementFrame.dispBasis_iso, Matrix.one_mul]

theorem dispProj_ne_zero [Nonempty (Fin q)] {r d : ℕ} [NeZero r] {A : StepsDisplacement.SideAlgebra (Fin q) r d}
    (M : StepsDisplacement.DisplacementWire A) : StepsDisplacementFrame.dispProj M ≠ 0 := by
  intro h0
  have e : (StepsDisplacementFrame.dispBasis M)ᴴ * StepsDisplacementFrame.dispProj M *
      StepsDisplacementFrame.dispBasis M = 1 := by
    simp only [StepsDisplacementFrame.dispProj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (StepsDisplacementFrame.dispBasis M)ᴴ (StepsDisplacementFrame.dispBasis M),
      StepsDisplacementFrame.dispBasis_iso, Matrix.one_mul]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul] at e
  have := congrFun (congrFun e 0) 0
  simp at this

/-- **The displacement wires of a side are finitely many** (Lemma 14.17 (c)): the projections onto the wires of
the channels on the matrices are realisable at the four legs of the colour wire, finite type leaves finitely many
lines there, and two projections on one line are equal. -/
theorem exists_displacementWires {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)]
    (finite : FiniteAt D (controlWire D c).matricesWord) {r d : ℕ} [NeZero r]
    (A : StepsDisplacement.SideAlgebra (Fin q) r d) :
    ∃ (k : ℕ) (DL : Fin k → StepsDisplacement.DisplacementWire A),
      (∀ i, RealisableOnMatrices (controlWire D c) (StepsChannel.sop (fun g => (DL i).W * A.E g))) ∧
      ∀ M : StepsDisplacement.DisplacementWire A,
        RealisableOnMatrices (controlWire D c) (StepsChannel.sop (fun g => M.W * A.E g)) →
        ∃ i, StepsDisplacementFrame.dispProj (DL i) = StepsDisplacementFrame.dispProj M := by
  set S : Set (Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := {Pr | ∃ M : StepsDisplacement.DisplacementWire A,
    RealisableOnMatrices (controlWire D c) (StepsChannel.sop (fun g => M.W * A.E g)) ∧
      StepsDisplacementFrame.dispProj M = Pr} with hSdef
  have hsub : S ⊆ D.neutralCodeMapBank (controlWire D c).matricesWord (controlWire D c).matricesWord
      (controlWire D c).matricesChart (controlWire D c).matricesChart := by
    rintro _ ⟨M, hM, rfl⟩
    exact dispProj_of_sop D c M hM
  have hR := finite_bank_rays (controlWire D c).matricesChart (matricesChart_iso (controlWire D c)) finite
  have hinj : Set.InjOn (projectiveRay ℂ) S := by
    rintro _ ⟨M, -, rfl⟩ _ ⟨N, -, rfl⟩ h
    exact eq_of_ray_idempotent (dispProj_idem M) (dispProj_idem N) (dispProj_ne_zero M) (dispProj_ne_zero N) h
  have hS : S.Finite := Set.Finite.of_finite_image (hR.subset (Set.image_mono hsub)) hinj
  classical
  let T := hS.toFinset
  let e := T.equivFin
  have mem : ∀ i : Fin T.card, (e.symm i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ∈ S := fun i =>
    hS.mem_toFinset.mp (e.symm i).2
  refine ⟨T.card, fun i => (mem i).choose, fun i => (mem i).choose_spec.1, fun M hM => ?_⟩
  have hMS : StepsDisplacementFrame.dispProj M ∈ T := hS.mem_toFinset.mpr ⟨M, hM, rfl⟩
  refine ⟨e ⟨_, hMS⟩, ?_⟩
  have := (mem (e ⟨_, hMS⟩)).choose_spec.2
  rw [this, Equiv.symm_apply_apply]

end Datum

end SymPlGH.Paper.StepsDisplacementWiresProj
