module

public import SymPlGH.Evaluation.Odd.Record.PathMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint state of a path

Lemma 15.24 (the endomorphism algebra of a word is a `*`-algebra acting on the word; the
product of `H_T` is composition), Lemma 15.17 (the product chart and its inverse are actual; the
adjoint of the right action through the Frobenius cup), Lemma 15.17 (the reading at an atom is a
`*`-functor).

* `WholeLifts.stateLeft`, `WholeLifts.stateAdj`: the left multiplication `L_x = m_U (x ⊗ π_U)` by a state of the whole
  algebra of a word, and the adjoint state `x♯ = L_x^† u_U`.
* `WholeLifts.AtomReading.op_stateAdj`: at an atom the operator of the adjoint state is the adjoint of the operator,
  `op(x♯) = op(x)ᴴ`, from the coordinate identity `opCoordsOf_conjTranspose`.
* `WholeLifts.pathChart_stateLeft`: the chart carries the left multiplication to the action on the first leg,
  `P_U L_x = (act_U x ⊗ 1) P_U`, by the product chart and the nested left multiplication (`heq_nest_state`).
* `WholeLifts.act_stateAdj`: the adjoint state acts by the adjoint, `act_U x♯ = (act_U x)^†`: at an atom from which
  the path is live the chart is isometric and its final projection is the reader corner, so the chart of `x♯` is the
  unbending of `(act_U x)^†`, and unbending is injective (`unbendMap_injective`); at an atom from which the path fails
  both actions vanish (`act_eq_zero_of_dead`).
* `WholeLifts.act_adj`: a state at an atom read as the coordinates of `Xᴴ` acts by the adjoint of the action of a state
  read as the coordinates of `X` (the state is the adjoint state, by the faithfulness of the reading).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteUnit WordSiteIdx sgn)

/-! ### Operator coordinates of the adjoint -/

section AdjCoords

variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2}

/-- The operator whose coordinates are the indicator of a site coordinate `z`. -/
def unitOpOf {U : List (Fin np)} (z : WordSiteIdx (pieceSites spin parity) U) :
    Matrix (WordIdx spin U) (WordIdx spin U) ℂ :=
  Matrix.of fun r c => if r = spinorDensity.rowOf z ∧ c = spinorDensity.colOf z then
    sgn ℂ (spinorDensity.signExp z) else 0

/-- The coordinates of the operator of `z` are the indicator of `z`. -/
theorem opCoordsOf_unitOpOf {U : List (Fin np)} (z y : WordSiteIdx (pieceSites spin parity) U) :
    VerificationData.opCoordsOf parity U (unitOpOf z) y () = if y = z then 1 else 0 := by
  simp only [VerificationData.opCoordsOf, unitOpOf, Matrix.of_apply]
  by_cases h : y = z
  · subst h
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, VerificationData.sgn_mul_self_C]
  · have h' : ¬ (spinorDensity.rowOf y = spinorDensity.rowOf z ∧ spinorDensity.colOf y = spinorDensity.colOf z) := by
      intro hrc
      apply h
      have := congrArg (siteIdxEquiv (spin := spin) (parity := parity) U).symm
        (Prod.ext hrc.1 hrc.2 : (siteIdxEquiv (spin := spin) (parity := parity) U) y =
          (siteIdxEquiv (spin := spin) (parity := parity) U) z)
      simpa using this
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

/-- **The pairing with the coordinates of the identity is the trace.** -/
theorem sum_opCoordsOf_one_mul {U : List (Fin np)} (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    ∑ y, VerificationData.opCoordsOf parity U (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) y () *
        VerificationData.opCoordsOf parity U X y () = Matrix.trace X := by
  rw [← (siteIdxEquiv (spin := spin) (parity := parity) U).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · change VerificationData.opCoordsOf parity U 1 (siteIdx r r) () *
      VerificationData.opCoordsOf parity U X (siteIdx r r) () = X r r
    simp only [VerificationData.opCoordsOf, Matrix.of_apply]
    rw [rowOf_siteIdx, colOf_siteIdx, signExp_siteIdx_diag, Matrix.one_apply_eq]
    simp [sgn]
  · intro c _ hc
    change VerificationData.opCoordsOf parity U 1 (siteIdx r c) () *
      VerificationData.opCoordsOf parity U X (siteIdx r c) () = 0
    simp only [VerificationData.opCoordsOf, Matrix.of_apply]
    rw [rowOf_siteIdx, colOf_siteIdx, Matrix.one_apply_ne (Ne.symm hc)]
    simp
  · simp

/-- **The column of the left multiplication at a site coordinate**: the column `z` of the word product after the
coordinates of `X` beside the identity is the coordinates of `X` after the operator of `z`. -/
theorem wordMulMat_siteKron_one_apply {U : List (Fin np)} (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ)
    (v z : WordSiteIdx (pieceSites spin parity) U) :
    (VerificationData.wordMulMat (𝕜 := ℂ) (spin := spin) (parity := parity) U *
        siteKron (VerificationData.opCoordsOf parity U X) (1 : SiteMatrix ℂ (pieceSites spin parity) U U)) v z =
      VerificationData.opCoordsOf parity U (X * unitOpOf z) v () := by
  rw [← VerificationData.opCoordsOf_mul U X (unitOpOf z), Matrix.mul_apply, Matrix.mul_apply,
    ← (Overlap.siteAppendEquiv (pieceSites spin parity) U U).symm.sum_comp,
    ← (Overlap.siteAppendEquiv (pieceSites spin parity) U U).symm.sum_comp]
  refine Finset.sum_congr rfl fun wq _ => ?_
  obtain ⟨w, q⟩ := wq
  simp only [siteKron, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
  congr 2
  rw [opCoordsOf_unitOpOf]
  simp only [Matrix.one_apply]
  rfl

/-- **The coordinates of the adjoint state**: the adjoint of the left multiplication by the coordinates of `X`, on the
coordinates of the identity, is the coordinates of `Xᴴ`. -/
theorem opCoordsOf_conjTranspose (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    siteAdj (starRingEnd ℂ) (VerificationData.wordMulMat (spin := spin) (parity := parity) U *
        siteKron (VerificationData.opCoordsOf parity U X) (1 : SiteMatrix ℂ (pieceSites spin parity) U U)) *
        VerificationData.opCoordsOf parity U (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) =
      VerificationData.opCoordsOf parity U Xᴴ := by
  ext (z : WordSiteIdx (pieceSites spin parity) U) u
  have hD : ∀ v, starRingEnd ℂ (VerificationData.opCoordsOf parity U
      (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) v ()) =
      VerificationData.opCoordsOf parity U (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) v () := by
    intro v
    simp only [VerificationData.opCoordsOf, Matrix.of_apply, map_mul, VerificationData.sgn_conj, Matrix.one_apply]
    split_ifs <;> simp
  have htr : Matrix.trace (X * unitOpOf z) =
      sgn ℂ (spinorDensity.signExp z) * X (spinorDensity.colOf z) (spinorDensity.rowOf z) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitOpOf, Matrix.of_apply]
    rw [Fintype.sum_eq_single (spinorDensity.colOf z)]
    · rw [Fintype.sum_eq_single (spinorDensity.rowOf z)]
      · simp [mul_comm]
      · intro c hc; simp [hc]
    · intro r hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr]
  calc (siteAdj (starRingEnd ℂ) (VerificationData.wordMulMat (𝕜 := ℂ) (spin := spin) (parity := parity) U *
          siteKron (VerificationData.opCoordsOf parity U X) (1 : SiteMatrix ℂ (pieceSites spin parity) U U)) *
          VerificationData.opCoordsOf parity U (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ)) z u
      = ∑ v, starRingEnd ℂ (VerificationData.opCoordsOf parity U (X * unitOpOf z) v ()) *
          VerificationData.opCoordsOf parity U (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) v () := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply]
        rw [wordMulMat_siteKron_one_apply]
    _ = starRingEnd ℂ (Matrix.trace (X * unitOpOf z)) := by
        rw [← sum_opCoordsOf_one_mul (parity := parity), map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_mul, hD, mul_comm]
    _ = VerificationData.opCoordsOf parity U Xᴴ z u := by
        rw [htr, map_mul, VerificationData.sgn_conj]
        simp only [VerificationData.opCoordsOf, Matrix.of_apply, Matrix.conjTranspose_apply]
        rfl

/-- The coordinates of the identity are the indicator of the diagonal coordinates. -/
theorem opCoordsOf_one_apply {U : List (Fin np)} (y : WordSiteIdx (pieceSites spin parity) U) :
    VerificationData.opCoordsOf parity U (1 : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) y () =
      if spinorDensity.rowOf y = spinorDensity.colOf y then 1 else 0 := by
  simp only [VerificationData.opCoordsOf, Matrix.of_apply]
  by_cases h : spinorDensity.rowOf y = spinorDensity.colOf y
  · have hy : y = siteIdx (spinorDensity.rowOf y) (spinorDensity.rowOf y) := by
      conv_lhs => rw [← siteIdx_rowOf_colOf (parity := parity) y, ← h]
    rw [ite_eq_left h, h, Matrix.one_apply_eq, mul_one, hy, signExp_siteIdx_diag]
    simp [sgn]
  · rw [ite_eq_right h, Matrix.one_apply_ne h, mul_zero]

end AdjCoords

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### The left multiplication in the nested algebra -/

/-- **The left multiplication by a state in the nested algebra is its bend on the first leg**:
`ν_T (n ⊗ 1_{T T^v}) = bend(n) ⊗ 1_{T^v}`. -/
theorem heq_nest_state (T : List (Fin R.letters)) {n : R.OMap [] (T ++ R.revDual T)} (hn : R.OBimod laws n) :
    HEq (ocomp laws (ocast R (u' := (T ++ R.revDual T) ++ (T ++ R.revDual T)) (v' := T ++ R.revDual T) (by simp)
          (by simp) (otensor laws (oid laws T) (otensor laws (capWord laws T) (oid laws (R.revDual T)))))
        (ocast R (List.nil_append _) rfl (otensor laws n (oid laws (T ++ R.revDual T)))))
      (otensor laws (bendMap laws T n) (oid laws (R.revDual T))) := by
  have hf : R.OBimod laws (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))) :=
    obimod_ocast _ _ (obimod_otensor hn (obimod_oid laws _))
  refine HEq.trans ?_ (heq_of_eq (otensor_ocomp_oid (otensor laws (oid laws T) (capWord laws T))
    (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))) hf (R.revDual T))).symm
  refine heq_ocomp (by simp) (by simp) (by simp) ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm) ?_
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws T (R.revDual T))).symm).trans ?_
  refine (heq_otensor_assoc _ _ _).symm.trans ?_
  exact heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- The cut by a central element passes the unbending. -/
theorem unbendMap_ocut_of {z : R.Reg → L.K} (hz : R.IsCentral z) (T : List (Fin R.letters)) (f : R.OMap T T) :
    unbendMap laws T (ocut R z f) = ocut R z (unbendMap laws T f) := by
  unfold unbendMap
  rw [otensor_ocut_left laws hz, ocut_ocomp]

/-- **Unbending is injective on bimodule endomorphisms** (the snake of the word). -/
theorem unbendMap_injective (snake : R.Snake) (T : List (Fin R.letters)) {X Y : R.OMap T T} (hX : R.OBimod laws X)
    (hY : R.OBimod laws Y) (h : unbendMap laws T X = unbendMap laws T Y) : X = Y := by
  have hx := bend_unbendMap laws snake T X hX
  have hy := bend_unbendMap laws snake T Y hY
  rw [h] at hx
  exact eq_of_heq ((heq_ocast _ _ _).symm.trans ((heq_of_eq (hx.symm.trans hy)).trans (heq_ocast _ _ _)))

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-! ### The adjoint state -/

variable (W) in
/-- **The left multiplication by a state** of a word of whole types: `L_x = m_U (x ⊗ π_U)`. -/
def stateLeft (U : List W.T) (x : R.OMap [] (W.wword U)) : R.OMap (W.wword U) (W.wword U) :=
  ocomp laws (W.mulWord U) (ocast R (List.nil_append _) rfl (otensor laws x (W.projWord U)))

variable (W) in
/-- **The adjoint state** of a state of a word of whole types: `x♯ = L_x^† u_U`, the adjoint of the left
multiplication by the state, on the unit. -/
def stateAdj (U : List W.T) (x : R.OMap [] (W.wword U)) : R.OMap [] (W.wword U) :=
  ocomp laws (oadj laws (W.stateLeft U x)) (W.unitWord U)

/-! ### The unit of a word as a diagram -/

section Diagram

variable {G : W.Gens}

/-- **The unit of the whole algebra of a word**, as a diagram: the units of its letters side by side. -/
def Diag.unitWord : ∀ U : List (Fin G.pieces), Diag G [] U
  | [] => .id []
  | a :: U => .tensor (.unit a) (Diag.unitWord U)

/-- **The uncut reading of the unit diagram is the unit of the word.** -/
theorem heq_phys_unitWord : ∀ U : List (Fin G.pieces),
    HEq ((Diag.unitWord U).phys R.unit) (W.unitWord (U.map G.ty))
  | [] => by
    simp only [Diag.unitWord, Diag.phys]
    rw [ocut_unit laws]
    exact HEq.rfl
  | a :: U => by
    simp only [Diag.unitWord, Diag.phys]
    rw [ocut_unit laws]
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    exact heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)
      (heq_phys_unitWord U)

/-- **The unit diagram reads as the coordinates of the identity.** -/
theorem Diag.omega_unitWord : ∀ U : List (Fin G.pieces),
    (Diag.unitWord (G := G) U).omega =
      VerificationData.opCoordsOf G.parity U (1 : Matrix (WordIdx G.spin U) (WordIdx G.spin U) ℂ)
  | [] => by
    ext y u
    rw [opCoordsOf_one_apply]
    rfl
  | a :: U => by
    ext ⟨y₁, y⟩ u
    change siteUnit (S := pieceSites G.spin G.parity) a (y₁, ()) () * (Diag.unitWord (G := G) U).omega y () = _
    rw [Diag.omega_unitWord U, opCoordsOf_one_apply, opCoordsOf_one_apply]
    simp only [siteUnit, Matrix.of_apply]
    change (if y₁.1 = y₁.2 then (1 : ℂ) else 0) * (if spinorDensity.rowOf y = spinorDensity.colOf y then 1 else 0) =
      if ((y₁.1, spinorDensity.rowOf y) : WordIdx G.spin (a :: U)) = (y₁.2, spinorDensity.colOf y) then 1 else 0
    by_cases h₁ : y₁.1 = y₁.2 <;> by_cases h₂ : spinorDensity.rowOf y = spinorDensity.colOf y <;> simp [h₁, h₂]

end Diagram

/-! ### The adjoint state at an atom -/

section Reading

variable {p : ℕ} {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} (hW : W.Laws)
include hW

/-- **The left multiplication by a state at an atom** is the word product diagram cut by the atom after the state
beside the identity diagram. -/
theorem stateLeft_at {e : W.Atom} (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) :
    W.stateLeft (U.map ty) x =
      ocomp laws ((Diag.wordMul (G := readingGens ty sp par) U).phys e.1)
        (ocast R (List.nil_append _) (W.wword_map_append_ty ty U U).symm
          (otensor laws x ((Diag.id (G := readingGens ty sp par) U).phys e.1))) := by
  have hm' : R.OBimod laws ((Diag.wordMul (G := readingGens ty sp par) U).phys R.unit) :=
    obimod_phys hW readingGens_laws (R.isCentral_unit laws) _
  have e1 : otensor laws x ((Diag.id (G := readingGens ty sp par) U).phys e.1) =
      ocut R e.1 (otensor laws x (W.projWord (U.map ty))) :=
    otensor_ocut_right laws e.2.1.1 (passes_trivial _) x _ hx.1.1.2.1
  have e2 : otensor laws x (W.projWord (U.map ty)) = ocut R e.1 (otensor laws x (W.projWord (U.map ty))) := by
    rw [← otensor_ocut_left laws e.2.1.1, show ocut R e.1 x = x from hx.2]
  have key : W.stateLeft (U.map ty) x = ocomp laws ((Diag.wordMul (G := readingGens ty sp par) U).phys R.unit)
      (ocast R (List.nil_append _) (W.wword_map_append_ty ty U U).symm
        (otensor laws x (W.projWord (U.map ty)))) :=
    eq_of_heq (heq_ocomp rfl (W.wword_map_append_ty ty U U).symm rfl
      (heq_phys_wordMul (G := readingGens ty sp par) hW U).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))
  rw [key]
  conv_lhs => rw [e2, ← ocut_ocast, ocomp_ocut_right laws e.2.1.1 _ _ hm'.1 hm'.2.1]
  rw [e1, phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 (Diag.wordMul U), ← ocut_ocast, ← ocut_ocomp,
    ocomp_ocut_right laws e.2.1.1 _ _ hm'.1 hm'.2.1, ocut_ocut laws, e.2.2.2.1]

/-- The state beside the identity diagram at an atom is neutral at the atom. -/
theorem neutralAt_state_id {e : W.Atom} (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := U.map ty) (U' := (U ++ U).map ty)
      (ocast R (List.nil_append _) (W.wword_map_append_ty ty U U).symm
        (otensor laws x ((Diag.id (G := readingGens ty sp par) U).phys e.1))) := by
  have hi := neutralAt_phys (sp := sp) (par := par) hW (e := e) (Diag.id (G := readingGens ty sp par) U)
  refine ⟨neutralMap_of_heq (List.nil_append _) (List.map_append ..).symm
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (neutralMap_otensor hW hx.1 hi.1), ?_⟩
  rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, show ocut R e.1 x = x from hx.2]

/-- **The left multiplication by a state at an atom is neutral at the atom.** -/
theorem neutralAt_stateLeft {e : W.Atom} (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) : W.NeutralAt e (W.stateLeft (U.map ty) x) := by
  have hd := neutralAt_phys (sp := fun _ => 0) (par := fun _ _ => 0) hW (e := e)
    (Diag.wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) U)
  have hT := neutralAt_state_id (sp := fun _ => 0) (par := fun _ _ => 0) hW U hx
  rw [stateLeft_at (sp := fun _ => 0) (par := fun _ _ => 0) hW U hx]
  exact ⟨neutralMap_ocomp hW hT.1 hd.1, by rw [ocut_ocomp, hd.2]⟩

/-- The adjoint of the left multiplication by a state at an atom is cut by the atom. -/
theorem ocut_oadj_stateLeft {e : W.Atom} (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) :
    ocut R e.1 (oadj laws (W.stateLeft (U.map ty) x)) = oadj laws (W.stateLeft (U.map ty) x) := by
  have hL := neutralAt_stateLeft hW U hx
  conv_rhs => rw [← hL.2, oadj_ocut laws e.2.1.1 _ hL.1.1.2.1, e.2.2.1]

/-- **The adjoint state at an atom** is the adjoint of the left multiplication after the unit diagram cut by the
atom. -/
theorem stateAdj_at {e : W.Atom} (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) :
    W.stateAdj (U.map ty) x =
      ocomp laws (oadj laws (W.stateLeft (U.map ty) x)) ((Diag.unitWord (G := readingGens ty sp par) U).phys e.1) := by
  have hL := neutralAt_stateLeft hW U hx
  have hLa : R.OBimod laws (oadj laws (W.stateLeft (U.map ty) x)) := obimod_oadj laws hL.1.1
  unfold stateAdj
  rw [phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 (Diag.unitWord U),
    ocomp_ocut_right laws e.2.1.1 _ _ hLa.1 hLa.2.1, ocut_ocomp, ocut_oadj_stateLeft hW U hx]
  exact eq_of_heq (heq_ocomp rfl rfl rfl HEq.rfl (heq_phys_unitWord (G := readingGens ty sp par) U).symm)

/-- **The adjoint state of a state at an atom is a state at the atom.** -/
theorem neutralAt_stateAdj {e : W.Atom} (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) : W.NeutralAt e (U := []) (W.stateAdj (U.map ty) x) := by
  have hL := neutralAt_stateLeft hW U hx
  have hu := neutralAt_phys (sp := fun _ => 0) (par := fun _ _ => 0) hW (e := e)
    (Diag.unitWord (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) U)
  rw [stateAdj_at (sp := fun _ => 0) (par := fun _ _ => 0) hW U hx]
  exact ⟨neutralMap_ocomp hW hu.1 (neutralMap_oadj hW hL.1), by rw [ocut_ocomp, ocut_oadj_stateLeft hW U hx]⟩

/-- **A reading at an atom reads the left multiplication by a state** as the word product after the reading of the
state beside the identity. -/
theorem AtomReading.omega_stateLeft {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    {x : R.OMap [] (W.wword (U.map ty))} (hx : W.NeutralAt e (U := []) x) :
    ρ.omega U U (cplx (W.stateLeft (U.map ty) x)) =
      VerificationData.wordMulMat U * siteKron (ρ.omega [] U (cplx x)) (1 : SiteMatrix ℂ (pieceSites sp par) U U) := by
  have hd := neutralAt_phys (sp := sp) (par := par) hW (e := e) (Diag.wordMul (G := readingGens ty sp par) U)
  have hi := neutralAt_phys (sp := sp) (par := par) hW (e := e) (Diag.id (G := readingGens ty sp par) U)
  have hT := neutralAt_state_id (sp := sp) (par := par) hW U hx
  rw [stateLeft_at (sp := sp) (par := par) hW U hx, hρ.omega_comp _ _ hT hd, AtomReading.omega_phys hW hρ,
    Diag.omega_wordMul_eq]
  congr 1
  have h3 := hρ.omega_tensor (U := []) (V := U) (U' := U) (V' := U) x
    ((Diag.id (G := readingGens ty sp par) U).phys e.1) hx hi
  rw [AtomReading.omega_phys hW hρ] at h3
  exact h3

/-- **A reading at an atom reads the adjoint state** as the adjoint of the reading of the left multiplication, on the
coordinates of the identity. -/
theorem AtomReading.omega_stateAdj {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    {x : R.OMap [] (W.wword (U.map ty))} (hx : W.NeutralAt e (U := []) x) :
    ρ.omega [] U (cplx (W.stateAdj (U.map ty) x)) =
      siteAdj (starRingEnd ℂ) (VerificationData.wordMulMat U *
        siteKron (ρ.omega [] U (cplx x)) (1 : SiteMatrix ℂ (pieceSites sp par) U U)) *
        VerificationData.opCoordsOf par U (1 : Matrix (WordIdx sp U) (WordIdx sp U) ℂ) := by
  have hL := neutralAt_stateLeft hW U hx
  have hLa : W.NeutralAt e (oadj laws (W.stateLeft (U.map ty) x)) :=
    ⟨neutralMap_oadj hW hL.1, ocut_oadj_stateLeft hW U hx⟩
  have hu := neutralAt_phys (sp := sp) (par := par) hW (e := e) (Diag.unitWord (G := readingGens ty sp par) U)
  rw [stateAdj_at (sp := sp) (par := par) hW U hx, hρ.omega_comp _ _ hu hLa, hρ.omega_adj _ hL,
    AtomReading.omega_stateLeft hW hρ U hx, AtomReading.omega_phys hW hρ, Diag.omega_unitWord]

/-- **The operator of the adjoint state of a state at the atom is the adjoint of its operator.** -/
theorem AtomReading.op_stateAdj {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    {x : R.OMap [] (W.wword (U.map ty))} (hx : W.NeutralAt e (U := []) x) :
    ρ.op U (W.stateAdj _ x) = (ρ.op U x)ᴴ := by
  rw [← opOf_opCoordsOf (parity := par) U (ρ.op U x)ᴴ, ← opCoordsOf_conjTranspose, ρ.opCoords_op U x]
  unfold AtomReading.op
  rw [AtomReading.omega_stateAdj hW hρ U hx]

end Reading

/-! ### The action on the adjoint state -/

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- **The chart carries the left multiplication by a state to the action of the state on the first leg**:
`P_U L_x = (act_U x ⊗ 1_{T^v}) P_U`. -/
theorem pathChart_stateLeft (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    ocomp laws (W.pathChart Ch U) (W.stateLeft (U.map Ch.ty) x) =
      ocomp laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base))))) (W.pathChart Ch U) := by
  have hP := obimod_pathChart hW hC U
  have e1 : HEq (ocomp laws (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))
        (ocast R (List.nil_append _) rfl (otensor laws x (W.projWord (U.map Ch.ty)))))
      (ocomp laws (ocast R (List.nil_append _) rfl (otensor laws (ocomp laws (W.pathChart Ch U) x)
        (oid laws (R.nflat base U)))) (W.pathChart Ch U)) := by
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hx hP, pathChart_proj hW hC U]
    refine (heq_state_ocomp _ _ hP.1).symm.trans ?_
    exact heq_ocomp (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl
  apply eq_of_heq
  unfold stateLeft
  rw [ocomp_assoc, pathChart_mul hW hC U, ← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl e1).trans ?_
  rw [ocomp_assoc]
  refine heq_ocomp rfl rfl rfl ?_ HEq.rfl
  exact (heq_nest_state (U.map base) (obimod_ocomp hP hx)).trans ((heq_otensor rfl (by simp) rfl rfl
    (heq_act_bendMap U x).symm HEq.rfl).trans (heq_ocast _ _ _).symm)

end Path

/-! ### The adjoint state acts by the adjoint -/

section Involution

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
  (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)

include hW hC hRd hrb hri snake hlsupp in
/-- **The chart after the adjoint of the left multiplication, at an atom from which the path is live**:
`e P_U L_x^† = e C_U (act_U x ⊗ 1)^† P_U`, with `C_U = P_U P_U^†` the reader corner. -/
theorem ocut_pathChart_oadj_stateLeft (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    ocut R e.1 (ocomp laws (W.pathChart Ch U) (oadj laws (W.stateLeft (U.map Ch.ty) x))) =
      ocut R e.1 (ocomp laws (nestCorner laws rd U) (ocomp laws (oadj laws (ocast R (nflat_map base U)
        (nflat_map base U) (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base))))))
          (W.pathChart Ch U))) := by
  have hP := obimod_pathChart hW hC U
  have hL := neutralAt_stateLeft hW U hx
  have hPL : R.OBimod laws (ocomp laws (W.pathChart Ch U) (oadj laws (W.stateLeft (U.map Ch.ty) x))) :=
    obimod_ocomp hP (obimod_oadj laws hL.1.1)
  have hLπ : ocomp laws (oadj laws (W.stateLeft (U.map Ch.ty) x)) (W.projWord (U.map Ch.ty)) =
      oadj laws (W.stateLeft (U.map Ch.ty) x) := by
    rw [← oadj_projWord hW, ← oadj_ocomp, projWord_ocomp_of_neutral hW hL.1]
  have hadj : ocomp laws (oadj laws (W.stateLeft (U.map Ch.ty) x)) (oadj laws (W.pathChart Ch U)) =
      ocomp laws (oadj laws (W.pathChart Ch U)) (oadj laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base)))))) := by
    rw [← oadj_ocomp, ← oadj_ocomp, pathChart_stateLeft hW hC U hx.1.1]
  have e5 : ocomp laws (ocomp laws (W.pathChart Ch U) (oadj laws (W.stateLeft (U.map Ch.ty) x)))
        (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U)) =
      ocomp laws (nestCorner laws rd U) (ocomp laws (oadj laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base)))))) (W.pathChart Ch U)) := by
    conv_rhs => rw [← pathChart_coisom hW hC hRd hrb snake U, ← ocomp_assoc,
      ocomp_assoc laws (oadj laws (W.pathChart Ch U)), ← hadj,
      ← ocomp_assoc laws (oadj laws (W.stateLeft (U.map Ch.ty) x)), ocomp_assoc laws (W.pathChart Ch U)]
  calc ocut R e.1 (ocomp laws (W.pathChart Ch U) (oadj laws (W.stateLeft (U.map Ch.ty) x)))
      = ocomp laws (ocomp laws (W.pathChart Ch U) (oadj laws (W.stateLeft (U.map Ch.ty) x)))
          (ocut R e.1 (W.projWord (U.map Ch.ty))) := by
        rw [ocomp_ocut_right laws e.2.1.1 _ _ hPL.1 hPL.2.1, ← ocomp_assoc, hLπ]
    _ = ocomp laws (ocomp laws (W.pathChart Ch U) (oadj laws (W.stateLeft (U.map Ch.ty) x)))
          (ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U))) := by
        rw [pathChart_isom hW hC hrb snake hri hlsupp U e k he]
    _ = _ := by rw [ocomp_ocut_right laws e.2.1.1 _ _ hPL.1 hPL.2.1, e5]

include hW hC hRd hrb hri hra snake hlsupp in
/-- **The chart of the adjoint state at an atom from which the path is live** is the unbending of the adjoint of the
action: `e P_U x♯ = e unbend((act_U x)^†)`. -/
theorem ocut_pathChart_stateAdj (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    ocut R e.1 (ocomp laws (W.pathChart Ch U) (W.stateAdj (U.map Ch.ty) x)) =
      ocut R e.1 (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (oadj laws (W.act Ch U x)))) := by
  have hA := obimod_act hW hC U hx.1.1
  have hΘ := obimod_readerWord_of laws hrb U
  have hΘa := oadj_readerWord_of hrb hra U
  have hAΘ : ocomp laws (oadj laws (W.act Ch U x)) (readerWord laws rd U) = oadj laws (W.act Ch U x) := by
    rw [← hΘa, ← oadj_ocomp, readerWord_act hW hC hrb hri snake U hx.1.1]
  have hΘA : ocomp laws (readerWord laws rd U) (oadj laws (W.act Ch U x)) = oadj laws (W.act Ch U x) := by
    rw [← hΘa, ← oadj_ocomp, act_readerWord hW hC hrb hRd hri snake U hx.1.1]
  have eΛ : oadj laws (ocast R (nflat_map base U) (nflat_map base U)
      (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base))))) =
      ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (oadj laws (W.act Ch U x)) (oid laws (R.revDual (U.map base)))) := by
    rw [← ocast_oadj, oadj_otensor laws _ _ hA.2.2 (leftComm_oid laws _), oadj_oid]
  have eU : ocomp laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (oadj laws (W.act Ch U x)) (oid laws (R.revDual (U.map base)))))
        (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (readerWord laws rd U))) =
      ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (oadj laws (W.act Ch U x))) := by
    apply eq_of_heq
    refine (heq_ocomp rfl (nflat_map base U).symm (nflat_map base U).symm (heq_ocast _ _ _)
      (heq_ocast _ _ _)).trans ?_
    unfold unbendMap
    rw [ocomp_assoc, ← otensor_ocomp_oid _ _ _ hΘ, hAΘ]
    exact (heq_ocast _ _ _).symm
  unfold stateAdj
  rw [ocomp_assoc, ocut_ocomp, ocut_pathChart_oadj_stateLeft hW hC hRd hrb hri snake hlsupp U he hx,
    ← ocut_ocomp, ← ocomp_assoc, ← ocomp_assoc, pathChart_unit hW hC hrb U, eΛ, eU,
    nestCorner_unbendMap laws hrb snake U (obimod_oadj laws hA), hAΘ, hΘA]

include hW hC hrb hri snake hreach in
/-- **At an atom from which the path fails, the action of a state at the atom vanishes.** -/
theorem act_eq_zero_of_dead (U : List (Fin p)) {e : W.Atom} (he : W.trm rd e U = none)
    {z : R.OMap [] (W.wword (U.map Ch.ty))} (hz : R.OBimod laws z) (hze : ocut R e.1 z = z) :
    W.act Ch U z = 0 := by
  have hA := obimod_act hW hC U hz
  have hcut : W.act Ch U z = ocut R e.1 (W.act Ch U z) := by
    rw [← act_ocut hW hC U e.2.1.1 z, hze]
  have h0 : unbendMap laws (U.map base) (ocut R e.1 (W.act Ch U z)) = unbendMap laws (U.map base) 0 := by
    have h1 : ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (W.act Ch U z)) =
        ocomp laws (W.pathChart Ch U) z := unbendMap_act hW hC snake U hz
    have h2 : ocut R e.1 (ocomp laws (W.pathChart Ch U) z) = 0 := by
      rw [ocut_ocomp, pathChart_dead hW hC hrb snake hri hreach U e he, ocomp_zero_left]
    rw [← h1, ocut_ocast, ← unbendMap_ocut_of e.2.1.1] at h2
    have h3 : unbendMap laws (U.map base) (ocut R e.1 (W.act Ch U z)) = 0 :=
      eq_of_heq ((heq_ocast _ _ _).symm.trans (heq_of_eq h2))
    rw [h3]
    unfold unbendMap
    rw [otensor_zero_left, ocomp_zero_left]
  rw [hcut, unbendMap_injective snake (U.map base) (obimod_ocut e.2.1.1 hA) (obimod_zero) h0]

include hW hC hRd hrb hri hra snake hlsupp hreach in
/-- **The adjoint state acts by the adjoint of the action** (Lemma 15.24, the bent involution through the unitary
chart): `act_U x♯ = (act_U x)^†` for a state at an atom. -/
theorem act_stateAdj (U : List (Fin p)) {e : W.Atom} {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x) :
    W.act Ch U (W.stateAdj (U.map Ch.ty) x) = oadj laws (W.act Ch U x) := by
  have hy := neutralAt_stateAdj hW U hx
  have hA := obimod_act hW hC U hx.1.1
  have hB := obimod_act hW hC U hy.1.1
  have hxcut : W.act Ch U x = ocut R e.1 (W.act Ch U x) := by
    rw [← act_ocut hW hC U e.2.1.1 x, show ocut R e.1 x = x from hx.2]
  have hycut : W.act Ch U (W.stateAdj (U.map Ch.ty) x) = ocut R e.1 (W.act Ch U (W.stateAdj (U.map Ch.ty) x)) := by
    rw [← act_ocut hW hC U e.2.1.1 _, show ocut R e.1 (W.stateAdj (U.map Ch.ty) x) = W.stateAdj (U.map Ch.ty) x
      from hy.2]
  have hAcut : oadj laws (W.act Ch U x) = ocut R e.1 (oadj laws (W.act Ch U x)) := by
    conv_lhs => rw [hxcut, oadj_ocut laws e.2.1.1 _ hA.2.1, e.2.2.1]
  cases h : W.trm rd e U with
  | none =>
    rw [act_eq_zero_of_dead hW hC hrb hri snake hreach U h hy.1.1 hy.2,
      act_eq_zero_of_dead hW hC hrb hri snake hreach U h hx.1.1 hx.2, oadj_zero]
  | some k =>
    have hP := ocut_pathChart_stateAdj hW hC hRd hrb hri hra snake hlsupp U h hx
    rw [← unbendMap_act hW hC snake U hy.1.1, ocut_ocast, ocut_ocast, ← unbendMap_ocut_of e.2.1.1,
      ← unbendMap_ocut_of e.2.1.1] at hP
    have hU : unbendMap laws (U.map base) (ocut R e.1 (W.act Ch U (W.stateAdj (U.map Ch.ty) x))) =
        unbendMap laws (U.map base) (ocut R e.1 (oadj laws (W.act Ch U x))) :=
      eq_of_heq ((heq_ocast _ _ _).symm.trans ((heq_of_eq hP).trans (heq_ocast _ _ _)))
    rw [hycut, hAcut]
    exact unbendMap_injective snake (U.map base) (obimod_ocut e.2.1.1 hB)
      (obimod_ocut e.2.1.1 (obimod_oadj laws hA)) hU

include hW hC hRd hrb hri hra snake hlsupp hreach in
/-- **The state read with the conjugate-transposed operator acts by the adjoint** (Section 15): at an atom, for
states `x`, `y` at the atom read as the coordinates of `X` and of `Xᴴ`, `act_U y = (act_U x)^†`. -/
theorem act_adj {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e}
    (hρ : ρ.Laws) (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}
    (X : Matrix (WordIdx sp U) (WordIdx sp U) ℂ) (hx : W.NeutralAt e (U := []) x)
    (hy : W.NeutralAt e (U := []) y) (hxX : ρ.omega [] U (cplx x) = VerificationData.opCoordsOf par U X)
    (hyX : ρ.omega [] U (cplx y) = VerificationData.opCoordsOf par U X.conjTranspose) :
    W.act Ch U y = oadj laws (W.act Ch U x) := by
  have hop : ρ.op U y = ρ.op U (W.stateAdj _ x) := by
    rw [AtomReading.op_stateAdj hW hρ U hx]
    unfold AtomReading.op
    rw [hyX, hxX, opOf_opCoordsOf, opOf_opCoordsOf]
  rw [AtomReading.op_injective hρ U hy (neutralAt_stateAdj hW U hx) hop]
  exact act_stateAdj hW hC hRd hrb hri hra snake hlsupp hreach U hx

end Involution

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
