module

public import SymPlGH.Evaluation.Odd.Record.WindowFusedAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingMul
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCounit
public import SymPlGH.Evaluation.Odd.Record.GapLaw
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestSameBridge
public import SymPlGH.Evaluation.Odd.Record.DensityKron

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window readings of the whole lifts at the atoms below the root

Lemma 15.17 (on each simple component the verification category carries the graded fibre
functor of Theorem 13.32), Lemma 15.23 (the reduced operator closes the outside by the partial
traces), Lemma 15.17 (the reader resolution), in the reading of the whole neutral letters with
transport along the selected word.

* `VerShared.siteKron_adj_stateDiag_mul_opCoords`, `VerShared.siteAdj_kron_stateDiag_mul_opCoords`: the
  adjoint units of the left and right words read the graded partial traces in operator coordinates.
* `WholeLifts.omega_ocut_unitWord`: a reading at an atom reads the unit of a word as the diagonal indicator.
* `WholeLifts.omega_closeOutP`: the closure of the outside reads as the partial traces over the outside words.
* `WholeLifts.omega_atomPair`, `WholeLifts.omega_idxParity`: the pairing reads as the Hilbert–Schmidt product, and the
  reading of a state is even.
* `WholeLifts.trace_act_orth_fused`: the actions at different atoms, or on different words over the same letters, are
  orthogonal.
* `WholeLifts.windowReadingFused`: the window readings at the atoms below `h`, from the readings `ρ` of the atoms.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteAppendEquiv WordSiteIdx sgn siteUnit parityOp)
open RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The adjoint unit of the left word reads the graded partial trace over the left word** in operator coordinates:
`(u_A^* ⊗ 1_C) Z = lptr_A Z`. -/
theorem siteKron_adj_stateDiag_mul_opCoords (A C : List (Fin V.pieces))
    (Z : Matrix (WordIdx V.spin (A ++ C)) (WordIdx V.spin (A ++ C)) ℂ) :
    siteKron (siteAdj (starRingEnd ℂ) (V.stateDiag A)) (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) C C) *
        opCoords (A ++ C) Z = opCoords C (V.lptr A C Z) := by
  ext y u
  rw [Matrix.mul_apply, ← (siteAppendEquiv (pieceSites V.spin V.parity) A C).symm.sum_comp,
    Fintype.sum_prod_type]
  have hterm : ∀ (zA : WordSiteIdx (pieceSites V.spin V.parity) A) (zC : WordSiteIdx (pieceSites V.spin V.parity) C),
      siteKron (siteAdj (starRingEnd ℂ) (V.stateDiag A)) (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) C C)
          y ((siteAppendEquiv (pieceSites V.spin V.parity) A C).symm (zA, zC)) *
        opCoords (A ++ C) Z ((siteAppendEquiv (pieceSites V.spin V.parity) A C).symm (zA, zC)) u =
      if zC = y then (if spinorDensity.rowOf zA = spinorDensity.colOf zA then (1 : ℂ) else 0) *
        opCoords (A ++ C) Z ((siteAppendEquiv (pieceSites V.spin V.parity) A C).symm (zA, y)) u else 0 := by
    intro zA zC
    simp only [siteAdj, siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.transpose_apply, Equiv.apply_symm_apply, stateDiag, Matrix.of_apply]
    by_cases h : zC = y
    · subst h
      change (starRingEnd ℂ) (if spinorDensity.rowOf zA = spinorDensity.colOf zA then 1 else 0) *
          (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) C C) zC zC * _ = _
      rw [Matrix.one_apply_eq, mul_one]
      split_ifs with h1 h2 <;> simp_all
    · change (starRingEnd ℂ) (if spinorDensity.rowOf zA = spinorDensity.colOf zA then 1 else 0) *
          (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) C C) y zC * _ = _
      rw [Matrix.one_apply_ne (Ne.symm h), mul_zero, zero_mul]
      simp [h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine (V.sum_stateDiag A _).trans ?_
  simp only [opCoords, lptr, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rowOf_append, colOf_append, signExp_append, rowOf_mkSite, colOf_mkSite, V.signExp_mkSite_diag,
    wordParity_eq_idxParity, zero_add, sgnC_add, mul_assoc]

/-- **The adjoint unit of the right word reads the partial trace over the right word** in operator coordinates:
`(1_A ⊗ u_C^*) Z = rptr_C Z`. -/
theorem siteAdj_kron_stateDiag_mul_opCoords (A C : List (Fin V.pieces))
    (Z : Matrix (WordIdx V.spin (A ++ C)) (WordIdx V.spin (A ++ C)) ℂ) :
    siteAdj (starRingEnd ℂ) ((siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) A A) (V.stateDiag C)).submatrix
        id (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil A).symm) c)) *
      opCoords (A ++ C) Z = opCoords A (V.rptr A C Z) := by
  ext y u
  rw [Matrix.mul_apply, ← (siteAppendEquiv (pieceSites V.spin V.parity) A C).symm.sum_comp,
    Fintype.sum_prod_type]
  have hterm : ∀ (zA : WordSiteIdx (pieceSites V.spin V.parity) A) (zC : WordSiteIdx (pieceSites V.spin V.parity) C),
      siteAdj (starRingEnd ℂ)
          ((siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) A A) (V.stateDiag C)).submatrix id
            (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil A).symm) c))
          y ((siteAppendEquiv (pieceSites V.spin V.parity) A C).symm (zA, zC)) *
        opCoords (A ++ C) Z ((siteAppendEquiv (pieceSites V.spin V.parity) A C).symm (zA, zC)) u =
      if zA = y then (if spinorDensity.rowOf zC = spinorDensity.colOf zC then (1 : ℂ) else 0) *
        opCoords (A ++ C) Z ((siteAppendEquiv (pieceSites V.spin V.parity) A C).symm (y, zC)) u else 0 := by
    intro zA zC
    simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, siteKron,
      Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]
    erw [siteAppendEquiv_nil_castV A y]
    by_cases h : zA = y
    · subst h
      simp only [Matrix.one_apply_eq, one_mul, ite_true, stateDiag, Matrix.of_apply]
      split_ifs <;> simp
    · simp [Matrix.one_apply_ne h, h]
  simp only [hterm]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun x₁ _ => by simp [hb])
    (fun h => absurd (Finset.mem_univ y) h)]
  simp only [ite_true]
  refine (V.sum_stateDiag C _).trans ?_
  simp only [opCoords, rptr, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rowOf_append, colOf_append, signExp_append, rowOf_mkSite, colOf_mkSite, V.signExp_mkSite_diag,
    V.wordParity_mkSite_diag, mul_zero, add_zero, add_zero]

/-- The diagonal indicator of the empty word is the unit. -/
theorem stateDiag_nil : V.stateDiag [] = 1 := by
  ext y u
  simp [stateDiag]

/-- **The diagonal indicator of a word** is the unit of its first site beside the indicator of the rest. -/
theorem siteKron_siteUnit_stateDiag (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    siteKron (siteUnit (S := pieceSites V.spin V.parity) a) (V.stateDiag U) = V.stateDiag (a :: U) := by
  ext ⟨y₁, y⟩ u
  change siteUnit (S := pieceSites V.spin V.parity) a (y₁, ()) () * V.stateDiag U y () =
    V.stateDiag (a :: U) (y₁, y) u
  simp only [Overlap.siteUnit, stateDiag, Matrix.of_apply]
  change (if y₁.1 = y₁.2 then (1 : ℂ) else 0) * (if spinorDensity.rowOf y = spinorDensity.colOf y then 1 else 0) =
    if ((y₁.1, spinorDensity.rowOf y) : WordIdx V.spin (a :: U)) = (y₁.2, spinorDensity.colOf y) then 1 else 0
  by_cases h₁ : y₁.1 = y₁.2 <;> by_cases h₂ : spinorDensity.rowOf y = spinorDensity.colOf y <;> simp [h₁, h₂]

end VerShared

open VerShared (opCoords idxParity)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### Cuts by an atom -/

/-- A neutral map cut by an atom is neutral at the atom. -/
theorem neutralAt_ocut_atom (hW : W.Laws) (e : W.Atom) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) : W.NeutralAt e (ocut R e.1 f) :=
  ⟨neutralMap_ocut hW e.2.1 hf, (ocut_ocut laws e.1 e.1 f).trans (congrArg (fun z => ocut R z f) e.2.2.2.1)⟩

/-- **The cut by an atom of a tensor product cuts both factors**, the first a bimodule map absorbing the range
projection of its source. -/
theorem otensor_ocut_ocut_atom (hW : W.Laws) (e : W.Atom) {U : List W.T} {X u' v' : List (Fin R.letters)}
    {f : R.OMap (W.wword U) X} (hf : R.OBimod laws f) (hfπ : ocomp laws f (W.projWord U) = f) (g : R.OMap u' v')
    (hg : R.LeftLinear g) :
    otensor laws (ocut R e.1 f) (ocut R e.1 g) = ocut R e.1 (otensor laws f g) := by
  rw [otensor_ocut_right_of_proj hW e.2.1 (obimod_ocut e.2.1.1 hf)
      ((ocut_ocomp laws e.1 f (W.projWord U)).symm.trans (congrArg (ocut R e.1) hfπ)) g hg,
    otensor_ocut_left laws e.2.1.1, ocut_ocut laws, e.2.2.2.1]

/-- A bimodule map after a map cut by an atom absorbs the cut by the atom. -/
theorem ocomp_ocut_of_cut (e : W.Atom) {u v w : List (Fin R.letters)} {g : R.OMap v w} (hg : R.OBimod laws g)
    {f : R.OMap u v} (hf : ocut R e.1 f = f) : ocomp laws (ocut R e.1 g) f = ocomp laws g f :=
  (ocut_ocomp laws e.1 g f).symm.trans ((ocomp_ocut_right laws e.2.1.1 g f hg.1 hg.2.1).symm.trans
    (congrArg (ocomp laws g) hf))

/-- **The reading of a map recast along an equality of its source words** is the reading with recast columns. -/
theorem AtomReading.omega_ocast_src {p : ℕ} {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}
    {e : W.Atom} (ρ : W.AtomReading ty sp par e) {U U' V : List (Fin p)} (hU : U = U')
    (h : W.wword (U.map ty) = W.wword (U'.map ty)) (f : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))) :
    ρ.omega U' V (cplx (ocast R h rfl f)) =
      (ρ.omega U V (cplx f)).submatrix id (fun c => cast (congrArg (WordSiteIdx (pieceSites sp par)) hU.symm) c) := by
  subst hU
  rfl

/-! ### The readings of the units and of the closure of the outside -/

section Closure

variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **A reading at an atom reads the unit of a word as the diagonal indicator.** -/
theorem omega_ocut_unitWord (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e}
    (hρ : ρ.Laws) : ∀ U : List (Fin V.pieces),
    ρ.omega [] U (cplx (ocut R e.1 (W.unitWord (U.map Ch.ty)))) = V.stateDiag U
  | [] => (hρ.omega_id []).trans V.stateDiag_nil.symm
  | a :: U => by
    have hF0 : R.OBimod laws (ocast R (u' := W.wword ([] : List W.T)) rfl (W.wword_map_single Ch.ty a).symm
        (W.unit (Ch.ty a))) := obimod_ocast _ _ (hW.obimod_unit _)
    have hu : W.NeutralAt e (U := []) (U' := [Ch.ty a]) (ocut R e.1 (ocast R (u' := W.wword ([] : List W.T)) rfl
        (W.wword_map_single Ch.ty a).symm (W.unit (Ch.ty a)))) :=
      neutralAt_phys (ty := Ch.ty) (sp := V.spin) (par := V.parity) hW (e := e)
        (Diag.unit (G := readingGens Ch.ty V.spin V.parity) a)
    have hU : W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord (U.map Ch.ty))) :=
      neutralAt_ocut_atom hW e (neutralMap_unitWord hW _)
    have H : W.unitWord ((a :: U).map Ch.ty) = ocast R (W.wword_map_append_ty Ch.ty [] []).symm
        (W.wword_map_append_ty Ch.ty [a] U).symm (otensor laws (ocast R (u' := W.wword ([] : List W.T)) rfl
          (W.wword_map_single Ch.ty a).symm (W.unit (Ch.ty a))) (W.unitWord (U.map Ch.ty))) :=
      eq_of_heq ((W.heq_unitWord_cons (Ch.ty a) (U.map Ch.ty)).trans ((heq_otensor rfl
        (W.wword_map_single Ch.ty a).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl).trans (heq_ocast _ _ _).symm))
    have e1 : ocut R e.1 (W.unitWord ((a :: U).map Ch.ty)) = ocast R (W.wword_map_append_ty Ch.ty [] []).symm
        (W.wword_map_append_ty Ch.ty [a] U).symm (otensor laws (ocut R e.1 (ocast R (u' := W.wword ([] : List W.T))
          rfl (W.wword_map_single Ch.ty a).symm (W.unit (Ch.ty a)))) (ocut R e.1 (W.unitWord (U.map Ch.ty)))) :=
      (congrArg (ocut R e.1) H).trans ((ocut_ocast _ _ e.1 _).trans (congrArg (ocast R _ _)
        (otensor_ocut_ocut_atom hW e hF0 (ocomp_oid_right laws _) _ (obimod_unitWord hW _).1).symm))
    exact (congrArg (fun F => ρ.omega [] (a :: U) (cplx F)) e1).trans
      ((hρ.omega_tensor (U := []) (V := [a]) (U' := []) (V' := U) _ _ hu hU).trans
        ((congrArg₂ siteKron (hρ.omega_unit a) (omega_ocut_unitWord hW hρ U)).trans
          (V.siteKron_siteUnit_stateDiag a U)))

/-- **A reading at an atom reads the closure of the left word** as the adjoint indicator of the left word beside the
identity. -/
theorem omega_ocut_closeLmap (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    (A C : List (Fin V.pieces)) :
    ρ.omega (A ++ C) C (cplx (ocut R e.1 (W.closeLmap Ch.ty A C))) =
      siteKron (siteAdj (starRingEnd ℂ) (V.stateDiag A)) (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) C C) := by
  have hu := neutralMap_unitWord hW (A.map Ch.ty)
  have hF : W.NeutralAt e (U' := []) (ocut R e.1 (oadj laws (W.unitWord (A.map Ch.ty)))) :=
    neutralAt_ocut_atom hW e (neutralMap_oadj hW hu)
  have hG : W.NeutralAt e (ocut R e.1 (W.projWord (C.map Ch.ty))) := neutralAt_ocut_atom hW e (neutralMap_projWord hW _)
  have e1 : ocut R e.1 (W.closeLmap Ch.ty A C) = ocast R (W.wword_map_append_ty Ch.ty A C).symm
      (W.wword_map_append_ty Ch.ty [] C).symm (otensor laws (ocut R e.1 (oadj laws (W.unitWord (A.map Ch.ty))))
        (ocut R e.1 (W.projWord (C.map Ch.ty)))) :=
    (ocut_ocast _ _ e.1 _).trans (congrArg (ocast R _ _) (otensor_ocut_ocut_atom hW e
      (obimod_oadj laws (obimod_unitWord hW _)) (ocomp_projWord_of_neutral hW (neutralMap_oadj hW hu)) _
      (obimod_projWord hW _).1).symm)
  have e2 : ρ.omega A [] (cplx (ocut R e.1 (oadj laws (W.unitWord (A.map Ch.ty))))) =
      siteAdj (starRingEnd ℂ) (V.stateDiag A) := by
    have h := oadj_ocut laws e.2.1.1 (W.unitWord (A.map Ch.ty)) (obimod_unitWord hW _).2.1
    rw [e.2.2.1] at h
    exact (congrArg (fun F => ρ.omega A [] (cplx F)) h.symm).trans
      ((hρ.omega_adj (U := []) (V := A) _ (neutralAt_ocut_atom hW e hu)).trans
        (congrArg (siteAdj (starRingEnd ℂ)) (omega_ocut_unitWord hW hρ A)))
  exact (congrArg (fun F => ρ.omega (A ++ C) C (cplx F)) e1).trans
    ((hρ.omega_tensor (U := A) (V := []) (U' := C) (V' := C) _ _ hF hG).trans
      (congrArg₂ siteKron e2 (hρ.omega_id C)))

/-- **A reading at an atom reads the unit of the right word beside the identity** as the identity beside the
indicator of the right word, its columns recast to the left word. -/
theorem omega_ocut_rightInsW (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    (A C : List (Fin V.pieces)) :
    ρ.omega A (A ++ C) (cplx (ocut R e.1 (W.rightInsW Ch.ty A C))) =
      (siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) A A) (V.stateDiag C)).submatrix id
        (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil A).symm) c) := by
  have hF : W.NeutralAt e (ocut R e.1 (W.projWord (A.map Ch.ty))) := neutralAt_ocut_atom hW e (neutralMap_projWord hW _)
  have hG : W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord (C.map Ch.ty))) :=
    neutralAt_ocut_atom hW e (neutralMap_unitWord hW _)
  have hP : W.wword ((A ++ []).map Ch.ty) = W.wword (A.map Ch.ty) := by rw [List.append_nil]
  have e1 : ocut R e.1 (W.rightInsW Ch.ty A C) = ocast R hP rfl (ocast R (W.wword_map_append_ty Ch.ty A []).symm
      (W.wword_map_append_ty Ch.ty A C).symm (otensor laws (ocut R e.1 (W.projWord (A.map Ch.ty)))
        (ocut R e.1 (W.unitWord (C.map Ch.ty))))) :=
    (ocut_ocast _ _ e.1 _).trans (eq_of_heq ((heq_ocast _ _ _).trans ((heq_of_eq (otensor_ocut_ocut_atom hW e
      (obimod_projWord hW _) (projWord_idem hW _) _ (obimod_unitWord hW _).1).symm).trans
        ((heq_ocast _ _ _).trans (heq_ocast _ _ _)).symm)))
  exact (congrArg (fun F => ρ.omega A (A ++ C) (cplx F)) e1).trans
    ((AtomReading.omega_ocast_src ρ (List.append_nil A) hP _).trans
      (congrArg (fun Z => Matrix.submatrix Z id
          (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil A).symm) c))
        ((hρ.omega_tensor (U := A) (V := A) (U' := []) (V' := C) _ _ hF hG).trans
          (congrArg₂ siteKron (hρ.omega_id A) (omega_ocut_unitWord hW hρ C)))))

/-- **A reading at an atom reads the closure of the right word** as the adjoint of the reading of the unit of the
right word. -/
theorem omega_ocut_oadj_rightInsW (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e}
    (hρ : ρ.Laws) (A C : List (Fin V.pieces)) :
    ρ.omega (A ++ C) A (cplx (ocut R e.1 (oadj laws (W.rightInsW Ch.ty A C)))) =
      siteAdj (starRingEnd ℂ) ((siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) A A) (V.stateDiag C)).submatrix
        id (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil A).symm) c)) := by
  have hr := neutralMap_rightInsW hW Ch.ty A C
  have h := oadj_ocut laws e.2.1.1 (W.rightInsW Ch.ty A C) hr.1.2.1
  rw [e.2.2.1] at h
  exact (congrArg (fun F => ρ.omega (A ++ C) A (cplx F)) h.symm).trans
    ((hρ.omega_adj (U := A) (V := A ++ C) _ (neutralAt_ocut_atom hW e hr)).trans
      (congrArg (siteAdj (starRingEnd ℂ)) (omega_ocut_rightInsW hW hρ A C)))

/-- **A reading at an atom reads the closure of the outside of a state as the partial traces over the outside words**
(for Lemma 15.23): `ω(x_M) = lptr_L(rptr_R'(X))` in operator coordinates, `ω(x) = X`. -/
theorem omega_closeOutP (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    (Lw M Rw : List (Fin V.pieces)) {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x) (X : Matrix (WordIdx V.spin (Lw ++ M ++ Rw)) (WordIdx V.spin (Lw ++ M ++ Rw)) ℂ)
    (hX : ρ.omega [] (Lw ++ M ++ Rw) (cplx x) = opCoords (Lw ++ M ++ Rw) X) :
    ρ.omega [] M (cplx (W.closeOutP Ch.ty Lw M Rw x)) = opCoords M (V.lptr Lw M (V.rptr (Lw ++ M) Rw X)) := by
  have hr := neutralMap_rightInsW hW Ch.ty (Lw ++ M) Rw
  have hl := neutralMap_closeLmap hW Ch.ty Lw M
  have hR' := neutralAt_ocut_atom hW e (neutralMap_oadj hW hr)
  have hL' := neutralAt_ocut_atom hW e hl
  have hy := neutralAt_ocomp_of_neutralMap hW hx hR'.1
  have e1 : W.closeOutP Ch.ty Lw M Rw x = ocomp laws (ocut R e.1 (W.closeLmap Ch.ty Lw M))
      (ocomp laws (ocut R e.1 (oadj laws (W.rightInsW Ch.ty (Lw ++ M) Rw))) x) :=
    (congrArg (ocomp laws (W.closeLmap Ch.ty Lw M))
      (ocomp_ocut_of_cut e (obimod_oadj laws hr.1) hx.2).symm).trans (ocomp_ocut_of_cut e hl.1 hy.2).symm
  have h1 := hρ.omega_comp (U := []) _ _ hy hL'
  have h2 := hρ.omega_comp (U := []) _ _ hx hR'
  calc ρ.omega [] M (cplx (W.closeOutP Ch.ty Lw M Rw x))
      = ρ.omega (Lw ++ M) M (cplx (ocut R e.1 (W.closeLmap Ch.ty Lw M))) *
          (ρ.omega (Lw ++ M ++ Rw) (Lw ++ M) (cplx (ocut R e.1 (oadj laws (W.rightInsW Ch.ty (Lw ++ M) Rw)))) *
            ρ.omega [] (Lw ++ M ++ Rw) (cplx x)) := by
        rw [e1]
        exact h1.trans (congrArg _ h2)
    _ = siteKron (siteAdj (starRingEnd ℂ) (V.stateDiag Lw)) (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) M M) *
          (siteAdj (starRingEnd ℂ) ((siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) (Lw ++ M) (Lw ++ M))
            (V.stateDiag Rw)).submatrix id (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity))
              (List.append_nil (Lw ++ M)).symm) c)) * opCoords (Lw ++ M ++ Rw) X) := by
        rw [omega_ocut_closeLmap hW hρ Lw M, omega_ocut_oadj_rightInsW hW hρ (Lw ++ M) Rw, hX]
    _ = siteKron (siteAdj (starRingEnd ℂ) (V.stateDiag Lw)) (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) M M) *
          opCoords (Lw ++ M) (V.rptr (Lw ++ M) Rw X) := by
        rw [V.siteAdj_kron_stateDiag_mul_opCoords]
    _ = opCoords M (V.lptr Lw M (V.rptr (Lw ++ M) Rw X)) := V.siteKron_adj_stateDiag_mul_opCoords Lw M _

/-- **A reading at an atom reads the pairing of two states as the Hilbert–Schmidt product** of their operators. -/
theorem omega_atomPair (hW : W.Laws) (hsplit : W.Split) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e}
    (hρ : ρ.Laws) {U : List (Fin V.pieces)} {y x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hy : W.NeutralAt e (U := []) y) (hx : W.NeutralAt e (U := []) x)
    {Y X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hY : ρ.omega [] U (cplx y) = opCoords U Y)
    (hX : ρ.omega [] U (cplx x) = opCoords U X) :
    L.complexEmbedding (atomPair e y x) = ∑ s, ∑ s', Star.star (Y s s') * X s s' := by
  obtain ⟨c, hc⟩ := exists_oadj_ocomp_eq_smul hW hsplit Ch.ty e hy hx
  have hid : ρ.omega [] [] (cplx (ocut R e.1 (oid laws []))) = 1 := hρ.omega_id []
  have h1 : ρ.omega [] [] (cplx (ocomp laws (oadj laws y) x)) =
      siteAdj (starRingEnd ℂ) (opCoords U Y) * opCoords U X := by
    calc ρ.omega [] [] (cplx (ocomp laws (oadj laws y) x))
        = ρ.omega U [] (cplx (oadj laws y)) * ρ.omega [] U (cplx x) :=
          hρ.omega_comp (U := []) (V := U) (X := []) x (oadj laws y) hx (LocalCharts.neutralAt_oadj hW hy)
      _ = siteAdj (starRingEnd ℂ) (ρ.omega [] U (cplx y)) * ρ.omega [] U (cplx x) :=
          congrArg (fun Z => Z * ρ.omega [] U (cplx x)) (hρ.omega_adj (U := []) (V := U) y hy)
      _ = siteAdj (starRingEnd ℂ) (opCoords U Y) * opCoords U X := by rw [hY, hX]
  have h2 : ρ.omega [] [] (cplx (ocomp laws (oadj laws y) x)) =
      L.complexEmbedding c • (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) [] []) :=
    (congrArg (fun F => ρ.omega [] [] (cplx F)) hc).trans
      ((congrArg (ρ.omega [] []) (cplx_smul c (ocut R e.1 (oid laws [])))).trans
        ((map_smul (ρ.omega [] []) _ _).trans (congrArg (fun Z => L.complexEmbedding c • Z) hid)))
  have h3 := congrFun (congrFun (h1.symm.trans h2) ()) ()
  rw [V.siteAdj_opCoords_mul] at h3
  rw [atomPair_eq_of_eq_smul e hc]
  simpa using h3.symm

/-- **The reading of a state at an atom is even**: the nonzero entries of its operator join basis tuples of one
parity. -/
theorem omega_idxParity {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    {U : List (Fin V.pieces)} {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hX : ρ.omega [] U (cplx x) = opCoords U X)
    (r c : WordIdx V.spin U) (hrc : X r c ≠ 0) : idxParity r = idxParity c := by
  have hev : SiteEven (ρ.omega [] U (cplx x)) := siteEven_of_comm (hρ.omega_even (U := []) (V := U) x hx)
  rw [hX] at hev
  exact V.heven_of_siteEven_opCoords U X hev r c hrc

/-- The reading of a state at an atom is semilinear for the complex embedding. -/
theorem omega_smul_state {p : ℕ} {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading ty sp par e) (U : List (Fin p)) (a : L.K) (x : R.OMap [] (W.wword (U.map ty))) :
    ρ.omega [] U (cplx (a • x)) = L.complexEmbedding a • ρ.omega [] U (cplx x) :=
  (congrArg (ρ.omega [] U) (cplx_smul a x)).trans (map_smul (ρ.omega [] U) _ _)

/-- The matrix of the action at an atom is linear. -/
theorem atUnit_ocut_act_smul {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (Ch : W.LocalCharts rd) (z : R.Reg → L.K) (U : List (Fin p)) (a : L.K)
    (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    atUnit (R.regAlgebra laws) (ocut R z (W.act Ch U (a • x))) =
      a • atUnit (R.regAlgebra laws) (ocut R z (W.act Ch U x)) := by
  rw [act_smul, ocut_smul, atUnit_smul]

end Closure

/-! ### The window readings at the atoms below `h` -/

section Instance

variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {h : R.Reg → L.K}

/-- **Distinct words of pieces over the same letters have orthogonal readers** when distinct pieces over the same
letter do. -/
theorem readerWord_comp_ocast_eq_zero_of (hrb : ∀ a, R.OBimod laws (rd a))
    (horth : ∀ (a a' : Fin V.pieces) (hb : V.base a' = V.base a), a ≠ a' →
      ocomp laws (rd a) (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (rd a')) = 0) :
    ∀ (U U' : List (Fin V.pieces)) (h : U'.map V.base = U.map V.base), U ≠ U' →
      ocomp laws (readerWord laws rd U) (ocast R h h (readerWord laws rd U')) = 0
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: U, a' :: U', h, hne => by
    have hc := List.cons.inj (show V.base a' :: U'.map V.base = V.base a :: U.map V.base from h)
    have e : ocast R h h (readerWord laws rd (a' :: U')) =
        otensor laws (ocast R (congrArg (fun x => [x]) hc.1) (congrArg (fun x => [x]) hc.1) (rd a'))
          (ocast R hc.2 hc.2 (readerWord laws rd U')) :=
      ocast_otensor laws (congrArg (fun x => [x]) hc.1) (congrArg (fun x => [x]) hc.1) hc.2 hc.2 (rd a')
        (readerWord laws rd U')
    rw [e]
    change ocomp laws (otensor laws (rd a) (readerWord laws rd U)) _ = 0
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocast _ _ (hrb a')) (obimod_readerWord_of laws hrb U)]
    by_cases ha : a = a'
    · subst ha
      rw [readerWord_comp_ocast_eq_zero_of hrb horth U U' hc.2 (fun hU => hne (by rw [hU])), otensor_zero_right]
    · rw [horth a a' hc.1 ha, otensor_zero_left]

/-- **The projections onto two words of pieces over the same letters are orthogonal** when their cuts are orthogonal or
the words differ. -/
theorem pieceProj_comp_ocast_eq_zero_of (hrb : ∀ a, R.OBimod laws (rd a))
    (horth : ∀ (a a' : Fin V.pieces) (hb : V.base a' = V.base a), a ≠ a' →
      ocomp laws (rd a) (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (rd a')) = 0)
    {z z' : R.Reg → L.K} (hz' : R.IsCentral z') {U U' : List (Fin V.pieces)} (h : U'.map V.base = U.map V.base)
    (hne : R.prod z z' = 0 ∨ U ≠ U') :
    ocomp laws (pieceProj laws rd z U) (ocast R h h (pieceProj laws rd z' U')) = 0 := by
  unfold pieceProj
  rw [← ocut_ocast, ← ocut_ocomp, ocomp_ocut_right laws hz' _ _ (obimod_readerWord_of laws hrb U).1
    (obimod_readerWord_of laws hrb U).2.1, ocut_ocut laws]
  rcases hne with h0 | hU
  · rw [h0, ocut_zero_left]
  · rw [readerWord_comp_ocast_eq_zero_of hrb horth U U' h hU, ocut_zero]

/-- **Two actions at atoms on words over the same letters are orthogonal** unless the atoms and the words agree
(for Lemma 15.23): each action absorbs the projection onto the pieces of its word at its atom. -/
theorem trace_act_orth_fused (hL : WindowLawsFused W V Ch h) {k k' : W.Atom} {M M' : List (Fin V.pieces)}
    {v : List (Fin R.letters)} (hY : M.map V.base = v) (hY' : M'.map V.base = v)
    {B : R.OMap [] (W.wword (M.map Ch.ty))} {B' : R.OMap [] (W.wword (M'.map Ch.ty))}
    (hB : W.NeutralAt k (U := []) B) (hB' : W.NeutralAt k' (U := []) B') (hne : k ≠ k' ∨ M ≠ M') :
    Matrix.trace (castM hY hY (atUnit (R.regAlgebra laws) (ocut R k.1 (W.act Ch M B))) *
      castM hY' hY' (atUnit (R.regAlgebra laws) (ocut R k'.1 (W.act Ch M' B')))) = 0 := by
  subst hY
  have hne' : R.prod k.1 k'.1 = 0 ∨ M ≠ M' := by
    rcases hne with hk | hM
    · rcases W.atom_orth k.2 k'.2 with h1 | h1
      · exact absurd (Subtype.ext h1) hk
      · exact Or.inl h1
    · exact Or.inr hM
  have hA := obimod_act hL.hW hL.hC M hB.1.1
  have hΘ' := obimod_readerWord_of laws hL.hrb M'
  have hAP : ocomp laws (ocut R k.1 (W.act Ch M B)) (pieceProj laws rd k.1 M) =
      ocut R k.1 (W.act Ch M B) := by
    unfold pieceProj
    rw [← ocut_ocomp, ocomp_ocut_right laws k.2.1.1 _ _ hA.1 hA.2.1,
      act_readerWord hL.hW hL.hC hL.hrb hL.hR hL.hri hL.snake M hB.1.1, ocut_ocut laws, k.2.2.2.1]
  have hPA : ocomp laws (pieceProj laws rd k'.1 M') (ocut R k'.1 (W.act Ch M' B')) =
      ocut R k'.1 (W.act Ch M' B') := by
    unfold pieceProj
    rw [← ocut_ocomp, ocomp_ocut_right laws k'.2.1.1 _ _ hΘ'.1 hΘ'.2.1,
      readerWord_act hL.hW hL.hC hL.hrb hL.hri hL.snake M' hB'.1.1, ocut_ocut laws, k'.2.2.2.1]
  have hPP := pieceProj_comp_ocast_eq_zero_of hL.hrb hL.horth k'.2.1.1 hY' hne'
  have h0 : ocomp laws (ocut R k.1 (W.act Ch M B)) (ocast R hY' hY' (ocut R k'.1 (W.act Ch M' B'))) = 0 := by
    rw [← hAP, ← hPA, ocast_ocomp laws hY' hY' hY', ocomp_assoc, ← ocomp_assoc laws _ (pieceProj laws rd k.1 M),
      hPP, ocomp_zero_right, ocomp_zero_left]
  have hz : atUnit (R.regAlgebra laws) (0 : R.OMap (M.map V.base) (M.map V.base)) = 0 := by
    ext p q
    simp [atUnit]
  change Matrix.trace (atUnit (R.regAlgebra laws) (ocut R k.1 (W.act Ch M B)) *
    castM hY' hY' (atUnit (R.regAlgebra laws) (ocut R k'.1 (W.act Ch M' B')))) = 0
  rw [castM_atUnit, ← atUnit_ocomp laws, h0, hz, Matrix.trace_zero]

variable (V W Ch h) in
/-- **The window readings of the whole lifts at the atoms below `h`** (for Lemma 15.23): the window
data `windowAtomsFused` with the reading `ρ_e(x)` of a neutral state at an atom `e`, `ρ_e` a reading of the atom. -/
def windowReadingFused (hL : WindowLawsFused W V Ch h)
    (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) :
    V.WindowReading where
  toWindowAtoms := windowAtomsFused W V Ch h hL
  om e U x := (ρ e).omega [] U (cplx x)
  om_smul e U a x := omega_smul_state (ρ e) U a x
  om_even _ _ _ _ hx hX r c hrc := omega_idxParity (hρ _) hx hX r c hrc
  om_closeW _ Lw M Rw _ X hx hX := omega_closeOutP hL.hW (hρ _) Lw M Rw hx X hX
  om_pair _ _ _ _ _ _ hy hx hY hX := omega_atomPair hL.hW hL.hsplit (hρ _) hy hx hY hX
  trInv_closeW _ _ _ M Rw _ htr hx :=
    transportPathInv_closeOutP hL.hW hL.hC hL.hR hL.snake hL.hT (trmBelow_some hL.hclose htr) M Rw hx hL.hrb hL.hri
      hL.hra
  actM_smul e U a x := atUnit_ocut_act_smul Ch e.1.1 U a x
  actM_orth _ _ _ _ _ hY hY' _ _ hB hB' hne :=
    trace_act_orth_fused hL hY hY' hB hB' (hne.imp_left fun hk h1 => hk (Subtype.ext h1))

end Instance

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
