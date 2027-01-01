module

public import SymPlGH.Evaluation.Odd.Record.WindowFusedRed
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowReached
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect
public import SymPlGH.Evaluation.Odd.Record.HullRankOne

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window data of the whole lifts at the atoms below the root

Lemmas 15.17, 15.23 and 15.24, in the
reading of the whole neutral letters with transport along the selected word.

* `WholeLifts.atomPair`: the pairing `y^† x = (tr(y^† x)/dim(eR)) e` of two states at an atom; it is linear in the
  second state and is the scalar of `y^† x` on the atom (`atomPair_eq_of_eq_smul`).
* `WholeLifts.rightInsW`, `closeR`, `closeLmap`, `closeL`, `closeOutP`: the units of the outside words and the closure
  `x_M = (u_L^† ⊗ 1_M ⊗ u_R'^†) x` of the outside of a state; the placement between units is adjoint to the closure
  (`atomPair_placeMidP`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The pairing of states at an atom -/

/-- **The pairing of two states at an atom**: `y^† x = (tr(y^† x)/dim(eR)) e` for neutral states at the atom `e`. -/
def atomPair (e : W.Atom) {U : List W.T} (y x : R.OMap [] (W.wword U)) : L.K :=
  Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws y) x)) / Matrix.trace (R.leftMul e.1)

/-- The pairing is linear in the second state. -/
theorem atomPair_sub_smul (e : W.Atom) {U : List W.T} (y x x' : R.OMap [] (W.wword U)) (a : L.K) :
    atomPair e y (x - a • x') = atomPair e y x - a * atomPair e y x' := by
  unfold atomPair
  rw [sub_eq_add_neg, ← neg_smul, ocomp_add_right, ocomp_smul_right, atUnit_add, atUnit_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- **The pairing is the scalar of `y^† x` on the atom.** -/
theorem atomPair_eq_of_eq_smul (e : W.Atom) {U : List W.T} {y x : R.OMap [] (W.wword U)} {c : L.K}
    (h : ocomp laws (oadj laws y) x = c • ocut R e.1 (oid laws [])) : atomPair e y x = c := by
  unfold atomPair
  rw [h, atUnit_smul, Matrix.trace_smul, trace_atUnit_ocut_oid laws, smul_eq_mul, mul_div_assoc,
    div_self (trace_leftMul_ne_zero laws e.2.2.2.1 e.2.2.1 e.2.2.2.2.1), mul_one]

/-- A neutral map after a neutral map at an atom is neutral at the atom. -/
theorem neutralAt_ocomp_of_neutralMap (hW : W.Laws) {e : W.Atom} {U U' U'' : List W.T}
    {f : R.OMap (W.wword U) (W.wword U')} {g : R.OMap (W.wword U') (W.wword U'')} (hf : W.NeutralAt e f)
    (hg : W.NeutralMap g) : W.NeutralAt e (ocomp laws g f) :=
  ⟨neutralMap_ocomp hW hf.1 hg, (ocomp_ocut_right laws e.2.1.1 g f hg.1.1 hg.1.2.1).symm.trans
    (congrArg (ocomp laws g) hf.2)⟩

/-- **The scalar of `y^† x` on an atom**, when the field splits the scalar algebra. -/
theorem exists_oadj_ocomp_eq_smul (hW : W.Laws) (hsplit : W.Split) {p : ℕ} (ty : Fin p → W.T) (e : W.Atom)
    {U : List (Fin p)} {y x : R.OMap [] (W.wword (U.map ty))} (hy : W.NeutralAt e (U := []) y)
    (hx : W.NeutralAt e (U := []) x) : ∃ c : L.K, ocomp laws (oadj laws y) x = c • ocut R e.1 (oid laws []) :=
  AtomDatum.neutral_nil_eq_smul (D := ⟨W, hW, p, ty, e.1, e.2⟩) hsplit (g := ocomp laws (oadj laws y) x)
    (neutralAt_ocomp_of_neutralMap hW hx (neutralMap_oadj hW hy.1))

/-! ### The closure of the outside of a state -/

variable {p : ℕ}

variable (W) in
/-- **The unit of the right word after the identity of the left word**: `1_A ⊗ u_C : A → A C` on the ranges. -/
def rightInsW (ty : Fin p → W.T) (A C : List (Fin p)) : R.OMap (W.wword (A.map ty)) (W.wword ((A ++ C).map ty)) :=
  ocast R (List.append_nil _) (W.wword_map_append_ty ty A C).symm
    (otensor laws (W.projWord (A.map ty)) (W.unitWord (C.map ty)))

variable (W) in
/-- **The closure of the right word of a state**: `(1_A ⊗ u_C^†) x`. -/
def closeR (ty : Fin p → W.T) (A C : List (Fin p)) (x : R.OMap [] (W.wword ((A ++ C).map ty))) :
    R.OMap [] (W.wword (A.map ty)) :=
  ocomp laws (oadj laws (W.rightInsW ty A C)) x

variable (W) in
/-- **The adjoint unit of the left word beside the identity of the right word**: `u_A^† ⊗ 1_C : A C → C`. -/
def closeLmap (ty : Fin p → W.T) (A C : List (Fin p)) : R.OMap (W.wword ((A ++ C).map ty)) (W.wword (C.map ty)) :=
  ocast R (W.wword_map_append_ty ty A C).symm (List.nil_append _)
    (otensor laws (oadj laws (W.unitWord (A.map ty))) (W.projWord (C.map ty)))

variable (W) in
/-- **The closure of the left word of a state**: `(u_A^† ⊗ 1_C) x`. -/
def closeL (ty : Fin p → W.T) (A C : List (Fin p)) (x : R.OMap [] (W.wword ((A ++ C).map ty))) :
    R.OMap [] (W.wword (C.map ty)) :=
  ocomp laws (W.closeLmap ty A C) x

variable (W) in
/-- **The closure of the outside of a state of `L M R'`**: `x_M = (u_L^† ⊗ 1_M ⊗ u_R'^†) x`. -/
def closeOutP (ty : Fin p → W.T) (Lw M Rw : List (Fin p)) (x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))) :
    R.OMap [] (W.wword (M.map ty)) :=
  W.closeL ty Lw M (W.closeR ty (Lw ++ M) Rw x)

section Closure

variable (hW : W.Laws) (ty : Fin p → W.T)
include hW

/-- The right insertion is neutral. -/
theorem neutralMap_rightInsW (A C : List (Fin p)) : W.NeutralMap (W.rightInsW ty A C) :=
  neutralMap_of_heq (List.append_nil (A.map ty)) (List.map_append ..).symm
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (neutralMap_otensor hW (neutralMap_projWord hW (A.map ty)) (neutralMap_unitWord hW (C.map ty)))

/-- The left closing map is neutral. -/
theorem neutralMap_closeLmap (A C : List (Fin p)) : W.NeutralMap (W.closeLmap ty A C) :=
  neutralMap_of_heq (List.map_append ..).symm (List.nil_append (C.map ty))
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (neutralMap_otensor hW (neutralMap_oadj hW (neutralMap_unitWord hW (A.map ty)))
      (neutralMap_projWord hW (C.map ty)))

/-- **The closure of the outside of a neutral state at an atom is neutral at the atom.** -/
theorem neutralAt_closeOutP {e : W.Atom} (Lw M Rw : List (Fin p))
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))} (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.closeOutP ty Lw M Rw x) :=
  neutralAt_ocomp_of_neutralMap hW
    (neutralAt_ocomp_of_neutralMap hW hx (neutralMap_oadj hW (neutralMap_rightInsW hW ty (Lw ++ M) Rw)))
    (neutralMap_closeLmap hW ty Lw M)


/-- The adjoint of the left closure map is the unit of the left word beside the identity of the right word. -/
theorem oadj_closeLmap (A C : List (Fin p)) :
    oadj laws (W.closeLmap ty A C) = ocast R (List.nil_append _) (W.wword_map_append_ty ty A C).symm
      (otensor laws (W.unitWord (A.map ty)) (W.projWord (C.map ty))) := by
  have hu := obimod_unitWord hW (A.map ty)
  have hπ := obimod_projWord hW (C.map ty)
  have e : oadj laws (otensor laws (oadj laws (W.unitWord (A.map ty))) (W.projWord (C.map ty))) =
      otensor laws (W.unitWord (A.map ty)) (W.projWord (C.map ty)) := by
    rw [oadj_otensor laws _ _ (obimod_oadj laws hu).2.2 hπ.2.1, oadj_oadj laws _ hu.1, oadj_projWord hW]
  apply eq_of_heq
  unfold closeLmap
  exact (heq_oadj (W.wword_map_append_ty ty A C) (List.nil_append _).symm (heq_ocast _ _ _)).trans
    ((heq_of_eq e).trans (heq_ocast _ _ _).symm)

/-- **The placement between units is the unit of the right word after the adjoint left closure.** -/
theorem placeMidP_eq_ins (Lw M Rw : List (Fin p)) {z : R.OMap [] (W.wword (M.map ty))} (hzb : R.OBimod laws z)
    (hz : ocomp laws (W.projWord (M.map ty)) z = z) :
    W.placeMidP ty Lw M Rw z =
      ocomp laws (W.rightInsW ty (Lw ++ M) Rw) (ocomp laws (oadj laws (W.closeLmap ty Lw M)) z) := by
  have huL := obimod_unitWord hW (Lw.map ty)
  have huR := obimod_unitWord hW (Rw.map ty)
  have hπM := obimod_projWord hW (M.map ty)
  have h1 : W.wword (Lw.map ty) ++ W.wword (M.map ty) = W.wword ((Lw ++ M).map ty) :=
    (W.wword_map_append_ty ty Lw M).symm
  -- the left unit beside the state
  have e1 : ocomp laws (otensor laws (W.unitWord (Lw.map ty)) (W.projWord (M.map ty))) z =
      otensor laws (W.unitWord (Lw.map ty)) z := by
    have h := otensor_ocomp_obimod laws (W.unitWord (Lw.map ty)) (W.projWord (M.map ty)) (oid laws []) z
      (obimod_oid laws []) hπM
    rw [ocomp_oid_right, hz, oid_nil_otensor laws z hzb.1] at h
    exact h
  have hK : ocomp laws (oadj laws (W.closeLmap ty Lw M)) z =
      ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z) := by
    rw [oadj_closeLmap hW ty Lw M]
    apply eq_of_heq
    refine (heq_ocomp rfl (List.nil_append _).symm h1.symm (heq_ocast _ _ _)
      (HEq.rfl : HEq z (z : R.OMap [] ([] ++ W.wword (M.map ty))))).trans ?_
    exact (heq_of_eq e1).trans (heq_ocast _ _ _).symm
  have hKb : R.OBimod laws (otensor laws (W.unitWord (Lw.map ty)) z) := obimod_otensor huL hzb
  -- `u_L ⊗ z` lies in the range of `L M`
  have e2 : ocomp laws (otensor laws (W.projWord (Lw.map ty)) (W.projWord (M.map ty)))
      (otensor laws (W.unitWord (Lw.map ty)) z) = otensor laws (W.unitWord (Lw.map ty)) z := by
    rw [otensor_ocomp_obimod laws _ _ _ _ huL hπM, projWord_unitWord hW, hz]
  have hπK : ocomp laws (W.projWord ((Lw ++ M).map ty))
      (ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z)) =
      ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z) := by
    apply eq_of_heq
    have hπ : HEq (W.projWord ((Lw ++ M).map ty)) (otensor laws (W.projWord (Lw.map ty)) (W.projWord (M.map ty))) :=
      (heq_projWord_of_eq (List.map_append ..)).trans (heq_projWord_append hW _ _)
    exact (heq_ocomp (List.nil_append []).symm h1.symm h1.symm hπ (heq_ocast _ _ _)).trans
      ((heq_of_eq e2).trans (heq_ocast _ _ _).symm)
  have hK0 : HEq (ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z))
      (otensor laws (ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z)) (oid laws [])) := by
    rw [otensor_oid_nil laws _ (obimod_ocast _ _ hKb).1]
    exact (heq_ocast _ _ _).symm
  have e3 : ocomp laws (otensor laws (W.projWord ((Lw ++ M).map ty)) (W.unitWord (Rw.map ty)))
      (otensor laws (ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z)) (oid laws [])) =
      otensor laws (ocast R (List.nil_append []) h1 (otensor laws (W.unitWord (Lw.map ty)) z))
        (W.unitWord (Rw.map ty)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocast _ _ hKb) huR, hπK, ocomp_oid_right]
  rw [hK]
  apply eq_of_heq
  rw [placeMidP_eq_otensor]
  refine (heq_ocast _ _ _).trans ?_
  refine HEq.trans ?_ (heq_ocomp (List.nil_append []).symm (List.append_nil _).symm
    (W.wword_map_append_ty ty (Lw ++ M) Rw) (heq_ocast _ _ _) hK0).symm
  exact (heq_otensor (List.nil_append []) h1 rfl rfl (heq_ocast _ _ _).symm HEq.rfl).trans (heq_of_eq e3).symm


/-- **The placement between units is adjoint to the closure of the outside**:
`(u_L ⊗ z ⊗ u_R')^† x = z^† x_M`. -/
theorem oadj_placeMidP_ocomp (Lw M Rw : List (Fin p)) {z : R.OMap [] (W.wword (M.map ty))}
    (hz : W.NeutralMap (U := []) z) (x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))) :
    ocomp laws (oadj laws (W.placeMidP ty Lw M Rw z)) x = ocomp laws (oadj laws z) (W.closeOutP ty Lw M Rw x) := by
  have hCL := neutralMap_closeLmap hW ty Lw M
  rw [placeMidP_eq_ins hW ty Lw M Rw hz.1 (projWord_ocomp_of_neutral hW hz), oadj_ocomp, oadj_ocomp,
    oadj_oadj laws _ hCL.1.1]
  unfold closeOutP closeL closeR
  simp only [ocomp_assoc]

/-- **The pairing of a placed state with a state is the pairing with the closure of its outside.** -/
theorem atomPair_placeMidP (e : W.Atom) (Lw M Rw : List (Fin p)) {z : R.OMap [] (W.wword (M.map ty))}
    (hz : W.NeutralMap (U := []) z) (x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))) :
    atomPair e (W.placeMidP ty Lw M Rw z) x = atomPair e z (W.closeOutP ty Lw M Rw x) := by
  unfold atomPair
  rw [oadj_placeMidP_ocomp hW ty Lw M Rw hz x]

/-- **A placed neutral state at an atom is neutral at the atom.** -/
theorem neutralAt_placeMidP {e : W.Atom} (Lw M Rw : List (Fin p)) {z : R.OMap [] (W.wword (M.map ty))}
    (hz : W.NeutralAt e (U := []) z) : W.NeutralAt e (U := []) (W.placeMidP ty Lw M Rw z) := by
  rw [placeMidP_eq_ins hW ty Lw M Rw hz.1.1 (projWord_ocomp_of_neutral hW hz.1)]
  exact neutralAt_ocomp_of_neutralMap hW
    (neutralAt_ocomp_of_neutralMap hW hz (neutralMap_oadj hW (neutralMap_closeLmap hW ty Lw M)))
    (neutralMap_rightInsW hW ty (Lw ++ M) Rw)

/-! ### The structural maps of the closures pass the letters -/

/-- The right insertion passes every letter. -/
theorem letterPasses_rightInsW (c : Fin R.letters) (A C : List (Fin p)) : W.LetterPasses c (W.rightInsW ty A C) :=
  letterPasses_of_heq (List.append_nil (A.map ty)) (List.map_append ..).symm
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (letterPasses_otensor hW c (obimod_projWord hW _) (obimod_unitWord hW _) (letterPasses_projWord hW c _)
      (letterPasses_unitWord hW c _))

/-- The left closing map passes every letter. -/
theorem letterPasses_closeLmap (c : Fin R.letters) (A C : List (Fin p)) : W.LetterPasses c (W.closeLmap ty A C) :=
  letterPasses_of_heq (List.map_append ..).symm (List.nil_append (C.map ty))
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (letterPasses_otensor hW c (obimod_oadj laws (obimod_unitWord hW _)) (obimod_projWord hW _)
      (letterPasses_oadj_unitWord hW c _) (letterPasses_projWord hW c _))

/-- The adjoint right insertion passes every letter. -/
theorem letterPasses_oadj_rightInsW (c : Fin R.letters) (A C : List (Fin p)) :
    W.LetterPasses c (oadj laws (W.rightInsW ty A C)) :=
  letterPasses_oadj hW c (neutralMap_rightInsW hW ty A C).1
    (projWord_ocomp_of_neutral hW (neutralMap_rightInsW hW ty A C))
    (ocomp_projWord_of_neutral hW (neutralMap_rightInsW hW ty A C)) (letterPasses_rightInsW hW ty c A C)

end Closure

/-! ### The inverse transport commutes with the closures of neutral states -/

section Transport

variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The inverse transport along a path commutes with a neutral map passed by every letter**, on the neutral states
at the starting atom: `τ_L⁻¹(g x) = g τ_L⁻¹(x)`. The transport of `g τ_L⁻¹(x)` is `g x`, the transport carrying `g` cut
at the end atom to `g` cut at the start; the inverse transport undoes the transport on the neutral maps at the end. -/
theorem transportPathInv_ocomp_of_passes (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (snake : R.Snake) (hT : AtomTransport V Ch) {Lw : List (Fin V.pieces)} {e k : W.Atom}
    (hek : W.trm rd e Lw = some k) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : W.NeutralMap g) (pg : ∀ c, W.LetterPasses c g) {x : R.OMap [] (W.wword U)}
    (hx : W.NeutralAt e (U := []) x)
    (hrb : ∀ a, R.OBimod laws (rd a) := by exact V.obimod_reader)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a := by exact V.reader_idem)
    (hra : ∀ a, oadj laws (rd a) = rd a := by exact V.oadj_reader) :
    W.transportPathInv Ch Lw (U := []) (ocomp laws g x) = ocomp laws g (W.transportPathInv Ch Lw (U := []) x) := by
  have hy : W.NeutralAt k (U := []) (W.transportPathInv Ch Lw (U := []) x) :=
    ⟨hT.neutral_inv hek hx, (transportPathInv_ocut (Ch := Ch) (U := []) hW hrb Lw hek x hx.1.1).symm.trans
      (congrArg (W.transportPathInv Ch Lw) hx.2)⟩
  have hgk : W.NeutralAt k (ocut R k.1 g) :=
    ⟨neutralMap_ocut hW k.2.1 hg, (ocut_ocut laws k.1 k.1 g).trans (congrArg (fun z => ocut R z g) k.2.2.2.1)⟩
  have e0 : ocomp laws (ocut R k.1 g) (W.transportPathInv Ch Lw (U := []) x) =
      ocomp laws g (W.transportPathInv Ch Lw (U := []) x) := by
    rw [← ocut_ocomp, ← ocomp_ocut_right laws k.2.1.1 g _ hg.1.1 hg.1.2.1, hy.2]
  have e2 : ocomp laws (ocut R e.1 g) x = ocomp laws g x :=
    (ocut_ocomp laws e.1 g x).symm.trans ((ocomp_ocut_right laws e.2.1.1 g x hg.1.1 hg.1.2.1).symm.trans
      (congrArg (ocomp laws g) hx.2))
  have h1 : W.transportPath Ch Lw (U := []) (ocomp laws g (W.transportPathInv Ch Lw (U := []) x)) =
      ocomp laws g x := by
    rw [← e0, LocalCharts.transportPath_ocomp hC hW snake hR hrb hri hra hek hy hgk,
      LocalCharts.transportPath_ocut_letterPasses hC hW snake hR hrb hri hra hek hg pg,
      hT.transport_inv hek hx]
    exact e2
  have h2 := hT.inv_transport hek (neutralAt_ocomp_of_neutralMap hW hy hg)
  rw [h1] at h2
  exact h2

/-- **The inverse transport along a path commutes with the closure of the outside of a neutral state.** -/
theorem transportPathInv_closeOutP (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (snake : R.Snake)
    (hT : AtomTransport V Ch) {Lw : List (Fin V.pieces)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    (M Rw : List (Fin V.pieces)) {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x)
    (hrb : ∀ a, R.OBimod laws (rd a) := by exact V.obimod_reader)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a := by exact V.reader_idem)
    (hra : ∀ a, oadj laws (rd a) = rd a := by exact V.oadj_reader) :
    W.transportPathInv Ch Lw (U := []) (W.closeOutP Ch.ty Lw M Rw x) =
      W.closeOutP Ch.ty Lw M Rw (W.transportPathInv Ch Lw (U := []) x) := by
  have hR' := neutralAt_ocomp_of_neutralMap hW hx (neutralMap_oadj hW (neutralMap_rightInsW hW Ch.ty (Lw ++ M) Rw))
  exact (transportPathInv_ocomp_of_passes hW hC hR snake hT hek (neutralMap_closeLmap hW Ch.ty Lw M)
      (fun c => letterPasses_closeLmap hW Ch.ty c Lw M) hR' hrb hri hra).trans
    (congrArg (ocomp laws (W.closeLmap Ch.ty Lw M)) (transportPathInv_ocomp_of_passes hW hC hR snake hT hek
      (neutralMap_oadj hW (neutralMap_rightInsW hW Ch.ty (Lw ++ M) Rw))
      (fun c => letterPasses_oadj_rightInsW hW Ch.ty c (Lw ++ M) Rw) hx hrb hri hra))

end Transport

/-! ### The window data at the atoms below `h` -/

section Instance

variable (V : VerShared R laws) (W) {rd : R.PieceReaders V.base} (Ch : W.LocalCharts rd) (h : R.Reg → L.K)

/-- **The laws of the whole lifts used by the window at the atoms below `h`** (for Lemma 15.23): the
laws of the whole lifts, of the charts and of the readers; snake and standard bends; the field splits the scalar
algebra; the atoms below `h` are closed under the paths of the readers; and the transport laws between the atoms. -/
structure WindowLawsFused : Prop where
  hW : W.Laws
  hC : Ch.Laws
  hR : W.ReaderLaws rd
  hrb : ∀ a, R.OBimod laws (rd a)
  hri : ∀ a, ocomp laws (rd a) (rd a) = rd a
  hra : ∀ a, oadj laws (rd a) = rd a
  horth : ∀ (a a' : Fin V.pieces) (hb : V.base a' = V.base a), a ≠ a' →
    ocomp laws (rd a) (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (rd a')) = 0
  snake : R.Snake
  hb : R.StandardBends
  hsplit : W.Split
  hclose : ClosedBelow W rd h
  hT : AtomTransport V Ch

variable {V W Ch h}

/-- The matrix of a recast opened map at the unit is the recast matrix. -/
theorem castM_atUnit {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    castM hu hv (atUnit (R.regAlgebra laws) f) = atUnit (R.regAlgebra laws) (ocast R hu hv f) :=
  (atUnit_ocast laws hu hv f).symm

/-- The matrix of the action at an atom is linear. -/
theorem atUnit_ocut_act_sub_smul {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (Ch : W.LocalCharts rd) (z : R.Reg → L.K) (U : List (Fin p)) (x y : R.OMap [] (W.wword (U.map Ch.ty)))
    (a : L.K) :
    atUnit (R.regAlgebra laws) (ocut R z (W.act Ch U (x - a • y))) =
      atUnit (R.regAlgebra laws) (ocut R z (W.act Ch U x)) -
        a • atUnit (R.regAlgebra laws) (ocut R z (W.act Ch U y)) := by
  rw [sub_eq_add_neg, ← neg_smul, act_add, act_smul, ocut_add, ocut_smul, atUnit_add, atUnit_smul, neg_smul,
    ← sub_eq_add_neg]

/-- **The inverse transport of a neutral state at the start is neutral at the end.** -/
theorem neutralAt_transportPathInv_fused (hL : WindowLawsFused W V Ch h) {e k : W.Atom} {Lw : List (Fin V.pieces)}
    (hek : W.trm rd e Lw = some k) {U : List W.T} {x : R.OMap [] (W.wword U)}
    (hx : W.NeutralAt e (U := []) x) : W.NeutralAt k (U := []) (W.transportPathInv Ch Lw (U := []) x) :=
  ⟨hL.hT.neutral_inv hek hx,
    (transportPathInv_ocut (Ch := Ch) (U := []) hL.hW hL.hrb Lw hek x hx.1.1).symm.trans
      (congrArg (W.transportPathInv Ch Lw) hx.2)⟩

/-- **The transport carries the pairing at the reached atom to the pairing at the start.** -/
theorem atomPair_transportPath_fused (hL : WindowLawsFused W V Ch h) {e k : W.Atom} {Lw : List (Fin V.pieces)}
    (hek : W.trm rd e Lw = some k) {U : List (Fin V.pieces)} {y x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hy : W.NeutralAt k (U := []) y) (hx : W.NeutralAt e (U := []) x) :
    atomPair e (W.transportPath Ch Lw (U := []) y) x = atomPair k y (W.transportPathInv Ch Lw (U := []) x) := by
  have hz := neutralAt_transportPathInv_fused hL hek hx
  obtain ⟨c, hc⟩ := exists_oadj_ocomp_eq_smul hL.hW hL.hsplit Ch.ty k hy hz
  have hτ : ocomp laws (oadj laws (W.transportPath Ch Lw (U := []) y))
      (W.transportPath Ch Lw (U := []) (W.transportPathInv Ch Lw (U := []) x)) = c • ocut R e.1 (oid laws []) :=
    (LocalCharts.transportPath_pairing hL.hC hL.hW hL.snake hL.hR hL.hrb hL.hri hL.hra Lw
      hek hy hz).trans ((congrArg (W.transportPath Ch Lw) hc).trans ((transportPath_smul Lw c _).trans
        (congrArg (fun f => c • f) (LocalCharts.transportPath_cutUnit hL.hC hL.hW hL.snake hL.hR hL.hrb
          hL.hri hL.hra Lw hek))))
  have hxz : W.transportPath Ch Lw (U := []) (W.transportPathInv Ch Lw (U := []) x) = x :=
    hL.hT.transport_inv hek hx
  rw [atomPair_eq_of_eq_smul k hc,
    atomPair_eq_of_eq_smul e
      ((congrArg (ocomp laws (oadj laws (W.transportPath Ch Lw (U := []) y))) hxz).symm.trans hτ)]

/-- **The trace identity of the word action at an atom** on a word live at the atom: `Tr(act(y)^† act(x)) = dim(eR)
y^† x`. -/
theorem trace_actM_fused (hL : WindowLawsFused W V Ch h) {e j : W.Atom} {U : List (Fin V.pieces)}
    (hej : W.trm rd e U = some j) {y x : R.OMap [] (W.wword (U.map Ch.ty))} (hy : W.NeutralAt e (U := []) y)
    (hx : W.NeutralAt e (U := []) x) :
    Matrix.trace (R.adj (atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch U y))) *
        atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch U x))) =
      atomPair e y x * Matrix.trace (R.leftMul e.1) := by
  have hlsupp : ∀ (a : Fin V.pieces) (e' : W.Atom), W.reach rd a e' ≠ none →
      R.prod e'.1 (Ch.leftSupp a) = e'.1 := fun a e' hne => by
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp hne
    exact LocalCharts.prod_leftSupp_of_reach hL.hC hL.hW hL.snake hL.hR hL.hrb hk'
  have hAy : ocut R e.1 (W.act Ch U y) = W.act Ch U y :=
    (act_ocut hL.hW hL.hC U e.2.1.1 y).symm.trans (congrArg (W.act Ch U) hy.2)
  have hya := obimod_oadj laws hy.1.1
  have hcut : ocut R e.1 (ocomp laws (oadj laws y) x) = ocomp laws (oadj laws y) x :=
    (ocomp_ocut_right laws e.2.1.1 (oadj laws y) x hya.1 hya.2.1).symm.trans
      (congrArg (ocomp laws (oadj laws y)) hx.2)
  rw [hAy, ← atUnit_oadj laws, ← atUnit_ocomp laws, trace_act_adj_ocut_act_at hL.hW hL.hC hL.hrb hL.snake
    hL.hri hlsupp hL.hb e.2.1.1 U hej hy hx, hcut]
  unfold atomPair
  rw [div_mul_cancel₀ _ (trace_leftMul_ne_zero laws e.2.2.2.1 e.2.2.1 e.2.2.2.2.1)]

/-- **The action absorbs the readers on the right.** -/
theorem actM_readers_fused (hL : WindowLawsFused W V Ch h) (e : W.Atom) (U : List (Fin V.pieces))
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch U x)) * atUnit (R.regAlgebra laws) (readerWord laws rd U) =
      atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch U x)) := by
  rw [← atUnit_ocomp laws, ← ocut_ocomp, act_readerWord hL.hW hL.hC hL.hrb hL.hR hL.hri hL.snake U hx]

/-- **The readers of a word are self-adjoint.** -/
theorem adj_atUnit_readerWord (hL : WindowLawsFused W V Ch h) (U : List (Fin V.pieces)) :
    R.adj (atUnit (R.regAlgebra laws) (readerWord laws rd U)) =
      atUnit (R.regAlgebra laws) (readerWord laws rd U) := by
  rw [← atUnit_oadj laws, oadj_readerWord_of hL.hrb hL.hra U]

/-- **The gap equation at the atoms** (for Lemma 15.23): the action at `e` of the transport of a neutral state
`y` at `k`, placed between the units of `L` and `R'`, is `1_L ⊗ act_k(y) ⊗ 1_R'` followed by the readers of
`L M R'`. -/
theorem gap_fused (hL : WindowLawsFused W V Ch h) {e k : W.Atom} (Lw M Rw : List (Fin V.pieces))
    (hek : W.trm rd e Lw = some k) {y : R.OMap [] (W.wword (M.map Ch.ty))} (hy : W.NeutralAt k (U := []) y) :
    castM (List.append_assoc (Lw.map V.base) (M.map V.base) (Rw.map V.base)).symm
        (List.append_assoc (Lw.map V.base) (M.map V.base) (Rw.map V.base)).symm
        (R.sandwich laws (Lw.map V.base) (Rw.map V.base) (atUnit (R.regAlgebra laws) (ocut R k.1 (W.act Ch M y)))) *
      castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw)
        (atUnit (R.regAlgebra laws) (readerWord laws rd (Lw ++ M ++ Rw))) =
    castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw)
      (atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch (Lw ++ M ++ Rw)
        (W.placeMidP Ch.ty Lw M Rw (W.transportPath Ch Lw (U := []) y))))) := by
  have h3 := V.map_base_append3 Lw M Rw
  have hΘL := obimod_readerWord_of laws hL.hrb Lw
  have hΘM := obimod_readerWord_of laws hL.hrb M
  have hΘR := obimod_readerWord_of laws hL.hrb Rw
  have hAk : ocut R k.1 (W.act Ch M y) = W.act Ch M y :=
    (act_ocut hL.hW hL.hC M k.2.1.1 y).symm.trans (congrArg (W.act Ch M) hy.2)
  have hA := obimod_act hL.hW hL.hC M hy.1.1
  have hsplit : ocast R h3 h3 (readerWord laws rd (Lw ++ M ++ Rw)) =
      otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
        (readerWord laws rd Rw) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ((readerWord_append rd (Lw ++ M) Rw).trans ?_)
    exact heq_otensor (by simp) (by simp) rfl rfl (readerWord_append rd Lw M) HEq.rfl
  -- the left side as an opened map
  have eL : ocomp laws
      (otensor laws (otensor laws (oid laws (Lw.map V.base)) (W.act Ch M y)) (oid laws (Rw.map V.base)))
      (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
        (readerWord laws rd Rw)) =
      ocut R e.1 (otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M y))
        (readerWord laws rd Rw)) := by
    have e1 : ocomp laws (otensor laws (otensor laws (oid laws (Lw.map V.base)) (W.act Ch M y))
        (oid laws (Rw.map V.base))) (otensor laws (otensor laws (readerWord laws rd Lw)
          (readerWord laws rd M)) (readerWord laws rd Rw)) =
        otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M y)) (readerWord laws rd Rw) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL hΘM) (obimod_oid laws _),
        otensor_ocomp_obimod laws _ _ _ _ hΘL hA, ocomp_oid_left laws _ hΘL.1, ocomp_oid_left laws _ hΘR.1,
        act_readerWord hL.hW hL.hC hL.hrb hL.hR hL.hri hL.snake M hy.1.1]
    refine e1.trans ?_
    refine (congrArg (fun F => otensor laws (otensor laws (readerWord laws rd Lw) F)
      (readerWord laws rd Rw)) hAk.symm).trans ?_
    refine (congrArg (fun F => otensor laws F (readerWord laws rd Rw))
      (otensor_rcut_left laws k.2.1.1 (readerWord laws rd Lw) (W.act Ch M y) hA.1).symm).trans ?_
    refine (congrArg (fun F => otensor laws (otensor laws F (W.act Ch M y)) (readerWord laws rd Rw))
      (W.trm_some rd e Lw k hek).symm).trans ?_
    exact (congrArg (fun F => otensor laws F (readerWord laws rd Rw))
      (otensor_ocut_left laws e.2.1.1 (readerWord laws rd Lw) (W.act Ch M y))).trans
      (otensor_ocut_left laws e.2.1.1 _ (readerWord laws rd Rw))
  -- the right side as an opened map
  have eR : ocast R h3 h3 (ocut R e.1 (W.act Ch (Lw ++ M ++ Rw)
      (W.placeMidP Ch.ty Lw M Rw (W.transportPath Ch Lw (U := []) y)))) =
      ocut R e.1 (otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M y))
        (readerWord laws rd Rw)) := by
    rw [act_gap hL.hW hL.hC hL.hrb hL.hR hL.hri hL.snake
      (transportPath_gap hL.hW hL.hrb hL.hri hL.hR hL.hra hL.snake hL.hC) Lw M Rw hek hy.1 hy.2,
      ocut_ocast, ocast_ocast]
    rfl
  rw [castM_sandwich_atUnit laws, castM_atUnit, castM_atUnit, ← atUnit_ocomp laws, hsplit, eR, hAk, eL]

/-- **The closure of the outside of the action at the atoms** (for Lemma 15.23): the closure of the action at `e` of a
neutral state on `L M R'` is the action at the atom `k` reached after `L` of a neutral state at `k`. -/
theorem red_fused (hL : WindowLawsFused W V Ch h) {e k : W.Atom} (Lw M Rw : List (Fin V.pieces))
    (hek : W.trm rd e Lw = some k) {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x) :
    ∃ B : R.OMap [] (W.wword (M.map Ch.ty)), W.NeutralAt k (U := []) B ∧
      R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base) *
          R.sandwich laws (R.revDual (Lw.map V.base)) (R.revDual (Rw.map V.base))
            (castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw)
              (atUnit (R.regAlgebra laws) (ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) x)))) *
          R.adj (R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base)) =
        atUnit (R.regAlgebra laws) (ocut R k.1 (W.act Ch M B)) :=
  closure_act_eq_act hL.hW hL.hC hL.hR hL.hrb hL.hri hL.snake Lw M Rw hek hx

variable (V W Ch h) in
/-- **The window data of the whole lifts at the atoms below `h`** (for Lemma 15.23): the atoms below
`h` with their cuts, the atoms reached along words of pieces, the states on the words of whole types of the pieces and
the neutral states at an atom, the pairing `tr(y^† x)/dim(eR)`, the transport and the inverse transport along a path,
the placement between units and the closure of the outside, the action at the atom `atUnit(e act_U(x))` and the
readers `atUnit(Θ_U)`. -/
def windowAtomsFused (hL : WindowLawsFused W V Ch h) : V.WindowAtoms where
  Atom := AtomsBelow W h
  cut e := e.1.1
  cut_star e := e.1.2.2.1
  cut_idem e := e.1.2.2.2.1
  trace_pos e := exists_emb_trace_leftMul_pos laws e.1.2.2.2.1 e.1.2.2.1 e.1.2.2.2.2.1
  trm := trmBelow hL.hclose
  trm_append := trmBelow_append hL.hclose
  NS U := R.OMap [] (W.wword (U.map Ch.ty))
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  Neutral e _ x := W.NeutralAt e.1 (U := []) x
  neutral_sub_smul e U x y a hx hy :=
    (neutralAtSpan e.1 [] (U.map Ch.ty)).sub_mem hx ((neutralAtSpan e.1 [] (U.map Ch.ty)).smul_mem a hy)
  pair e _ y x := atomPair e.1 y x
  pair_sub_smul e _ y x x' a _ _ _ := atomPair_sub_smul e.1 y x x' a
  tr Lw _ y := W.transportPath Ch Lw (U := []) y
  trInv Lw _ x := W.transportPathInv Ch Lw (U := []) x
  tr_neutral _ Lw _ _ _ htr hy := LocalCharts.neutralAt_transportPath hL.hC hL.hW hL.snake hL.hR hL.hrb
    hL.hri hL.hra Lw (trmBelow_some hL.hclose htr) hy
  trInv_neutral _ _ _ _ _ htr hx := neutralAt_transportPathInv_fused hL (trmBelow_some hL.hclose htr) hx
  pair_tr _ _ _ _ _ _ htr hy hx := atomPair_transportPath_fused hL (trmBelow_some hL.hclose htr) hy hx
  place Lw M Rw z := W.placeMidP Ch.ty Lw M Rw z
  closeW Lw M Rw x := W.closeOutP Ch.ty Lw M Rw x
  place_neutral _ Lw M Rw _ hz := neutralAt_placeMidP hL.hW Ch.ty Lw M Rw hz
  closeW_neutral _ Lw M Rw _ hx := neutralAt_closeOutP hL.hW Ch.ty Lw M Rw hx
  pair_place e Lw M Rw _ x hz _ := atomPair_placeMidP hL.hW Ch.ty e.1 Lw M Rw hz.1 x
  actM e U x := atUnit (R.regAlgebra laws) (ocut R e.1.1 (W.act Ch U x))
  actM_sub_smul e U x y a := atUnit_ocut_act_sub_smul Ch e.1.1 U x y a
  readers U := atUnit (R.regAlgebra laws) (readerWord laws rd U)
  adj_readers U := adj_atUnit_readerWord hL U
  actM_readers e U _ hx := actM_readers_fused hL e.1 U hx.1.1
  trace_actM e U _ _ hU hy hx := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hU
    exact trace_actM_fused hL (trmBelow_some hL.hclose hj) hy hx
  gap _ Lw _ M Rw _ htr hy := gap_fused hL Lw M Rw (trmBelow_some hL.hclose htr) hy
  red _ Lw _ M Rw _ htr hx := red_fused hL Lw M Rw (trmBelow_some hL.hclose htr) hx

end Instance

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
