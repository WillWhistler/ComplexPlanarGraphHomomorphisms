module

public import SymPlGH.Evaluation.Odd.Record.HullDensities

@[expose] public section

attribute [local simp] Function.swap

/-!
# The marginals of a block form at an atom are normalized projection states

See Section 15.

At an atom, a closed neutral map is a multiple of the cut identity (`exists_eq_smul_ocut_oid`), by the faithful reading.
The diagrams over the whole letters are physical with their adjoints (`Diag.opinAdj_phys`), so a diagram after an
actual state is actual (`ocomp_phys_mem_actDiag`). A state whose operator `P` satisfies `P P = P`, `tr P = 1` and
`tr (P^† P) = 1` is a normalized projection state (`normProj_of_op`). For an actual state whose operator is `c F F^*`,
`F` a product of homogeneous blocks with `‖F‖² = 1`, the marginal diagram at a block after `c⁻¹ x` is a normalized
projection state whose stored column reads the marginal of `F F^*` (`exists_normProj_marginal`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteUnit)

/-! ### Rank-one operators -/

section RankOne

variable {ι : Type} [Fintype ι]

/-- The squared norm of a vector is real. -/
theorem star_sum_star_mul_self (β : ι → ℂ) : star (∑ s, star (β s) * β s) = ∑ s, star (β s) * β s := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_mul', star_star, mul_comm]

/-- **A multiple of the projection on a vector is idempotent** when the multiple is the inverse squared norm. -/
theorem smul_vecMulVec_mul_self (r : ℂ) (β : ι → ℂ) (h : r * ∑ s, star (β s) * β s = 1) :
    (r • vecMulVec β (star β)) * (r • vecMulVec β (star β)) = r • vecMulVec β (star β) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  calc ∑ k, r * (β i * star (β k)) * (r * (β k * star (β j)))
      = r * (β i * star (β j)) * (r * ∑ k, star (β k) * β k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = r * (β i * star (β j)) := by rw [h, mul_one]

/-- The trace of a multiple of the projection on a vector is the multiple of its squared norm. -/
theorem trace_smul_vecMulVec (r : ℂ) (β : ι → ℂ) :
    (r • vecMulVec β (star β)).trace = r * ∑ s, star (β s) * β s := by
  rw [Matrix.trace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by
    simp only [Matrix.diag, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    ring

/-- The pairing of a multiple of the projection on a vector with itself. -/
theorem trace_conjTranspose_smul_vecMulVec (r : ℂ) (β : ι → ℂ) :
    ((r • vecMulVec β (star β))ᴴ * (r • vecMulVec β (star β))).trace =
      star r * r * (∑ s, star (β s) * β s) * (∑ s, star (β s) * β s) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

/-- **A multiple of the projection on a vector with the inverse squared norm has unit pairing.** -/
theorem trace_conjTranspose_smul_vecMulVec_eq_one (r : ℂ) (β : ι → ℂ) (h : r * ∑ s, star (β s) * β s = 1) :
    ((r • vecMulVec β (star β))ᴴ * (r • vecMulVec β (star β))).trace = 1 := by
  have hs : star r * ∑ s, star (β s) * β s = 1 := by
    have e := congrArg star h
    rw [star_mul', star_sum_star_mul_self, star_one] at e
    exact e
  rw [trace_conjTranspose_smul_vecMulVec]
  calc star r * r * (∑ s, star (β s) * β s) * (∑ s, star (β s) * β s)
      = (star r * ∑ s, star (β s) * β s) * (r * ∑ s, star (β s) * β s) := by ring
    _ = 1 := by rw [hs, h, one_mul]

end RankOne

/-- The operator of a multiple of site coordinates is the multiple of the operator. -/
theorem opOf_smul_sites {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} (U : List (Fin np)) (μ : ℂ)
    (M : SiteMatrix ℂ (pieceSites spin parity) [] U) : opOf U (μ • M) = μ • opOf U M := by
  ext s s'
  simp only [opOf, Matrix.smul_apply, smul_eq_mul]
  ring

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### Closed states at an atom -/

section Closed

variable {p : ℕ} {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

/-- Two site matrices of the empty words agree when their only entries agree. -/
theorem siteMatrix_nil_ext {A B : SiteMatrix ℂ (pieceSites sp par) [] []} (h : A () () = B () ()) : A = B := by
  ext x y
  exact h

/-- **A closed state at an atom is a multiple of the cut identity** (Lemma 15.17; the closed
diagrams act at a component by scalars): in a reading at the atom, faithful on the neutral maps there, a neutral map
`f` of the empty word cut by the atom is `c 1_k` for some `c` of the field. -/
theorem exists_eq_smul_ocut_oid (hW : W.Laws) {k : W.Atom} {ρ : W.AtomReading ty sp par k} (hρ : ρ.Laws)
    {f : R.OMap [] []} (hf : W.NeutralAt k (U := []) (U' := []) f) :
    ∃ c : L.K, f = c • ocut R k.1 (oid laws []) := by
  classical
  -- the maps of the empty word of pieces
  obtain ⟨f', hff⟩ : ∃ f' : R.OMap (W.wword (([] : List (Fin p)).map ty)) (W.wword (([] : List (Fin p)).map ty)),
      f' = f := ⟨f, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : R.OMap (W.wword (([] : List (Fin p)).map ty)) (W.wword (([] : List (Fin p)).map ty)),
      o = ocut R k.1 (oid laws []) := ⟨_, rfl⟩
  have hfN : W.NeutralAt k f' := by
    rw [hff]
    exact hf
  have hoN : W.NeutralAt k o := by
    rw [ho]
    exact ⟨neutralMap_ocut hW k.2.1 (neutralMap_oid_nil hW), ocut_ocut_atom k _⟩
  have ho1 : ρ.omega [] [] (cplx o) = 1 := by
    rw [ho]
    exact hρ.omega_id []
  suffices h : ∃ c : L.K, f' = c • o by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hff.symm.trans (hc.trans (congrArg (c • ·) ho))⟩
  by_cases hfo : f' = o
  · exact ⟨1, by rw [hfo, one_smul]⟩
  have hne : o ≠ 0 := by
    rw [ho]
    exact VerificationInput.ocut_oid_nil_ne_zero (laws := laws) k.2.2.2.2.1
  obtain ⟨i, j, hij⟩ : ∃ i j, o i j ≠ 0 := by
    by_contra h
    refine hne (Matrix.ext fun i j => ?_)
    by_contra hij
    exact h ⟨i, j, hij⟩
  -- the reading of `f` is a multiple of the reading of the cut identity
  have hfa : ρ.omega [] [] (cplx f') = ρ.omega [] [] (cplx f') () () • ρ.omega [] [] (cplx o) := by
    rw [ho1]
    apply siteMatrix_nil_ext
    simp
  obtain ⟨z, hz1, hz2⟩ : ∃ z : R.OMap (W.wword (([] : List (Fin p)).map ty))
      (W.wword (([] : List (Fin p)).map ty)) → ℂ, z f' = 1 ∧ z o = -ρ.omega [] [] (cplx f') () () :=
    ⟨fun g => if g = f' then 1 else -ρ.omega [] [] (cplx f') () (), ite_eq_left rfl, ite_eq_right (Ne.symm hfo)⟩
  have hsum := hρ.omega_faithful {f', o} z
    (by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hfN
      · rw [Finset.mem_singleton.mp hg]
        exact hoN)
    (by rw [Finset.sum_pair hfo, hz1, hz2, one_smul, neg_smul, ← hfa, add_neg_cancel])
  rw [Finset.sum_pair hfo, hz1, hz2, one_smul, neg_smul, add_neg_eq_zero] at hsum
  have hoij : L.complexEmbedding (o i j) ≠ 0 := (map_ne_zero _).mpr hij
  have hij' := congrFun (congrFun hsum i) j
  simp only [cplx, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij'
  refine ⟨f' i j / o i j, ?_⟩
  ext i' j'
  have h' := congrFun (congrFun hsum i') j'
  simp only [cplx, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h'
  apply L.complexEmbedding.injective
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_div₀, h', hij']
  field_simp

end Closed

/-! ### Diagrams after actual states -/

section Actual

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- The range projection of a word of whole letters is physical. -/
theorem opinHolds_projWord_of_actual (hA : W.Actual CL X Ch) : ∀ U : List W.T, OPinHolds CL X (W.projWord U)
  | [] => opinHolds_oid []
  | t :: U => opinHolds_ocast _ _ (opinHolds_otensor (hA.proj t) (opinHolds_projWord_of_actual hA U))

/-- **The diagrams over the whole letters are physical with their adjoints**: their readings at the unit are
composites, tensor products and adjoints of the range projections, products, units and crossings of the whole letters,
all physical with their adjoints. -/
theorem Diag.opinAdj_phys {rd' : R.PieceReaders base} {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch') (hW : W.Laws)
    {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} :
    ∀ {U V : List (Fin p)} (d : Diag (readingGens Ch.ty sp par) U V), OPinAdj CL X (d.phys R.unit)
  | _, _, .id U => by
    show OPinAdj CL X (ocut R R.unit (W.projWord (U.map Ch.ty)))
    rw [ocut_unit laws]
    exact OPinAdj.of_selfAdj (opinHolds_projWord_of_actual hA _) (oadj_projWord hW _)
  | _, _, .mul a => by
    show OPinAdj CL X (ocut R R.unit (ocast R (wword_pair _ _).symm (wword_single _).symm (W.mul (Ch.ty a))))
    rw [ocut_unit laws]
    exact OPinAdj.ocast _ _ ⟨hA.mul _, hA.mul_adj _⟩
  | _, _, .unit a => by
    show OPinAdj CL X (ocut R R.unit (ocast R rfl (wword_single _).symm (W.unit (Ch.ty a))))
    rw [ocut_unit laws]
    exact OPinAdj.ocast _ _ ⟨hA.unit _, hA.unit_adj _⟩
  | _, _, .symm a c => by
    show OPinAdj CL X (ocut R R.unit (ocast R (wword_pair _ _).symm (wword_pair _ _).symm
      (W.cross (Ch.ty a) (Ch.ty c))))
    rw [ocut_unit laws]
    exact OPinAdj.ocast _ _ ⟨hA.cross _ _, hA.cross_adj _ _⟩
  | _, _, .gen k => k.elim
  | _, _, .comp g f => (Diag.opinAdj_phys hA hW g).ocomp (Diag.opinAdj_phys hA hW f)
  | _, _, .tensor f g => OPinAdj.ocast _ _ ((Diag.opinAdj_phys hA hW f).otensor (Diag.opinAdj_phys hA hW g)
      (obimod_phys hW readingGens_laws (R.isCentral_unit laws) f)
      (obimod_phys hW readingGens_laws (R.isCentral_unit laws) g))
  | _, _, .adj f => (Diag.opinAdj_phys hA hW f).oadj (obimod_phys hW readingGens_laws (R.isCentral_unit laws) f).1

/-- **A diagram after an actual state is actual**: it is the cut of the reading of the diagram at the unit after the
physical map of the state. -/
theorem ocomp_phys_mem_actDiag {rd' : R.PieceReaders base} {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch')
    (hW : W.Laws) {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}
    {e : W.Atom} {U V : List (Fin p)} (d : Diag (readingGens Ch.ty sp par) U V)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : x ∈ W.actDiag CL X e.1 [] (U.map Ch.ty)) :
    ocomp laws (d.phys e.1) x ∈ W.actDiag CL X e.1 [] (V.map Ch.ty) := by
  obtain ⟨hxN, T, hT, hTb, hxT⟩ := hx
  have hec : R.IsCentral e.1 := e.2.1.1
  have hg := obimod_phys hW readingGens_laws hec d
  have hg1 := obimod_phys hW readingGens_laws (R.isCentral_unit laws) d
  have hcut : d.phys e.1 = ocut R e.1 (d.phys R.unit) := phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 d
  refine ⟨neutralMap_ocomp hW hxN (neutralAt_phys (e := e) hW d).1, ocomp laws (d.phys R.unit) T,
    opinHolds_ocomp (Diag.opinAdj_phys hA hW d).1 hT, obimod_ocomp hg1 hTb, ?_⟩
  exact (congrArg (ocomp laws (d.phys e.1)) hxT).trans ((ocomp_ocut_right laws hec _ _ hg.1 hg.2.1).trans
    ((congrArg (fun g => ocut R e.1 (ocomp laws g T)) hcut).trans
      ((congrArg (ocut R e.1) (ocut_ocomp laws _ _ _).symm).trans (ocut_ocut_atom e _))))

/-- A multiple of an actual neutral diagram is one. -/
theorem smul_mem_actDiag {e : R.Reg → L.K} {U U' : List W.T} (c : L.K) {f : R.OMap (W.wword U) (W.wword U')}
    (hf : f ∈ W.actDiag CL X e U U') : c • f ∈ W.actDiag CL X e U U' := by
  obtain ⟨hfN, T, hT, hTb, rfl⟩ := hf
  exact ⟨neutralMap_smul c hfN, c • T, opinHolds_smul c hT, obimod_smul c hTb, (ocut_smul _ _ _).symm⟩

/-! ### Normalized projection states read off their operators -/

variable {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e}

/-- **The reading of the unit trace of a state is the trace of its operator.** -/
theorem omega_unitTrace (hW : W.Laws) (hρ : ρ.Laws) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hxN : W.NeutralAt e (U := []) x) :
    ρ.omega [] [] (cplx (ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x)) () () = (ρ.op M x).trace := by
  have hub := W.obimod_unitWord hW (M.map Ch.ty)
  have huN : W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord (M.map Ch.ty))) :=
    ⟨neutralMap_ocut hW e.2.1 (W.neutralMap_unitWord hW _), ocut_ocut_atom e _⟩
  have hadj : oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))) =
      ocut R e.1 (oadj laws (W.unitWord (M.map Ch.ty))) :=
    (oadj_ocut laws e.2.1.1 _ hub.2.1).trans (congrArg (fun z => ocut R z (oadj laws _)) e.2.2.1)
  have hgN : W.NeutralAt e (U' := []) (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) :=
    ⟨W.neutralMap_oadj hW huN.1, hadj ▸ ocut_ocut_atom e _⟩
  have hua := obimod_oadj laws hub
  have hec : R.IsCentral e.1 := e.2.1.1
  have hxe : ocut R e.1 x = x := hxN.2
  have hcomp : ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x =
      ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) x :=
    calc ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x
        = ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) (ocut R e.1 x) := congrArg _ hxe.symm
      _ = ocut R e.1 (ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x) :=
        ocomp_ocut_right laws hec _ _ hua.1 hua.2.1
      _ = ocomp laws (ocut R e.1 (oadj laws (W.unitWord (M.map Ch.ty)))) x := ocut_ocomp laws _ _ _
      _ = ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) x :=
        congrArg (fun g => ocomp laws g x) hadj.symm
  have h1 : ρ.omega [] [] (cplx (ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) x)) =
      ρ.omega M [] (cplx (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))))) * ρ.omega [] M (cplx x) :=
    hρ.omega_comp (U := []) (V := M) (X := []) x _ hxN hgN
  have h2 : ρ.omega M [] (cplx (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))))) =
      siteAdj (starRingEnd ℂ) (ρ.omega [] M (cplx (ocut R e.1 (W.unitWord (M.map Ch.ty))))) :=
    hρ.omega_adj (U := []) (V := M) _ huN
  have key : ρ.omega [] [] (cplx (ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x)) =
      siteAdj (starRingEnd ℂ) (VerificationData.opCoordsOf par M 1) *
        VerificationData.opCoordsOf par M (ρ.op M x) :=
    (congrArg (fun F => ρ.omega [] [] (cplx F)) hcomp).trans (h1.trans (congrArg₂ (· * ·)
      (h2.trans (congrArg (siteAdj (starRingEnd ℂ)) (omega_unitWord hW hρ M))) (ρ.opCoords_op M x).symm))
  refine (congrFun (congrFun key ()) ()).trans ((siteAdj_opCoordsOf_mul par M 1 (ρ.op M x)).trans ?_)
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.one_apply]

/-- **The reading of the pairing of a state with itself is the pairing of its operator.** -/
theorem omega_normPair (hW : W.Laws) (hρ : ρ.Laws) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hxN : W.NeutralAt e (U := []) x) :
    ρ.omega [] [] (cplx (ocomp laws (oadj laws x) x)) () () = ((ρ.op M x)ᴴ * ρ.op M x).trace := by
  have hadj : oadj laws x = ocut R e.1 (oadj laws x) :=
    (congrArg (oadj laws) hxN.2.symm).trans ((oadj_ocut laws e.2.1.1 x hxN.1.1.2.1).trans
      (congrArg (fun z => ocut R z (oadj laws x)) e.2.2.1))
  have hgN : W.NeutralAt e (U' := []) (oadj laws x) := ⟨W.neutralMap_oadj hW hxN.1, hadj.symm⟩
  have h1 : ρ.omega [] [] (cplx (ocomp laws (oadj laws x) x)) =
      ρ.omega M [] (cplx (oadj laws x)) * ρ.omega [] M (cplx x) :=
    hρ.omega_comp (U := []) (V := M) (X := []) x _ hxN hgN
  have h2 : ρ.omega M [] (cplx (oadj laws x)) = siteAdj (starRingEnd ℂ) (ρ.omega [] M (cplx x)) :=
    hρ.omega_adj (U := []) (V := M) _ hxN
  have key : ρ.omega [] [] (cplx (ocomp laws (oadj laws x) x)) =
      siteAdj (starRingEnd ℂ) (VerificationData.opCoordsOf par M (ρ.op M x)) *
        VerificationData.opCoordsOf par M (ρ.op M x) :=
    h1.trans (congrArg₂ (· * ·) (h2.trans (congrArg (siteAdj (starRingEnd ℂ)) (ρ.opCoords_op M x).symm))
      (ρ.opCoords_op M x).symm)
  refine (congrFun (congrFun key ()) ()).trans ((siteAdj_opCoordsOf_mul par M _ _).trans ?_)
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **A state with an idempotent operator of unit trace and unit pairing is a normalized projection state**
(Section 15): the reading is faithful on the states at the atom, so the product, the unit trace and the pairing of
the state are read off its operator `P` from `P P = P`, `tr P = 1` and `tr (P^† P) = 1`. -/
theorem normProj_of_op (hW : W.Laws) (hρ : ρ.Laws) {M : List (Fin p)} {y : R.OMap [] (W.wword (M.map Ch.ty))}
    (hy : y ∈ W.actDiag CL X e.1 [] (M.map Ch.ty)) (hPP : ρ.op M y * ρ.op M y = ρ.op M y)
    (htr : (ρ.op M y).trace = 1) (hn : ((ρ.op M y)ᴴ * ρ.op M y).trace = 1) :
    W.NormProj CL X Ch e M y := by
  have hyN : W.NeutralAt e (U := []) y := ⟨hy.1, ocut_of_mem_actDiag hy⟩
  have h1N : W.NeutralAt e (U := []) (U' := []) (ocut R e.1 (oid laws [])) :=
    ⟨neutralMap_ocut hW e.2.1 (neutralMap_oid_nil hW), ocut_ocut_atom e _⟩
  refine ⟨hy, ?_, ?_, ?_⟩
  · exact AtomReading.op_injective hρ M (neutralAt_stateMul hW M hyN hyN) hyN
      (by rw [ρ.op_stateMul hW hρ M hyN hyN, hPP])
  · have hua := obimod_oadj laws (W.obimod_unitWord hW (M.map Ch.ty))
    have huN : W.NeutralAt e (U := []) (U' := []) (ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) y) :=
      ⟨neutralMap_ocomp hW hyN.1 (W.neutralMap_oadj hW (W.neutralMap_unitWord hW _)),
        (ocomp_ocut_right laws e.2.1.1 _ _ hua.1 hua.2.1).symm.trans (congrArg _ hyN.2)⟩
    refine hρ.omega_injective (U := []) (V := []) huN h1N (siteMatrix_nil_ext ?_)
    exact (omega_unitTrace hW hρ hyN).trans (htr.trans
      ((congrFun (congrFun (omega_cutOne hρ) ()) ()).trans (Matrix.one_apply_eq _)).symm)
  · have hya := obimod_oadj laws hyN.1.1
    have hnN : W.NeutralAt e (U := []) (U' := []) (ocomp laws (oadj laws y) y) :=
      ⟨neutralMap_ocomp hW hyN.1 (W.neutralMap_oadj hW hyN.1),
        (ocomp_ocut_right laws e.2.1.1 _ _ hya.1 hya.2.1).symm.trans (congrArg _ hyN.2)⟩
    refine hρ.omega_injective (U := []) (V := []) hnN h1N (siteMatrix_nil_ext ?_)
    exact (omega_normPair hW hρ hyN).trans (hn.trans
      ((congrFun (congrFun (omega_cutOne hρ) ()) ()).trans (Matrix.one_apply_eq _)).symm)

end Actual

/-! ### The marginals of a block form -/

section Marginal

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {V : VerShared R laws} {proj : R.LetterProjections
V.base}
  {pass : R.Passages V.base}
  {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

open HullProduct in
/-- **The marginal of a block form at a block is a normalized projection state** (Theorem 15.20;
each block density is the marginal of the actual whole density taken by the neutral units): at an atom, for an
actual state `x` of a word `U` whose operator is `c F F^*`, `c ≠ 0` of the field and `F` a product of homogeneous
blocks at a built family of groups with `‖F‖² = 1`, the marginal diagram at the group of a block after `c⁻¹ x` is a
normalized projection state `y` of the letters of the group, and the marginal of the density of `F` there is `‖F‖²`
times the density of the stored column of `y`. -/
theorem exists_normProj_marginal {rd : SymPlGH.Evaluation.Odd.Record.RecordDatum.PieceReaders V.base} {pass : SymPlGH.Evaluation.Odd.Record.RecordDatum.Passages V.base} {Ch : W.LocalCharts rd} (hA : W.CarriesActual CL X Ch) (hW : W.Laws) {P : Fin V.pieces → ℕ → ZMod 2}
    {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin P e} (hρ : ρ.Laws) (hP : P = V.parity)
    (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : x ∈ W.actDiag CL X e.1 [] (U.map Ch.ty))
    {c : L.K} (hc : c ≠ 0) (F : List ℕ → ℂ)
    (hxF : ρ.op U x = L.complexEmbedding c •
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)))
    (hF1 : nsq V.spin U F = 1) (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1)
    (hF : ∀ s : WordIdx V.spin U, F (wordIdxNats s) = blkProd (wordProfile V.parity U) bl (wordIdxNats s))
    {b : (List ℕ → ℂ) × List ℕ} (hb : b ∈ bl) :
    ∃ y, W.NormProj CL X Ch e (maskW (V.gensWith proj pass) U (maskOf U.length b.2)) y ∧
      (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length b.2)).omega *
          spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
        nsq V.spin U F • spinorDensity (spin := V.spin) (parity := V.parity)
          (maskW (V.gensWith proj pass) U (maskOf U.length b.2))
          (W.storedCol Ch ρ (maskW (V.gensWith proj pass) U (maskOf U.length b.2)) y) := by
  subst hP
  obtain ⟨_, _, hU⟩ := hA.whole
  obtain ⟨bl₁, bl₂, rfl⟩ := List.append_of_mem hb
  have hxN : W.NeutralAt e (U := []) x := ⟨hx.1, ocut_of_mem_actDiag hx⟩
  have hx'N : W.NeutralAt e (U := []) (c⁻¹ • x) :=
    ⟨neutralMap_smul _ hxN.1, (ocut_smul _ _ _).trans (congrArg (c⁻¹ • ·) hxN.2)⟩
  have hc' : L.complexEmbedding c ≠ 0 := fun h0 => hc ((map_eq_zero L.complexEmbedding).mp h0)
  -- the reading of the normalized state is the density of `F`
  have hop' : ρ.op U (c⁻¹ • x) =
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)) := by
    rw [AtomReading.op_smul, hxF, smul_smul, map_inv₀, inv_mul_cancel₀ hc', one_smul]
  have hω' : ρ.omega [] U (cplx (c⁻¹ • x)) =
      spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) := by
    rw [← ρ.opCoords_op U _, hop', ← VerificationData.spinorDensity_eq_opCoordsOf]
  -- the reading of the marginal
  set M := maskW (V.gensWith proj pass) U (maskOf U.length b.2) with hM
  set D := Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length b.2) with hD
  have hωy : ρ.omega [] M (cplx (ocomp laws (D.phys e.1) (c⁻¹ • x))) =
      (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length b.2)).omega *
        spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) :=
    (hρ.omega_comp (U := []) (V := U) (X := M) _ _ hx'N (neutralAt_phys hW D)).trans
      (congrArg₂ (· * ·) ((AtomReading.omega_phys hW hρ D).trans
        (omega_maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length b.2))) hω')
  -- the marginal is a multiple of the density of the block
  have hFfun : (fun s : WordIdx V.spin U => F (wordIdxNats s)) =
      fun s => blkProd (wordProfile V.parity U) (bl₁ ++ b :: bl₂) (wordIdxNats s) := funext hF
  have hblk : (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length b.2)).omega *
      spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
        ((bl₁ ++ bl₂).map fun B => nsq V.spin (lettersAt (G := V.gensWith proj pass) U B.2) B.1).prod •
          spinorDensity (spin := V.spin) (parity := V.parity) M (fun t => b.1 (wordIdxNats t)) := by
    rw [hFfun]
    exact maskD_density_blkProd (G := V.gensWith proj pass) V.spin_pos hB U rfl bl₁ bl₂ b hbl hhom
  set r := ((bl₁ ++ bl₂).map fun B => nsq V.spin (lettersAt (G := V.gensWith proj pass) U B.2) B.1).prod
    with hr_def
  -- the multiple is the inverse squared norm of the block
  have hr : r * ∑ t : WordIdx V.spin M, Star.star (b.1 (wordIdxNats t)) * b.1 (wordIdxNats t) = 1 := by
    have h := congrArg (trS (G := V.gensWith proj pass) M) hblk
    rw [trS_maskD_spinorDensity, trS_smul, trS_spinorDensity, hF1] at h
    exact h.symm
  -- the operator of the marginal state
  have hopy : ρ.op M (ocomp laws (D.phys e.1) (c⁻¹ • x)) =
      r • vecMulVec (fun t : WordIdx V.spin M => b.1 (wordIdxNats t))
        (Star.star fun t : WordIdx V.spin M => b.1 (wordIdxNats t)) := by
    refine (congrArg (opOf M) (hωy.trans hblk)).trans ?_
    rw [opOf_smul_sites, VerificationData.spinorDensity_eq_opCoordsOf, opOf_opCoordsOf]
  have hy : ocomp laws (D.phys e.1) (c⁻¹ • x) ∈ W.actDiag CL X e.1 [] (M.map Ch.ty) :=
    ocomp_phys_mem_actDiag hU hW D (smul_mem_actDiag c⁻¹ hx)
  have hNP : W.NormProj CL X Ch e M (ocomp laws (D.phys e.1) (c⁻¹ • x)) := by
    refine normProj_of_op hW hρ hy ?_ ?_ ?_
    · rw [hopy]
      exact smul_vecMulVec_mul_self r _ hr
    · rw [hopy, trace_smul_vecMulVec]
      exact hr
    · rw [hopy]
      exact trace_conjTranspose_smul_vecMulVec_eq_one r _ hr
  refine ⟨_, hNP, ?_⟩
  have hsc := (op_normProj hW hρ hNP).1
  calc (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length b.2)).omega *
        spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s))
      = ρ.omega [] M (cplx (ocomp laws (D.phys e.1) (c⁻¹ • x))) := hωy.symm
    _ = VerificationData.opCoordsOf V.parity M (ρ.op M (ocomp laws (D.phys e.1) (c⁻¹ • x))) :=
      (ρ.opCoords_op M _).symm
    _ = VerificationData.opCoordsOf V.parity M (vecMulVec (W.storedCol Ch ρ M (ocomp laws (D.phys e.1) (c⁻¹ • x)))
          (Star.star (W.storedCol Ch ρ M (ocomp laws (D.phys e.1) (c⁻¹ • x))))) := congrArg _ hsc
    _ = spinorDensity (spin := V.spin) (parity := V.parity) M
          (W.storedCol Ch ρ M (ocomp laws (D.phys e.1) (c⁻¹ • x))) :=
      (VerificationData.spinorDensity_eq_opCoordsOf M _).symm
    _ = nsq V.spin U F • spinorDensity (spin := V.spin) (parity := V.parity) M
          (W.storedCol Ch ρ M (ocomp laws (D.phys e.1) (c⁻¹ • x))) := by rw [hF1, one_smul]

end Marginal

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
