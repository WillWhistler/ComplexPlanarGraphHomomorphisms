module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictionary
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingMul
public import SymPlGH.Evaluation.Odd.Record.BlockIndexDensities

@[expose] public section

attribute [local simp] Function.swap

/-!
# The table of stored blocks of the whole lifts

Theorem 15.20 (the block densities are the marginals of the actual whole density: actual
normalized projection states on finitely many rays, each stored once with its normalized representative),
Lemma 15.24 (one common index set, each block tagged by its member; the transport lookups),
Lemma 15.17 (the reading of the neutral maps at an atom), Lemma 17.24 (finitely many rays).

A normalized projection state at an atom (`WholeLifts.NormProj`) is an actual neutral state of a word of pieces, cut
by the atom, idempotent for the product of states, of unit trace and unit norm. They are finitely many
(`normProj_finite`), and the transport along a path keeps them under the laws of the transport on states when the
readers and charts carry the actual neutral diagrams (`TransportStateLaws`, `CarriesActual`,
`normProj_transportPath`). In a reading at the atom the operator of such a state is the projection on its stored
column, a homogeneous unit vector (`op_normProj`).

A table of stored blocks over a family of atoms (`WholeLifts.StoredTable`) lists every normalized projection state at
an atom of the family on a word within a bound, once, with the stored column of its reading at its member as
coefficients; it exists when the readings at the atoms of the family are lawful (`exists_storedTable`), and the full
table is the table over the family of all atoms. Transported states reaching an atom of the family are stored rays
(`StoredTable.op_transportPath`), a ray is stored once (`StoredTable.eq_of_ray`), and the transport through a piece to
an atom of the family is looked up in the table (`StoredTable.lookup`, `StoredTable.lookup_spec`). The normalized bend
of a returning cap is a normalized projection state (`normProj_of_bendDensity`).

The table gives the further generators of the neutral category at a verification datum (`StoredTable.genData`,
`StoredTable.genDataAt`), read at their members as the densities of their coefficients (`StoredTable.omega_state`,
`StoredTable.omega_ocut_state`); the block fields of the datum, the stored blocks followed by one zero block for every
word within the bound (`StoredTable.fitCount`, `fitSites`, `fitCoeff`, `fitLookup`, `fitCoeff_homogeneous`); the
stored block of a normalized projection state (`StoredTable.block_of_normProj`); and the stored block reading a
marginal that is the density of the stored column of a normalized projection state
(`StoredTable.isMarginalBlock_of_margActual`, from `VerificationData.isMarginalBlock_of_marginal`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteUnit parityOp sgn wordParity siteParity
  siteAppendEquiv)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws) {q : ℕ}
  (CL : RecordCodeLegs R laws q) (X : LegGens R q) {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} (Ch : W.LocalCharts rd)

/-- **A normalized projection state at an atom** (Section 15): an actual neutral state of the whole word of a word
of pieces, cut by the atom, that is an idempotent of the word algebra with unit trace `u^† x = 1_e` and unit norm
`x^† x = 1_e`. -/
def NormProj (e : W.Atom) (M : List (Fin p)) (x : R.OMap [] (W.wword (M.map Ch.ty))) : Prop :=
  x ∈ W.actDiag CL X e.1 [] (M.map Ch.ty) ∧ W.stateMul (M.map Ch.ty) x x = x ∧
    ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x = ocut R e.1 (oid laws []) ∧
    ocomp laws (oadj laws x) x = ocut R e.1 (oid laws [])

/-- **The laws of the transport on states**: along a path from `e` to the atom `k` it reaches, the transport of a
neutral state at `k` is neutral at `e`, and it carries products of states, the unit trace, the norm pairing and the
unit at `k` to those at `e`. -/
structure TransportStateLaws : Prop where
  neutral : ∀ (L : List (Fin p)) {e k : W.Atom}, W.trm rd e L = some k → ∀ {U : List W.T} {x : R.OMap [] (W.wword U)},
    W.NeutralAt k (U := []) x → W.NeutralAt e (U := []) (W.transportPath Ch (U := []) L x)
  stateMul : ∀ (L : List (Fin p)) {e k : W.Atom}, W.trm rd e L = some k → ∀ {U : List W.T}
    {x y : R.OMap [] (W.wword U)}, W.NeutralAt k (U := []) x → W.NeutralAt k (U := []) y →
      W.transportPath Ch (U := []) L (W.stateMul U x y) =
        W.stateMul U (W.transportPath Ch (U := []) L x) (W.transportPath Ch (U := []) L y)
  unitTrace : ∀ (L : List (Fin p)) {e k : W.Atom}, W.trm rd e L = some k → ∀ {U : List W.T}
    {x : R.OMap [] (W.wword U)}, W.NeutralAt k (U := []) x →
      ocomp laws (oadj laws (W.unitWord U)) (W.transportPath Ch (U := []) L x) =
        W.transportPath Ch (U := []) (U' := []) L (ocomp laws (oadj laws (W.unitWord U)) x)
  pairing : ∀ (L : List (Fin p)) {e k : W.Atom}, W.trm rd e L = some k → ∀ {U : List W.T}
    {x y : R.OMap [] (W.wword U)}, W.NeutralAt k (U := []) x → W.NeutralAt k (U := []) y →
      ocomp laws (oadj laws (W.transportPath Ch (U := []) L x)) (W.transportPath Ch (U := []) L y) =
        W.transportPath Ch (U := []) (U' := []) L (ocomp laws (oadj laws x) y)
  cutUnit : ∀ (L : List (Fin p)) {e k : W.Atom}, W.trm rd e L = some k →
    W.transportPath Ch (U := []) (U' := []) L (ocut R k.1 (oid laws [])) = ocut R e.1 (oid laws [])

/-- **The cut bent densities of a state are cuts of physical maps** (Lemma 17.24): at every atom the cut of the bent
density `bend_U(v v^*)` of the state `v` is the cut of a physical bimodule map. -/
def BendActual (U : List (Fin p)) (v : R.OMap [] (U.map base)) : Prop :=
  ∀ e : W.Atom, ∃ T : R.OMap (W.wword []) (W.wword (U.map Ch.ty)), OPinHolds CL X T ∧ R.OBimod laws T ∧
    ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))) = ocut R e.1 T

/-- **The readers and charts carry the actual neutral diagrams** (Lemmas 13.28 and 15.17): under the laws of the
whole lifts, the readers and the charts, the transport along a path of pieces and its inverse keep the actual neutral
diagrams they keep neutral; the cut bent densities of the reader state `Θ_U w` of a physical state `w` with a bimodule
density are cuts of physical maps; and the whole lifts are actual with some readers and charts of the pieces. Actual
readers and charts carry them, and so do the readers and charts cut by a scalar passing their letters from actual ones.
-/
structure CarriesActual : Prop where
  transport : W.Laws → (∀ a, R.OBimod laws (rd a)) → (∀ a, oadj laws (rd a) = rd a) →
    ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, f ∈ W.actDiag CL X k.1 U U' →
        W.NeutralMap (W.transportPath Ch Lw f) → W.transportPath Ch Lw f ∈ W.actDiag CL X e.1 U U'
  transportInv : W.Laws → (∀ a, R.OBimod laws (rd a)) → (∀ a, oadj laws (rd a) = rd a) →
    ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k → ∀ {U U' : List W.T}
      {g : R.OMap (W.wword U) (W.wword U')}, g ∈ W.actDiag CL X e.1 U U' →
        W.NeutralMap (W.transportPathInv Ch Lw g) → W.transportPathInv Ch Lw g ∈ W.actDiag CL X k.1 U U'
  bend : W.Laws → Ch.Laws → (∀ a, R.OBimod laws (rd a)) → (∀ a, oadj laws (rd a) = rd a) →
    ∀ (U : List (Fin p)) {w : R.OMap [] (U.map base)}, OPinAdj CL X w →
      R.OBimod laws (ocomp laws w (oadj laws w)) → W.BendActual CL X Ch U (ocomp laws (readerWord laws rd U) w)
  whole : ∃ (rd' : R.PieceReaders base) (Ch' : W.LocalCharts rd'), W.Actual CL X Ch'

variable {W CL X Ch}

/-- An actual neutral diagram at an atom is cut by it. -/
theorem ocut_of_mem_actDiag {e : W.Atom} {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : f ∈ W.actDiag CL X e.1 U U') : ocut R e.1 f = f := by
  obtain ⟨-, T, -, -, rfl⟩ := hf
  rw [ocut_ocut laws, e.2.2.2.1]

/-- A normal projection at an atom is neutral there. -/
theorem NormProj.neutralAt {e : W.Atom} {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hx : W.NormProj CL X Ch e M x) : W.NeutralAt e (U := []) x :=
  ⟨hx.1.1, ocut_of_mem_actDiag hx.1⟩

/-- **The normalized projection states at an atom are finitely many** (Lemma 13.28 and Theorem 15.20). -/
theorem normProj_finite {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (e : W.Atom) (M : List (Fin p)) :
    {x | W.NormProj CL X Ch e M x}.Finite :=
  (normTrace_finite W CL X C top finite hX e (M.map Ch.ty)).subset fun _ hx => ⟨hx.1, hx.2.2.1⟩

/-- **The transport of a normalized projection state is one** (Theorem 15.20: the transported projections are the
projections of the reading at the new member; the actual diagrams are closed under the transport). -/
theorem normProj_transportPath (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hT : W.TransportStateLaws Ch) (L : List (Fin p)) {e k : W.Atom}
    (hek : W.trm rd e L = some k) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hx : W.NormProj CL X Ch k M x) : W.NormProj CL X Ch e M (W.transportPath Ch (U := []) L x) := by
  have hxN := hx.neutralAt
  refine ⟨hA.transport hW hrdb hrdadj L hek hx.1 (hT.neutral L hek hxN).1, ?_, ?_, ?_⟩
  · rw [← hT.stateMul L hek hxN hxN, hx.2.1]
  · exact (hT.unitTrace L hek hxN).trans
      ((congrArg (fun y => W.transportPath Ch (U := []) (U' := []) L y) hx.2.2.1).trans (hT.cutUnit L hek))
  · exact (hT.pairing L hek hxN hxN).trans
      ((congrArg (fun y => W.transportPath Ch (U := []) (U' := []) L y) hx.2.2.2).trans (hT.cutUnit L hek))

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteUnit parityOp sgn siteAppendEquiv)

/-! ### Site coordinates of operators -/

section Sites

variable {np : ℕ} {spin : Fin np → ℕ} (parity : Fin np → ℕ → ZMod 2)

/-- **The coordinates of the identity on a longer word**: the unit of the first site beside the identity. -/
theorem siteKron_siteUnit_opCoordsOf_one {𝕜 : Type} [Field 𝕜] (a : Fin np) (M : List (Fin np)) :
    siteKron (siteUnit (𝕜 := 𝕜) (S := pieceSites spin parity) a) (VerificationData.opCoordsOf parity M 1) =
      VerificationData.opCoordsOf parity (a :: M) 1 := by
  ext ⟨x, y'⟩ u
  have hA : siteAppendEquiv (pieceSites spin parity) [a] M (x, y') = ((x, ()), y') := rfl
  have hB : siteAppendEquiv (pieceSites spin parity) [] [] u = ((), ()) := rfl
  simp only [siteKron, Matrix.submatrix_apply, hA, hB, Matrix.kroneckerMap_apply, siteUnit,
    VerificationData.opCoordsOf, Matrix.of_apply, Matrix.one_apply, spinorDensity.signExp,
    spinorDensity.rowOf, spinorDensity.colOf, Prod.mk.injEq]
  by_cases h1 : x.1 = x.2
  · by_cases h2 : spinorDensity.rowOf y' = spinorDensity.colOf y'
    · have hy : Overlap.wordParity (pieceSites spin parity) y' = 0 := by
        have e := siteIdx_rowOf_colOf (parity := parity) y'
        rw [h2] at e
        rw [← e]
        exact wordParity_siteIdx_diag _
      simp [h1, h2, hy]
    · simp [h1, h2]
  · simp [h1]

/-- **The pairing of operator coordinates** is the pairing of the operators' entries. -/
theorem siteAdj_opCoordsOf_mul (M : List (Fin np)) (A B : Matrix (WordIdx spin M) (WordIdx spin M) ℂ) :
    (siteAdj (starRingEnd ℂ) (VerificationData.opCoordsOf parity M A) * VerificationData.opCoordsOf parity M B) () () =
      ∑ s, ∑ s', star (A s s') * B s s' := by
  rw [Matrix.mul_apply, ← (siteIdxEquiv (spin := spin) (parity := parity) M).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply, VerificationData.opCoordsOf, Matrix.of_apply,
    siteIdxEquiv, Equiv.coe_fn_symm_mk, rowOf_siteIdx, colOf_siteIdx, map_mul, starRingEnd_apply, star_sgn]
  calc sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) s s')) * star (A s s') *
        (sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) s s')) * B s s')
      = (sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) s s')) *
          sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) s s'))) * (star (A s s') * B s s') := by ring
    _ = star (A s s') * B s s' := by rw [sgn_mul_self_one, one_mul]

end Sites

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- The cut by a member is idempotent. -/
theorem ocut_ocut_atom (e : W.Atom) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    ocut R e.1 (ocut R e.1 f) = ocut R e.1 f :=
  (ocut_ocut laws e.1 e.1 f).trans (congrArg (fun z => ocut R z f) e.2.2.2.1)

/-- A scalar cut of a whole unit is its right cut. -/
theorem rcut_unit_eq_ocut (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z) (t : W.T) :
    rcut laws z (W.unit t) = ocut R z (W.unit t) := by
  rw [← hW.proj_unit t, rcut_ocomp hz.1 _ _ (hW.obimod_unit t), ← hz.2 t, ← ocut_ocomp]

/-- **The cut of the unit of a longer word by a member** is the tensor of the cut units. -/
theorem ocut_unitWord_cons (hW : W.Laws) (e : W.Atom) (t : W.T) (U : List W.T) :
    ocut R e.1 (W.unitWord (t :: U)) = ocast R rfl (W.wword_cons t U).symm
      (otensor laws (ocut R e.1 (W.unit t)) (ocut R e.1 (W.unitWord U))) := by
  show ocut R e.1 (ocast R rfl (W.wword_cons t U).symm (otensor laws (W.unit t) (W.unitWord U))) = _
  rw [ocut_ocast]
  congr 1
  rw [← otensor_ocut_left laws e.2.1.1, ← otensor_rcut_left laws e.2.1.1 _ _ (W.obimod_unitWord hW U).1,
    rcut_ocut laws e.2.1.1, rcut_unit_eq_ocut hW e.2.1, ocut_ocut_atom]

/-! ### The reading of states -/

variable {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e}

/-- The fibre of the cut identity of the empty word is one. -/
theorem omega_cutOne (hρ : ρ.Laws) : ρ.omega [] [] (cplx (ocut R e.1 (oid laws []))) = 1 :=
  hρ.omega_id []

/-- **The cut unit of a word is read as the identity.** -/
theorem omega_unitWord (hW : W.Laws) (hρ : ρ.Laws) : ∀ M : List (Fin p),
    ρ.omega [] M (cplx (ocut R e.1 (W.unitWord (M.map Ch.ty)))) = VerificationData.opCoordsOf par M 1
  | [] => by
    have h : ρ.omega [] [] (cplx (ocut R e.1 (W.unitWord ([].map Ch.ty)))) = 1 := hρ.omega_id []
    rw [h]
    ext y u
    simp [VerificationData.opCoordsOf, spinorDensity.signExp, sgn]
  | a :: M => by
    have hcast : ocast R rfl (W.wword_map_single Ch.ty a).symm (W.unit (Ch.ty a)) = W.unitWord [Ch.ty a] :=
      eq_of_heq ((heq_ocast _ _ _).trans (W.heq_unitWord_single hW (Ch.ty a)).symm)
    have hf : W.NeutralAt e (U := []) (ocut R e.1 (ocast R rfl (W.wword_map_single Ch.ty a).symm
        (W.unit (Ch.ty a)))) := by
      have h' : W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord [Ch.ty a])) :=
        ⟨neutralMap_ocut hW e.2.1 (W.neutralMap_unitWord hW _), ocut_ocut_atom e _⟩
      exact hcast ▸ h'
    have hg : W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord (M.map Ch.ty))) :=
      ⟨neutralMap_ocut hW e.2.1 (W.neutralMap_unitWord hW _), ocut_ocut_atom e _⟩
    have ht : ρ.omega [] (a :: M) (cplx (ocast R (W.wword_map_append_ty Ch.ty [] []).symm
        (W.wword_map_append_ty Ch.ty [a] M).symm (otensor laws (ocut R e.1 (ocast R rfl
          (W.wword_map_single Ch.ty a).symm (W.unit (Ch.ty a)))) (ocut R e.1 (W.unitWord (M.map Ch.ty)))))) =
        siteKron (ρ.omega [] [a] (cplx (ocut R e.1 (ocast R rfl (W.wword_map_single Ch.ty a).symm
          (W.unit (Ch.ty a)))))) (ρ.omega [] M (cplx (ocut R e.1 (W.unitWord (M.map Ch.ty))))) :=
      hρ.omega_tensor (U := []) (V := [a]) (U' := []) (V' := M) _ _ hf hg
    have hdecomp : ocut R e.1 (W.unitWord ((a :: M).map Ch.ty)) =
        ocast R (W.wword_map_append_ty Ch.ty [] []).symm (W.wword_map_append_ty Ch.ty [a] M).symm
          (otensor laws (ocut R e.1 (ocast R rfl (W.wword_map_single Ch.ty a).symm (W.unit (Ch.ty a))))
            (ocut R e.1 (W.unitWord (M.map Ch.ty)))) := by
      have hc : ocut R e.1 (W.unitWord ((a :: M).map Ch.ty)) = ocast R rfl (W.wword_cons (Ch.ty a) (M.map Ch.ty)).symm
          (otensor laws (ocut R e.1 (W.unit (Ch.ty a))) (ocut R e.1 (W.unitWord (M.map Ch.ty)))) :=
        ocut_unitWord_cons hW e (Ch.ty a) (M.map Ch.ty)
      apply eq_of_heq
      rw [hc]
      refine (heq_ocast _ _ _).trans ((heq_otensor rfl (W.wword_map_single Ch.ty a).symm rfl rfl ?_ HEq.rfl).trans
        (heq_ocast _ _ _).symm)
      exact (heq_ocast _ _ _).symm.trans (heq_of_eq (ocut_ocast _ _ _ _)).symm
    exact (congrArg (fun F => ρ.omega [] (a :: M) (cplx F)) hdecomp).trans (ht.trans
      ((congrArg₂ siteKron (hρ.omega_unit a) (omega_unitWord hW hρ M)).trans
        (siteKron_siteUnit_opCoordsOf_one par a M)))

/-- **The trace of the operator of a state is its unit trace.** -/
theorem trace_op (hW : W.Laws) (hρ : ρ.Laws) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hxN : W.NeutralAt e (U := []) x)
    (hu : ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) x = ocut R e.1 (oid laws [])) :
    (ρ.op M x).trace = 1 := by
  have hub := W.obimod_unitWord hW (M.map Ch.ty)
  have huN : W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord (M.map Ch.ty))) :=
    ⟨neutralMap_ocut hW e.2.1 (W.neutralMap_unitWord hW _), ocut_ocut_atom e _⟩
  have hadj : oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))) =
      ocut R e.1 (oadj laws (W.unitWord (M.map Ch.ty))) :=
    (oadj_ocut laws e.2.1.1 _ hub.2.1).trans (congrArg (fun z => ocut R z (oadj laws _)) e.2.2.1)
  have hgN : W.NeutralAt e (U' := []) (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) :=
    ⟨W.neutralMap_oadj hW huN.1, hadj ▸ ocut_ocut_atom e _⟩
  have hcomp : ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) x = ocut R e.1 (oid laws []) :=
    (congrArg (fun g => ocomp laws g x) hadj).trans ((ocut_ocomp laws _ _ _).symm.trans
      ((congrArg (ocut R e.1) hu).trans (ocut_ocut_atom e _)))
  have h1 : ρ.omega [] [] (cplx (ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) x)) =
      ρ.omega M [] (cplx (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))))) * ρ.omega [] M (cplx x) :=
    hρ.omega_comp (U := []) (V := M) (X := []) x _ hxN hgN
  have h2 : ρ.omega M [] (cplx (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))))) =
      siteAdj (starRingEnd ℂ) (ρ.omega [] M (cplx (ocut R e.1 (W.unitWord (M.map Ch.ty))))) :=
    hρ.omega_adj (U := []) (V := M) _ huN
  have key : (1 : SiteMatrix ℂ (pieceSites sp par) [] []) =
      siteAdj (starRingEnd ℂ) (VerificationData.opCoordsOf par M 1) *
        VerificationData.opCoordsOf par M (ρ.op M x) :=
    (omega_cutOne hρ).symm.trans ((congrArg (fun F => ρ.omega [] [] (cplx F)) hcomp.symm).trans
      (h1.trans (congrArg₂ (· * ·) (h2.trans (congrArg (siteAdj (starRingEnd ℂ)) (omega_unitWord hW hρ M)))
        (ρ.opCoords_op M x).symm)))
  have h3 := (congrFun (congrFun key ()) ()).trans (siteAdj_opCoordsOf_mul par M 1 (ρ.op M x))
  rw [Matrix.one_apply_eq] at h3
  rw [h3, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.one_apply]

/-- **The norm of the operator of a state is its pairing.** -/
theorem trace_conjTranspose_op_mul (hW : W.Laws) (hρ : ρ.Laws) {M : List (Fin p)}
    {x : R.OMap [] (W.wword (M.map Ch.ty))} (hxN : W.NeutralAt e (U := []) x)
    (hxx : ocomp laws (oadj laws x) x = ocut R e.1 (oid laws [])) :
    ((ρ.op M x)ᴴ * ρ.op M x).trace = 1 := by
  have hadj : oadj laws x = ocut R e.1 (oadj laws x) :=
    (congrArg (oadj laws) hxN.2.symm).trans ((oadj_ocut laws e.2.1.1 x hxN.1.1.2.1).trans
      (congrArg (fun z => ocut R z (oadj laws x)) e.2.2.1))
  have hgN : W.NeutralAt e (U' := []) (oadj laws x) := ⟨W.neutralMap_oadj hW hxN.1, hadj.symm⟩
  have h1 : ρ.omega [] [] (cplx (ocomp laws (oadj laws x) x)) =
      ρ.omega M [] (cplx (oadj laws x)) * ρ.omega [] M (cplx x) :=
    hρ.omega_comp (U := []) (V := M) (X := []) x _ hxN hgN
  have h2 : ρ.omega M [] (cplx (oadj laws x)) = siteAdj (starRingEnd ℂ) (ρ.omega [] M (cplx x)) :=
    hρ.omega_adj (U := []) (V := M) _ hxN
  have key : (1 : SiteMatrix ℂ (pieceSites sp par) [] []) =
      siteAdj (starRingEnd ℂ) (VerificationData.opCoordsOf par M (ρ.op M x)) *
        VerificationData.opCoordsOf par M (ρ.op M x) :=
    (omega_cutOne hρ).symm.trans ((congrArg (fun F => ρ.omega [] [] (cplx F)) hxx.symm).trans
      (h1.trans (congrArg₂ (· * ·) (h2.trans (congrArg (siteAdj (starRingEnd ℂ)) (ρ.opCoords_op M x).symm))
        (ρ.opCoords_op M x).symm)))
  have h3 := congrFun (congrFun key ()) ()
  rw [siteAdj_opCoordsOf_mul, Matrix.one_apply_eq] at h3
  rw [h3, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  simp [Matrix.conjTranspose_apply]

/-- **The operator of a neutral state keeps the parity.** -/
theorem op_even (hρ : ρ.Laws) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hxN : W.NeutralAt e (U := []) x) (s s' : WordIdx sp M) (h : ρ.op M x s s' ≠ 0) :
    Spinor.Homogeneous.spinParity par s = Spinor.Homogeneous.spinParity par s' := by
  have hev : ρ.omega [] M (cplx x) * parityOp (𝕜 := ℂ) (S := pieceSites sp par) [] =
      parityOp (𝕜 := ℂ) (S := pieceSites sp par) M * ρ.omega [] M (cplx x) :=
    hρ.omega_even (U := []) (V := M) x hxN
  have hop : ρ.op M x = opOf M (ρ.omega [] M (cplx x)) := by
    rw [← ρ.opCoords_op M x, opOf_opCoordsOf]
  rw [hop] at h
  exact opOf_even (siteEven_of_comm hev) s s' h

variable (Ch) in
/-- **The stored column of a state in a reading** (Section 15): the stored column of its operator. -/
def storedCol (ρ : W.AtomReading Ch.ty sp par e) (M : List (Fin p)) (x : R.OMap [] (W.wword (M.map Ch.ty))) :
    Spinor sp M :=
  projCol (ρ.op M x)

/-- **A normalized projection state is read as the projection on its stored column** (Section 15): in a reading at
its atom the operator is `β β^†` for the stored column `β`, a homogeneous unit vector. -/
theorem op_normProj (hW : W.Laws) (hρ : ρ.Laws) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hx : W.NormProj CL X Ch e M x) :
    ρ.op M x = vecMulVec (W.storedCol Ch ρ M x) (Star.star (W.storedCol Ch ρ M x)) ∧
      Spinor.Homogeneous par (W.storedCol Ch ρ M x) ∧
      ∑ s, Star.star (W.storedCol Ch ρ M x s) * W.storedCol Ch ρ M x s = 1 := by
  have hxN := hx.neutralAt
  have hPP : ρ.op M x * ρ.op M x = ρ.op M x := by
    rw [← ρ.op_stateMul hW hρ M hxN hxN]
    exact congrArg (ρ.op M) hx.2.1
  obtain ⟨h1, h2⟩ := eq_vecMulVec_projCol hPP (trace_op hW hρ hxN hx.2.2.1)
    (trace_conjTranspose_op_mul hW hρ hxN hx.2.2.2)
  exact ⟨h1, projCol_homogeneous (Spinor.Homogeneous.spinParity par) (op_even hρ hxN), h2⟩

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws) {q : ℕ}
  (CL : RecordCodeLegs R laws q) (X : LegGens R q) {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} (Ch : W.LocalCharts rd)

/-- **A table of stored blocks over a family of atoms** (Theorem 15.20 and Lemma 15.24: one common index set, each block
tagged by its member): each block has a member in the family, a word of pieces of length at most the bound, a
normalized projection state at its member, and as coefficients the stored column of the state in the reading at the
member; every normalized projection state at an atom of the family on a word within the bound is stored, once. The
full table is the table over the family of all atoms. -/
structure StoredTable (sp : Fin p → ℕ) (par : W.Atom → Fin p → ℕ → ZMod 2)
    (ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e) (bound : ℕ) (F : W.Atom → Prop) where
  count : ℕ
  member : Fin count → W.Atom
  member_mem : ∀ b, F (member b)
  sites : Fin count → List (Fin p)
  state : ∀ b, R.OMap [] (W.wword ((sites b).map Ch.ty))
  coeff : Fin count → List ℕ → ℂ
  sites_le : ∀ b, (sites b).length ≤ bound
  state_normProj : ∀ b, W.NormProj CL X Ch (member b) (sites b) (state b)
  coeff_eq : ∀ b (s : WordIdx sp (sites b)),
    coeff b (wordIdxNats s) = W.storedCol Ch (ρ (member b)) (sites b) (state b) s
  coeff_off : ∀ b (l : List ℕ), (∀ s : WordIdx sp (sites b), wordIdxNats s ≠ l) → coeff b l = 0
  complete : ∀ e : W.Atom, F e → ∀ (M : List (Fin p)), M.length ≤ bound → ∀ x, W.NormProj CL X Ch e M x →
    ∃ b, member b = e ∧ sites b = M ∧ ∀ s : WordIdx sp M, coeff b (wordIdxNats s) = W.storedCol Ch (ρ e) M x s
  distinct : ∀ b b', member b = member b' → sites b = sites b' → coeff b = coeff b' → b = b'

variable {W CL X Ch} {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- **A table of stored blocks over a family of atoms exists** (Section 15): finitely many members, words within the
bound and normalized projection states on each, when the readings at the atoms of the family are lawful. -/
theorem exists_storedTable {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hW : W.Laws) (F : W.Atom → Prop) (hρ : ∀ e, F e → (ρ e).Laws) (bound : ℕ) :
    Nonempty (W.StoredTable CL X Ch sp par ρ bound F) := by
  classical
  have : Finite W.Atom := W.finite_atom
  have : Finite {e : W.Atom // F e} := Subtype.finite
  have : Finite {M : List (Fin p) // M.length ≤ bound} := (List.finite_length_le (Fin p) bound).to_subtype
  have : ∀ (e : {e : W.Atom // F e}) (M : {M : List (Fin p) // M.length ≤ bound}),
      Finite {x : R.OMap [] (W.wword (M.1.map Ch.ty)) // W.NormProj CL X Ch e.1 M.1 x} :=
    fun e M => (normProj_finite C top finite hX e.1 M.1).to_subtype
  let Idx := Σ (e : {e : W.Atom // F e}) (M : {M : List (Fin p) // M.length ≤ bound}),
    {x : R.OMap [] (W.wword (M.1.map Ch.ty)) // W.NormProj CL X Ch e.1 M.1 x}
  have : Finite Idx := inferInstance
  let eqv : Fin (Nat.card Idx) ≃ Idx := (Finite.equivFin Idx).symm
  refine ⟨{ count := Nat.card Idx
            member := fun b => (eqv b).1.1
            member_mem := fun b => (eqv b).1.2
            sites := fun b => (eqv b).2.1.1
            state := fun b => (eqv b).2.2.1
            coeff := fun b l => if h : ∃ s : WordIdx sp (eqv b).2.1.1, wordIdxNats s = l then
              W.storedCol Ch (ρ (eqv b).1.1) (eqv b).2.1.1 (eqv b).2.2.1 h.choose else 0
            sites_le := fun b => (eqv b).2.1.2
            state_normProj := fun b => (eqv b).2.2.2
            coeff_eq := ?_
            coeff_off := ?_
            complete := ?_
            distinct := ?_ }⟩
  · intro b s
    have h : ∃ s' : WordIdx sp (eqv b).2.1.1, wordIdxNats s' = wordIdxNats s := ⟨s, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [wordIdxNats_injective h.choose_spec]
  · intro b l hl
    exact dite_eq_right fun h => hl _ h.choose_spec
  · intro e he M hM x hx
    refine ⟨eqv.symm ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩, ?_⟩
    have hb : eqv (eqv.symm ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩) = ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩ := eqv.apply_symm_apply _
    refine ⟨by rw [hb], by rw [hb], fun s => ?_⟩
    show (if h : ∃ s' : WordIdx sp
        (eqv (eqv.symm ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩)).2.1.1, wordIdxNats s' = wordIdxNats s then
      W.storedCol Ch (ρ (eqv (eqv.symm ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩)).1.1)
        (eqv (eqv.symm ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩)).2.1.1
        (eqv (eqv.symm ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩)).2.2.1 h.choose else 0) = W.storedCol Ch (ρ e) M x s
    rw [hb]
    have h : ∃ s' : WordIdx sp M, wordIdxNats s' = wordIdxNats s := ⟨s, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [wordIdxNats_injective h.choose_spec]
  · intro b b' hm hs hc
    apply eqv.injective
    revert hm hs hc
    generalize eqv b = τ
    generalize eqv b' = τ'
    obtain ⟨⟨e, he⟩, ⟨M, hM⟩, ⟨x, hx⟩⟩ := τ
    obtain ⟨⟨e', he'⟩, ⟨M', hM'⟩, ⟨x', hx'⟩⟩ := τ'
    intro hm hs hc
    change e = e' at hm
    change M = M' at hs
    subst hm hs
    have hcol : W.storedCol Ch (ρ e) M x = W.storedCol Ch (ρ e) M x' := by
      funext s
      have h1 := congrFun hc (wordIdxNats s)
      have h : ∃ s' : WordIdx sp M, wordIdxNats s' = wordIdxNats s := ⟨s, rfl⟩
      simp only [dite_eq_left h] at h1
      rwa [wordIdxNats_injective h.choose_spec] at h1
    have hop : (ρ e).op M x = (ρ e).op M x' := by
      rw [(op_normProj hW (hρ e he) hx).1, (op_normProj hW (hρ e he) hx').1, hcol]
    have hxx : x = x' := (ρ e).op_injective (hρ e he) M hx.neutralAt hx'.neutralAt hop
    subst hxx
    rfl

/-- The coefficients of a stored block are the stored column of their projection. -/
theorem StoredTable.coeff_canon (T : W.StoredTable CL X Ch sp par ρ bound F) (hρ : ∀ e, F e → (ρ e).Laws) (hW : W.Laws)
    (b : Fin T.count) :
    (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      projCol (vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s))) := by
  have hf : (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      W.storedCol Ch (ρ (T.member b)) (T.sites b) (T.state b) := funext (T.coeff_eq b)
  rw [hf, ← (op_normProj hW (hρ _ (T.member_mem b)) (T.state_normProj b)).1]
  rfl

/-- **Two stored blocks with one ray at one member on one word are equal** (the uniqueness of the stored index). -/
theorem StoredTable.eq_of_ray (T : W.StoredTable CL X Ch sp par ρ bound F) (hρ : ∀ e, F e → (ρ e).Laws) (hW : W.Laws)
    {b b' : Fin T.count} (hm : T.member b = T.member b') (hs : T.sites b = T.sites b')
    (h : vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s))) : b = b' := by
  have hc' := T.coeff_canon hρ hW b'
  have hoff' := T.coeff_off b'
  rw [← hs] at hc' hoff'
  have hcol : (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s) := by
    rw [T.coeff_canon hρ hW b, h, ← hc']
  refine T.distinct b b' hm hs (funext fun l => ?_)
  by_cases hl : ∃ s : WordIdx sp (T.sites b), wordIdxNats s = l
  · obtain ⟨s, rfl⟩ := hl
    exact congrFun hcol s
  · push Not at hl
    rw [T.coeff_off b l hl, hoff' l hl]

open Classical in
/-- **The lookup of the transport through a piece** (Section 15): for a piece `a` live at the member
`e` and a stored block `b` at the member `a` reaches from `e`, the stored block at `e` of the transport through `a` of
the state of `b`; `b` itself otherwise. -/
def StoredTable.lookup (T : W.StoredTable CL X Ch sp par ρ bound F) (a : Fin p) (e : W.Atom) (b : Fin T.count) :
    Fin T.count :=
  if h : W.reach rd a e = some (T.member b) ∧ ∃ b', T.member b' = e ∧ T.sites b' = T.sites b ∧
      ∀ s : WordIdx sp (T.sites b), T.coeff b' (wordIdxNats s) =
        W.storedCol Ch (ρ e) (T.sites b) (W.transport Ch a (U := []) (T.state b)) s then h.2.choose
  else b

/-- **The lookup is the transport**: the looked-up block is at `e` on the same word, its coefficients are the stored
column at `e` of the transported state, and the reading at `e` of the transported state is the projection on it. -/
theorem StoredTable.lookup_spec (T : W.StoredTable CL X Ch sp par ρ bound F) (hρ : ∀ e, F e → (ρ e).Laws)
    (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a)
    (hT : W.TransportStateLaws Ch) (a : Fin p) {e : W.Atom} {b : Fin T.count}
    (he : F e) (h : W.reach rd a e = some (T.member b)) :
    T.member (T.lookup a e b) = e ∧ T.sites (T.lookup a e b) = T.sites b ∧
      (∀ s : WordIdx sp (T.sites b), T.coeff (T.lookup a e b) (wordIdxNats s) =
        W.storedCol Ch (ρ e) (T.sites b) (W.transport Ch a (U := []) (T.state b)) s) ∧
      (ρ e).op (T.sites b) (W.transport Ch a (U := []) (T.state b)) =
        vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff (T.lookup a e b) (wordIdxNats s))
          (Star.star fun s : WordIdx sp (T.sites b) => T.coeff (T.lookup a e b) (wordIdxNats s)) := by
  classical
  have hek : W.trm rd e [a] = some (T.member b) := by
    rw [trm_cons, h]
    rfl
  have hτ : W.NormProj CL X Ch e (T.sites b) (W.transport Ch a (U := []) (T.state b)) :=
    normProj_transportPath hA hW hrdb hrdadj hT [a] hek (T.state_normProj b)
  obtain ⟨b', hbm, hbs, hbc⟩ := T.complete e he (T.sites b) (T.sites_le b) _ hτ
  have hc : W.reach rd a e = some (T.member b) ∧ ∃ b', T.member b' = e ∧ T.sites b' = T.sites b ∧
      ∀ s : WordIdx sp (T.sites b), T.coeff b' (wordIdxNats s) =
        W.storedCol Ch (ρ e) (T.sites b) (W.transport Ch a (U := []) (T.state b)) s := ⟨h, b', hbm, hbs, hbc⟩
  have hl : T.lookup a e b = hc.2.choose := dite_eq_left hc
  obtain ⟨hm, hs, hcoef⟩ := hc.2.choose_spec
  rw [hl]
  have hfun : (fun s : WordIdx sp (T.sites b) => T.coeff hc.2.choose (wordIdxNats s)) =
      W.storedCol Ch (ρ e) (T.sites b) (W.transport Ch a (U := []) (T.state b)) := funext hcoef
  refine ⟨hm, hs, hcoef, ?_⟩
  rw [hfun]
  exact (op_normProj hW (hρ e he) hτ).1

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- The bend of a bimodule map is a bimodule map. -/
theorem obimod_bend (hW : W.Laws) (hC : Ch.Laws) (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)}
    (hB : R.OBimod laws B) : R.OBimod laws (W.bend Ch U B) :=
  obimod_ocomp (obimod_oadj laws (obimod_pathChart hW hC U)) (obimod_ocast _ _ (obimod_unbendMap laws _ hB))

/-- **The normalized bend of a returning cap is a normalized projection state** (Section 15): at an
atom `k` to which the path of the pieces `M` returns, for a bimodule state `σ` on the readers of `M` with actual cut
bent densities and `σ^† σ = a₀ 1_k`, the state `z = a₀⁻¹ k bend_M (σ σ^†)` is an actual neutral state, and,
when it is neutral, idempotent and of unit trace, it has unit norm: `act z = a₀⁻¹ k σ σ^†` is a self-adjoint idempotent,
so its pairing is its trace. -/
theorem normProj_of_bendDensity (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    {k : W.Atom} {M : List (Fin p)} (hret : W.trm rd k M = some k) {σ : R.OMap [] (M.map base)}
    (hσ : W.BendActual CL X Ch M σ) (hσb : R.OBimod laws σ) (hΘσ : ocomp laws (readerWord laws rd M) σ = σ)
    {a₀ : L.K} (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws σ) σ) = a₀ • ocut R k.1 (oid laws []))
    (hneu : W.NeutralMap (U := []) (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))))
    (hidem : W.stateMul (M.map Ch.ty) (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))))
      (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) =
        a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))))
    (htr : ocomp laws (oadj laws (W.unitWord (M.map Ch.ty)))
      (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) = ocut R k.1 (oid laws [])) :
    W.NormProj CL X Ch k M (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) := by
  have hσa : R.OBimod laws (oadj laws σ) := obimod_oadj laws hσb
  have hBb : R.OBimod laws (ocomp laws σ (oadj laws σ)) := obimod_ocomp hσb hσa
  have hkc : R.IsCentral k.1 := k.2.1.1
  -- the state is cut by `k`
  have hzk : ocut R k.1 (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) =
      a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))) :=
    (ocut_smul _ _ _).trans (congrArg (a₀⁻¹ • ·) (ocut_ocut_atom k _))
  have hkN : W.NeutralAt k (U := []) (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) := ⟨hneu, hzk⟩
  -- the readers fix the state and its adjoint
  have hΘσ' : ocomp laws (oadj laws σ) (readerWord laws rd M) = oadj laws σ := by
    have h := congrArg (oadj laws) hΘσ
    rwa [oadj_ocomp, oadj_readerWord_of hrb hra M] at h
  have hΘB : ocomp laws (readerWord laws rd M) (ocomp laws (ocomp laws σ (oadj laws σ)) (readerWord laws rd M)) =
      ocomp laws σ (oadj laws σ) := by
    rw [← ocomp_assoc, hΘσ', ocomp_assoc, hΘσ]
  -- the action of the state
  have hact : W.act Ch M (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) =
      a₀⁻¹ • ocut R k.1 (ocomp laws σ (oadj laws σ)) :=
    (act_smul Ch M a₀⁻¹ _).trans (congrArg (a₀⁻¹ • ·) ((act_ocut hW hC M hkc _).trans
      (congrArg (ocut R k.1) ((act_bend hW hC hRd hrb snake M hBb).trans hΘB))))
  -- the Gram scalar is real
  have hone : ocut R k.1 (oid laws []) ≠ 0 := VerificationInput.ocut_oid_nil_ne_zero (laws := laws) k.2.2.2.2.1
  have hcut1 : oadj laws (ocut R k.1 (oid laws [])) = ocut R k.1 (oid laws []) :=
    (oadj_ocut laws hkc _ (obimod_oid laws []).2.1).trans
      ((congrArg (fun z => ocut R z (oadj laws (oid laws []))) k.2.2.1).trans
        (congrArg (ocut R k.1) (oadj_oid (laws := laws) [])))
  have hgsa : oadj laws (ocomp laws (oadj laws σ) σ) = ocomp laws (oadj laws σ) σ := by
    rw [oadj_ocomp, oadj_oadj laws σ hσb.1]
  have hreal : R.conj a₀ = a₀ := by
    have h1 : oadj laws (ocut R k.1 (ocomp laws (oadj laws σ) σ)) = ocut R k.1 (ocomp laws (oadj laws σ) σ) :=
      (oadj_ocut laws hkc _ (obimod_ocomp hσa hσb).2.1).trans
        ((congrArg (fun z => ocut R z (oadj laws (ocomp laws (oadj laws σ) σ))) k.2.2.1).trans
          (congrArg (ocut R k.1) hgsa))
    have h2 : R.conj a₀ • ocut R k.1 (oid laws []) = a₀ • ocut R k.1 (oid laws []) := by
      rw [← hcut1, ← oadj_smul, ← hgram, h1, hcut1]
      exact hgram
    have h3 : (R.conj a₀ - a₀) • ocut R k.1 (oid laws []) = 0 := by rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hone)
  -- the cut density is self-adjoint and squares to `a₀` times itself
  have hBsa : oadj laws (ocut R k.1 (ocomp laws σ (oadj laws σ))) = ocut R k.1 (ocomp laws σ (oadj laws σ)) :=
    (oadj_ocut laws hkc _ hBb.2.1).trans ((congrArg (fun z => ocut R z (oadj laws (ocomp laws σ (oadj laws σ))))
      k.2.2.1).trans (congrArg (ocut R k.1) (by rw [oadj_ocomp, oadj_oadj laws σ hσb.1])))
  have hσk : ocomp laws (oadj laws σ) (ocut R k.1 σ) = a₀ • ocut R k.1 (oid laws []) := by
    rw [ocomp_ocut_right laws hkc _ _ hσa.1 hσa.2.1, hgram]
  have hBB : ocomp laws (ocut R k.1 (ocomp laws σ (oadj laws σ))) (ocut R k.1 (ocomp laws σ (oadj laws σ))) =
      a₀ • ocut R k.1 (ocomp laws σ (oadj laws σ)) := by
    have e1 : ocomp laws (oadj laws σ) (ocut R k.1 (ocomp laws σ (oadj laws σ))) =
        a₀ • ocut R k.1 (oadj laws σ) := by
      rw [ocut_ocomp, ocomp_assoc, hσk, ocomp_smul_left, ← ocut_ocomp, ocomp_oid_left laws _ hσa.1]
    rw [← ocut_ocomp, ← ocomp_assoc, e1, ocomp_smul_right, ocomp_ocut_right laws hkc _ _ hσb.1 hσb.2.1,
      ocut_smul, ocut_ocut_atom]
  have hAA : ocomp laws (oadj laws (W.act Ch M (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))))))
      (W.act Ch M (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))))) =
      W.act Ch M (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) := by
    rw [hact, oadj_smul, hBsa, map_inv₀, hreal, ocomp_smul_left, ocomp_smul_right, hBB, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  -- the norm is the trace
  have hnorm : ocomp laws (oadj laws (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))))
      (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) = ocut R k.1 (oid laws []) := by
    have hzz : ocut R k.1 (ocomp laws (oadj laws (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))))
        (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))))) =
        ocomp laws (oadj laws (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))))
          (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ)))) := by
      have hza := obimod_oadj laws hneu.1
      exact (ocomp_ocut_right laws hkc _ _ hza.1 hza.2.1).symm.trans (congrArg (ocomp laws (oadj laws _)) hzk)
    have hu : ocut R k.1 (ocomp laws (oadj laws (W.unitWord (M.map Ch.ty)))
        (a₀⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws σ (oadj laws σ))))) = ocut R k.1 (oid laws []) :=
      (congrArg (ocut R k.1) htr).trans (ocut_ocut_atom k _)
    exact hzz.symm.trans ((bendTrace_act_adj hW hC hrb snake hri hlsupp M hret hneu hneu).symm.trans
      ((congrArg (fun F => ocut R k.1 (bendTrace laws (M.map base) F)) hAA).trans
        ((bendTrace_act hW hC hrb snake hri hra hlsupp M hret hneu).trans hu)))
  obtain ⟨T, hT, hTb, hTk⟩ := hσ k
  refine ⟨⟨hneu, a₀⁻¹ • T, opinHolds_smul a₀⁻¹ hT, obimod_smul _ hTb, ?_⟩, hidem, htr, hnorm⟩
  rw [hTk]
  exact (ocut_smul _ _ _).symm

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd} {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- The state of a stored block is cut by its member. -/
theorem StoredTable.ocut_state_self (T : W.StoredTable CL X Ch sp par ρ bound F) (b : Fin T.count) :
    ocut R (T.member b).1 (T.state b) = T.state b :=
  ocut_of_mem_actDiag (T.state_normProj b).1

/-- **The state of a stored block vanishes at the other members** (distinct members are orthogonal). -/
theorem StoredTable.ocut_state_of_ne (T : W.StoredTable CL X Ch sp par ρ bound F) {e : W.Atom} {b : Fin T.count}
    (h : T.member b ≠ e) : ocut R e.1 (T.state b) = 0 := by
  have horth : R.prod e.1 (T.member b).1 = 0 := by
    rcases W.atom_orth e.2 (T.member b).2 with h' | h'
    · exact absurd (Subtype.ext h').symm h
    · exact h'
  calc ocut R e.1 (T.state b) = ocut R e.1 (ocut R (T.member b).1 (T.state b)) :=
        congrArg (ocut R e.1) (T.ocut_state_self b).symm
    _ = ocut R (R.prod e.1 (T.member b).1) (T.state b) := ocut_ocut laws _ _ _
    _ = 0 := by rw [horth, ocut_zero_left]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

/-- **The words of pieces within a bound**, by their lengths and letters. -/
abbrev BoundedWord (p bound : ℕ) : Type := Σ n : Fin (bound + 1), Fin n → Fin p

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd} {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ} {F : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch sp par ρ bound F)

/-! ### The readings of the stored states -/

/-- **The reading of the state of a stored block at its member is the density of its coefficients** (Section 15). -/
theorem omega_state (hW : W.Laws) (hρ : ∀ e, F e → (ρ e).Laws) (b : Fin T.count) :
    (ρ (T.member b)).omega [] (T.sites b) (cplx (T.state b)) =
      spinorDensity (parity := par (T.member b)) (T.sites b) fun s : WordIdx sp (T.sites b) =>
        T.coeff b (wordIdxNats s) := by
  have hβ : (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      W.storedCol Ch (ρ (T.member b)) (T.sites b) (T.state b) := funext (T.coeff_eq b)
  rw [hβ, VerificationData.spinorDensity_eq_opCoordsOf,
    ← (op_normProj hW (hρ _ (T.member_mem b)) (T.state_normProj b)).1,
    (ρ (T.member b)).opCoords_op]

open Classical in
/-- **The reading at an atom of the cut state of a stored block**: the density of its coefficients at its member,
zero at the other atoms. -/
theorem omega_ocut_state (hW : W.Laws) (hρ : ∀ e, F e → (ρ e).Laws) (e : W.Atom) (b : Fin T.count) :
    (ρ e).omega [] (T.sites b) (cplx (ocut R e.1 (T.state b))) =
      if T.member b = e then spinorDensity (parity := par e) (T.sites b)
        (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) else 0 := by
  by_cases h : T.member b = e
  · subst h
    refine Eq.trans ?_ (ite_eq_left rfl).symm
    exact (congrArg (fun f => (ρ (T.member b)).omega [] (T.sites b) (cplx f)) (T.ocut_state_self b)).trans
      (T.omega_state hW hρ b)
  · refine Eq.trans ?_ (ite_eq_right h).symm
    have h0 : cplx (0 : R.OMap [] (W.wword ((T.sites b).map Ch.ty))) = 0 := Matrix.map_zero _ (map_zero _)
    exact (congrArg (fun f => (ρ e).omega [] (T.sites b) (cplx f)) (T.ocut_state_of_ne h)).trans
      ((congrArg ((ρ e).omega [] (T.sites b)) h0).trans (map_zero _))

/-! ### The fitted table -/

/-- **The number of blocks of the fitted table**: the stored blocks and one fitting block for every word of pieces
within the bound. -/
abbrev fitCount : ℕ := T.count + Fintype.card (BoundedWord p bound)

/-- **The words of the blocks of the fitted table**: those of the stored blocks, then every word within the bound. -/
def fitSites (b : Fin T.fitCount) : List (Fin p) :=
  Fin.addCases (motive := fun _ => List (Fin p)) T.sites
    (fun i => List.ofFn ((Fintype.equivFin (BoundedWord p bound)).symm i).2) b

/-- **The coefficients of the blocks of the fitted table**: those of the stored blocks, zero on the fitting blocks. -/
def fitCoeff (b : Fin T.fitCount) : List ℕ → ℂ :=
  Fin.addCases (motive := fun _ => List ℕ → ℂ) T.coeff (fun _ _ => 0) b

/-- The fitted sites at an old index are the sites. -/
theorem fitSites_castAdd (b : Fin T.count) :
    T.fitSites (Fin.castAdd (Fintype.card (BoundedWord p bound)) b) = T.sites b :=
  Fin.addCases_left b

/-- The fitted coefficients at an old index are the coefficients. -/
theorem fitCoeff_castAdd (b : Fin T.count) :
    T.fitCoeff (Fin.castAdd (Fintype.card (BoundedWord p bound)) b) = T.coeff b :=
  Fin.addCases_left b

/-- The fitted coefficients at a padding index are zero. -/
theorem fitCoeff_natAdd (i : Fin (Fintype.card (BoundedWord p bound))) :
    T.fitCoeff (Fin.natAdd T.count i) = fun _ => 0 :=
  Fin.addCases_right i

/-- **Every word within the bound has a block in the fitted table.** -/
theorem fitSites_of_le (M : List (Fin p)) (hM : M.length ≤ bound) : ∃ b, T.fitSites b = M := by
  refine ⟨Fin.natAdd T.count (Fintype.equivFin (BoundedWord p bound) ⟨⟨M.length, Nat.lt_succ_of_le hM⟩, M.get⟩), ?_⟩
  unfold fitSites
  rw [Fin.addCases_right, Equiv.symm_apply_apply]
  exact List.ofFn_get M

open HullProduct in
/-- **The stored block of a normalized projection state** (Section 15): a block at its member on its word whose
coefficients are its stored column; the state is read as the projection on the vector of the block, a unit vector. -/
theorem block_of_normProj (hW : W.Laws) (hρ : ∀ e, F e → (ρ e).Laws) {e : W.Atom} (he : F e) {M : List (Fin p)}
    {x : R.OMap [] (W.wword (M.map Ch.ty))} (hM : M.length ≤ bound) (hx : W.NormProj CL X Ch e M x) :
    ∃ b : Fin T.count, T.member b = e ∧ T.sites b = M ∧
      (∀ s : WordIdx sp M, T.coeff b (wordIdxNats s) = W.storedCol Ch (ρ e) M x s) ∧
      (ρ e).op M x = vecMulVec (fun s : WordIdx sp M => T.coeff b (wordIdxNats s))
        (Star.star fun s : WordIdx sp M => T.coeff b (wordIdxNats s)) ∧
      nsq sp M (T.coeff b) = 1 := by
  obtain ⟨b, hbm, hbs, hbc⟩ := T.complete e he M hM x hx
  have hfun : (fun s : WordIdx sp M => T.coeff b (wordIdxNats s)) = W.storedCol Ch (ρ e) M x := funext hbc
  obtain ⟨h1, -, h3⟩ := op_normProj hW (hρ e he) hx
  refine ⟨b, hbm, hbs, hbc, by rw [hfun]; exact h1, ?_⟩
  unfold nsq
  rw [← h3]
  exact Finset.sum_congr rfl fun s _ => by rw [hbc s]

end StoredTable

end WholeLifts

end RecordDatum

/-! ### The marginals read by stored blocks -/

/-- The positions within a word read the letters at the positions. -/
theorem map_getElem?_eq_filterMap {α : Type} (U : List α) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < U.length) → pos.map (fun q => U[q]?) = (pos.filterMap fun q => U[q]?).map some
  | [], _ => rfl
  | q :: pos, h => by
    rw [List.map_cons, List.filterMap_cons, List.getElem?_eq_getElem (h q List.mem_cons_self), List.map_cons]
    exact congrArg _ (map_getElem?_eq_filterMap U pos fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

namespace VerShared

open HullProduct

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}

/-- **A unit block spanning the marginal reads it** (Theorem 15.20: pair u u^* with the input of the group and the
identity elsewhere): at increasing positions within the word, a stored block fitting the positions with a vector of
squared norm one reads the marginal of the density of `F` when that marginal is the squared norm of `F` times the
density of the vector. -/
theorem isMarginalBlock_of_marginal {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (hsorted : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some)
    (hunit : nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)
    (hmarg : (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length pos)).omega *
        spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
      nsq V.spin U F • spinorDensity (spin := V.spin) (parity := V.parity)
        (maskW (V.gensWith proj pass) U (maskOf U.length pos)) fun w => V.blockCoeff b (wordIdxNats w)) :
    V.IsMarginalBlock proj pass U pos F b := by
  have hw : maskW (V.gensWith proj pass) U (maskOf U.length pos) = V.blockSites b :=
    (maskW_maskOf (V.gensWith proj pass) U pos hsorted hlt).trans (V.lettersAt_eq_of_fit proj pass U pos _ hfit)
  have hn : nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length pos)) (V.blockCoeff b) = 1 := by
    rw [hw]
    exact hunit
  refine ⟨hfit, hunit, ?_⟩
  unfold margPair
  rw [hmarg, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    pairing_spinorDensity (G := V.gensWith proj pass)]
  unfold nsq at hn
  rw [hn, star_one, mul_one, mul_one]

end VerShared
namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

open HullProduct

/-- `VerShared.isMarginalBlock_of_marginal` at the projections and passages of the letters. -/
theorem isMarginalBlock_of_marginal {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (hsorted : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some)
    (hunit : nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)
    (hmarg : (VDiag.maskD V.toLetters.structGens U (maskOf U.length pos)).omega *
        spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
      nsq V.spin U F • spinorDensity (spin := V.spin) (parity := V.parity)
        (maskW V.toLetters.structGens U (maskOf U.length pos)) fun w => V.blockCoeff b (wordIdxNats w)) :
    V.IsMarginalBlock U pos F b :=
  V.toShared.isMarginalBlock_of_marginal hsorted hlt hfit hunit hmarg

end VerificationData

namespace RecordDatum

namespace WholeLifts

open HullProduct

section Generators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {S : VerShared R laws} {rd : R.PieceReaders S.base}
  {Ch : W.LocalCharts rd} {par : W.Atom → Fin S.pieces → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch S.spin par ρ bound F)

/-! ### The generators of the stored blocks -/

/-- **The generators of the stored blocks at a member**: the densities of the coefficients of the blocks at the
member, zero at the others. -/
abbrev genDataAt (e : W.Atom) : GenData Ch := genDataAtOf Ch T.count T.sites T.state T.coeff T.member e

/-- The generators of the stored blocks at a member satisfy the laws of the generators. -/
theorem genDataAt_laws (e : W.Atom) : (T.genDataAt e).gens.Laws :=
  genDataAtOf_laws Ch _ _ _ _ _ e fun b => (T.state_normProj b).1.1

end StoredTable

end Generators

section Marginals

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {Fa : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch V.spin par ρ bound Fa)

/-! ### The marginals read by the fitted table -/

end StoredTable

end Marginals

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
