module

public import SymPlGH.Paper.Section15StepsStringAlgebra
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingMul
public import SymPlGH.Evaluation.Odd.Record.OpenEndPath
public import SymPlGH.Evaluation.Odd.Record.OCutLeftLinear
public import SymPlGH.Evaluation.Odd.Record.NestCorner
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCorner
public import SymPlGH.Evaluation.Odd.Record.WordOpCoords
public import SymPlGH.Evaluation.Odd.Record.PathAdj
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPrefix
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn

/-!
# Lemma 15.75 (T2e): the algebra of a string cut by `e` is the whole graded tensor product of the `End(S_i)`

Let `T = Y₁ ⋯ Y_N` be a string of pieces, live from the cut `e` (`W.trm rd e U = some k`), with the chart
`P = P_U` of the string and the word product diagram `d = m_U` of its letters.

*The physical side.* The algebra of the string cut by `e` is the space of **all** operators of `e T` that
commute with the right action: left-linear and right-linear endomorphisms in the range of the readers, cut
by `e` (`stringTargetR`); its source is the space of the left-linear, right-linear vectors of the string in its
range, cut by `e` (`stringSourceR`). No commutation with the left action is asked of either; the spaces
`stringSource`, `stringTarget` of the bimodule maps lie in them (`stringSource_le_R`, `stringTarget_le_R`).

* `string_chart_bijective_olin`: the chart `ch_T` maps the source into the target, respects products, every
  operator of the target is the chart of the cut of its bend, and the cut of the bend of the chart of a
  vector is the vector; `stringChartEquivR` is the linear isomorphism, `string_chart_finrank_olin` the
  dimension count.

*The multiplication.* The product of the source that the chart carries to the composition of operators is
`P^† ν (P ⊗ P)` (`ν` the composition of the bent charts); cut by `e` it is the word product diagram cut by
`e` (`string_mul_cut`), and the chart of the product of two vectors of the source by it is the composite of
their charts (`string_mul_act`).

*The signed side.* A reading `ρ` at `e` reads this multiplication as the word product site matrix, whose
product on the coordinates `E_x E_y` is, letter by letter, `E_{x_i} E_{y_i}` with the Koszul sign
`(-1)^{∑_{i>j} |x_i| |y_j|}`: the graded tensor product of the algebras `End(S_i)`. For **arbitrary**
coordinates `A`, `B` (both parities, odd matrix units included) the operator of the product is the product
of the operators (`string_mul_signed`), and the operator map is a linear isomorphism of the coordinates onto
all of `End(S_U)`, `S_U = S_1 ⊗ ⋯ ⊗ S_N` (`siteOpEquiv`), carrying the coordinate at `y`, of parity
`|row y| + |col y|`, to the signed matrix unit `± E_{row y, col y}` (`opOf_coordUnit`).

*Inner products, adjoints, the unit.* The chart keeps inner products: the closure over the string of
`(ch x)^* ch y` is `x^* y` (`string_chart_inner`, through `bendTrace_oadj_ocomp_of_olin`); it keeps adjoints: the
adjoint vector `x♯ = L_x^† u` is a vector of the string (`stateAdj_mem_stringSourceR`, through
`rcut_ocomp_of_olin`) and acts by `(ch x)^†` (`act_stateAdj_of_olin`), so the target is closed under adjoints
(`stringTargetR_oadj`) (`act_stateAdj_of_olin`, through `pathChart_stateLeft_of_olin`,
`P_U L_x = (ch x ⊗ 1) P_U`); and the unit cut by `e` is a vector acting as the identity of `e T`
(`string_chart_unit`).

* `lemma_15_75_T2e`: the clause as printed: the carried coordinates are signed coordinates; the chart isomorphism
  of algebras of the whole product onto the operators commuting with the right action, keeping inner products
  and adjoints, with its restriction to bimodule maps from the unit; the signed multiplication with the
  coordinate inverses; `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` (`string_one_tensor`); the closure from the left as the partial
  trace (`closure_left_partial_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx sgn)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-! ### Right-linear maps -/

/-- The cut of a right-linear map is right-linear. -/
theorem olin_ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) {f : R.OMap u v}
    (hf : R.OLin laws f) : R.OLin laws (ocut R z f) := fun w => by
  rw [atUnit_ocut, Matrix.mul_assoc, hf w, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  exact leftMul_comm_rightAct (R.regAlgebra laws) (R.regAlgebra_assoc laws) _
    (R.passLeft_wordPassage laws v) z w

/-- **The corner of the nested word on the bend of a right-linear map** is the bend with the readers on both
sides: `(Rd ⊗ Rd^∨)(X ⊗ 1) cup_T = (Rd X Rd ⊗ 1) cup_T`. -/
theorem nestCorner_unbendMap_of_olin (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake) (U : List (Fin p))
    {X : R.OMap (U.map base) (U.map base)} (hX : R.OLin laws X) :
    ocomp laws (nestCorner laws rd U) (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) X)) =
      ocast R rfl (nflat_map base U) (unbendMap laws (U.map base)
        (ocomp laws (readerWord laws rd U) (ocomp laws X (readerWord laws rd U)))) := by
  have hRd := obimod_readerWord_of laws hrb U
  have hmW := obimod_mateWord laws hrb U
  show ocomp laws (otensor laws (readerWord laws rd U) (mateWord laws rd U))
      (ocomp laws (otensor laws X (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))) =
    ocomp laws (otensor laws (ocomp laws (readerWord laws rd U) (ocomp laws X (readerWord laws rd U)))
      (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))
  have e1 : otensor laws (ocomp laws (readerWord laws rd U) X) (mateWord laws rd U) =
      ocomp laws (otensor laws (ocomp laws (readerWord laws rd U) X) (oid laws (R.revDual (U.map base))))
        (otensor laws (oid laws (U.map base)) (mateWord laws rd U)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hmW.1]
  rw [ocomp_assoc, otensor_ocomp laws _ _ _ _ hX hmW.2.1, ocomp_oid_right, e1, ← ocomp_assoc,
    mateWord_slide laws hrb snake U, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ hRd (obimod_oid laws _), ocomp_oid_right, ← ocomp_assoc]

section Chart

variable {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

omit hri in
include hC hW snake hR hrd in
/-- **`act (bend B)` is the reader sandwich of a left-linear, right-linear endomorphism `B`.** -/
theorem act_bend_of_olin (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)}
    (hB : R.LeftLinear B ∧ R.OLin laws B) :
    W.act Ch U (W.bend Ch U B) = ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)) := by
  have hΘ := obimod_readerWord_of laws hrd U
  refine act_eq_of_pathChart_of_olin snake U ⟨R.leftLinear_compNode laws hΘ.1 _,
    olin_ocomp hΘ.2.2 (olin_ocomp hB.2 hΘ.2.2)⟩ ?_
  unfold bend
  rw [ocomp_assoc, pathChart_coisom hW hC hR hrd snake U, nestCorner_unbendMap_of_olin hrd snake U hB.2]

omit hR in
include hC hW snake hrd hri in
/-- **The readers of a path absorb the action of a right-linear state on the left.** -/
theorem readerWord_act_of_olin (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OLin laws x) :
    ocomp laws (readerWord laws rd U) (W.act Ch U x) = W.act Ch U x := by
  have hΘ := obimod_readerWord_of laws hrd U
  have hAr := olin_act hW hC U hx
  have e1 : unbendMap laws (U.map base) (ocomp laws (readerWord laws rd U) (W.act Ch U x)) =
      ocomp laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
        (unbendMap laws (U.map base) (W.act Ch U x)) := by
    unfold unbendMap
    rw [ocomp_assoc, otensor_ocomp laws _ _ _ _ hAr (obimod_oid laws _).2.1, ocomp_oid_right]
  symm
  refine act_eq_of_pathChart_of_olin snake U ⟨R.leftLinear_compNode laws hΘ.1 _, olin_ocomp hΘ.2.2 hAr⟩ ?_
  rw [e1, ocast_ocomp laws rfl (nflat_map base U) (nflat_map base U), unbendMap_act_of_olin hW hC snake U hx,
    ocomp_assoc, readerWord_pathChart hW hC hrd snake hri U]

end Chart

/-! ### The source and the target on all right-linear maps -/

variable (Ch : W.LocalCharts rd) in
/-- **The source of the chart of a string at a cut, for all operators commuting with the right action**: the
left-linear, right-linear vectors of the string in its range, cut by `e`. -/
def stringSourceR (e : W.Atom) (U : List (Fin p)) : Submodule L.K (R.OMap [] (W.wword (U.map Ch.ty))) where
  carrier := {x | R.LeftLinear x ∧ R.OLin laws x ∧ ocomp laws (W.projWord (U.map Ch.ty)) x = x ∧ ocut R e.1 x = x}
  add_mem' := by
    rintro x y ⟨lx, hx, px, cx⟩ ⟨ly, hy, py, cy⟩
    refine ⟨fun c => ?_, fun w => ?_, by rw [ocomp_add_right, px, py], by rw [ocut_add, cx, cy]⟩
    · rw [Matrix.add_mul, Matrix.mul_add, lx c, ly c]
    · rw [atUnit_add, Matrix.add_mul, Matrix.mul_add, hx w, hy w]
  zero_mem' := ⟨(obimod_zero (laws := laws)).1, (obimod_zero (laws := laws)).2.2, ocomp_zero_right laws _, ocut_zero _⟩
  smul_mem' := by
    rintro c x ⟨lx, hx, px, cx⟩
    refine ⟨fun a => ?_, fun w => ?_, by rw [ocomp_smul_right, px], by rw [ocut_smul, cx]⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, lx a]
    · rw [atUnit_smul, Matrix.smul_mul, Matrix.mul_smul, hx w]

variable (laws) in
/-- **The operators of `e T` that commute with the right action**: the left-linear, right-linear endomorphisms
of the string in the range of the readers of its pieces, cut by `e`. -/
def stringTargetR (rd : R.PieceReaders base) (e : R.Reg → L.K) (U : List (Fin p)) :
    Submodule L.K (R.OMap (U.map base) (U.map base)) where
  carrier := {B | R.LeftLinear B ∧ R.OLin laws B ∧
    ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)) = B ∧ ocut R e B = B}
  add_mem' := by
    rintro x y ⟨lx, hx, px, cx⟩ ⟨ly, hy, py, cy⟩
    refine ⟨fun c => ?_, fun w => ?_, by rw [ocomp_add_left, ocomp_add_right, px, py],
      by rw [ocut_add, cx, cy]⟩
    · rw [Matrix.add_mul, Matrix.mul_add, lx c, ly c]
    · rw [atUnit_add, Matrix.add_mul, Matrix.mul_add, hx w, hy w]
  zero_mem' := ⟨(obimod_zero (laws := laws)).1, (obimod_zero (laws := laws)).2.2, by rw [ocomp_zero_left, ocomp_zero_right], ocut_zero _⟩
  smul_mem' := by
    rintro c x ⟨lx, hx, px, cx⟩
    refine ⟨fun a => ?_, fun w => ?_, by rw [ocomp_smul_left, ocomp_smul_right, px], by rw [ocut_smul, cx]⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, lx a]
    · rw [atUnit_smul, Matrix.smul_mul, Matrix.mul_smul, hx w]

/-- The vectors of a string that are bimodule maps lie in the source on all right-linear maps. -/
theorem stringSource_le_R (Ch : W.LocalCharts rd) (e : W.Atom) (U : List (Fin p)) :
    stringSource Ch e U ≤ stringSourceR Ch e U :=
  fun _ ⟨hx, px, cx⟩ => ⟨hx.1, hx.2.2, px, cx⟩

/-- The bimodule endomorphisms of a string lie in the operators commuting with the right action. -/
theorem stringTarget_le_R (e : R.Reg → L.K) (U : List (Fin p)) :
    stringTarget laws rd e U ≤ stringTargetR laws rd e U :=
  fun _ ⟨hB, pB, cB⟩ => ⟨hB.1, hB.2.2, pB, cB⟩

section Chart

variable {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hC hW snake hR hrd hri

/-- **The chart of a string is a bijection onto all the operators of `e T` that commute with the right action**
(Lemma 15.75): at a cut `e` from which the string `U` is live, the chart `ch_U` maps the left-linear, right-linear
vectors of the string into the operators of `e U` commuting with the right action, respects products, and is
inverted by the cut of the bend. -/
theorem string_chart_bijective_olin (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    (∀ x ∈ stringSourceR Ch e U, W.act Ch U x ∈ stringTargetR laws rd e.1 U) ∧
    (∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y)) ∧
    (∀ B ∈ stringTargetR laws rd e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSourceR Ch e U ∧
      W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B) ∧
    (∀ x ∈ stringSourceR Ch e U, ocut R e.1 (W.bend Ch U (W.act Ch U x)) = x) := by
  have hP := obimod_pathChart hW hC U
  have hPa := obimod_oadj laws hP
  have hπ := obimod_projWord hW (U.map Ch.ty)
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1 := by
    intro a e' h
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h
    exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrd hk'
  refine ⟨fun x ⟨_, hx, _, cx⟩ => ⟨leftLinear_act U x, olin_act hW hC U hx, ?_, ?_⟩,
    fun x ⟨_, hx, _⟩ y ⟨_, hy, _⟩ => act_stateMul_of_olin hW hC U hx hy,
    fun B ⟨lB, hB, hBr, cB⟩ => ⟨⟨?_, ?_, ?_, ocut_ocut_atom e _⟩, ?_⟩, fun x ⟨_, hx, px, cx⟩ => ?_⟩
  · rw [act_readerWord_of_olin hW hC hrd hR hri snake U hx, readerWord_act_of_olin hC hW snake hrd hri U hx]
  · rw [← act_ocut hW hC U he1, cx]
  · exact leftLinear_ocut_central laws he1 (R.leftLinear_compNode laws hPa.1 _)
  · exact olin_ocut _ (olin_ocomp hPa.2.2 (olin_ocast _ _ (olin_ocomp (olin_otensor hB (olin_oid _))
      (obimod_cupWord laws _).2.2)))
  · have hπP : ocomp laws (W.projWord (U.map Ch.ty)) (oadj laws (W.pathChart Ch U)) =
        oadj laws (W.pathChart Ch U) := by
      rw [← oadj_projWord hW, ← oadj_ocomp, pathChart_proj hW hC U]
    rw [ocomp_ocut_right laws he1 _ _ hπ.1 hπ.2.1]
    unfold bend
    rw [ocomp_assoc, hπP]
  · rw [act_ocut hW hC U he1, act_bend_of_olin hC hW snake hR hrd U ⟨lB, hB⟩, hBr, cB]
  · unfold bend
    rw [unbendMap_act_of_olin hW hC snake U hx, ocomp_assoc, ocut_ocomp,
      pathChart_isom hW hC hrd snake hri hlsupp U e k he, ← ocut_ocomp, px, cx]

/-- **The chart of a string as a linear isomorphism** from its left-linear, right-linear vectors onto all the
operators of `e U` that commute with the right action. -/
def stringChartEquivR (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    stringSourceR Ch e U ≃ₗ[L.K] stringTargetR laws rd e.1 U :=
  LinearEquiv.ofBijective
    (((W.actLinW Ch U).comp (stringSourceR Ch e U).subtype).codRestrict (stringTargetR laws rd e.1 U)
      (fun x => (string_chart_bijective_olin hC hW snake hR hrd hri U he).1 x.1 x.2))
    ⟨fun x y hxy => by
      have h := (string_chart_bijective_olin hC hW snake hR hrd hri U he).2.2.2
      have hv : W.act Ch U x.1 = W.act Ch U y.1 := congrArg Subtype.val hxy
      apply Subtype.ext
      rw [← h x.1 x.2, ← h y.1 y.2, hv],
     fun B => by
      obtain ⟨hs, hB⟩ := (string_chart_bijective_olin hC hW snake hR hrd hri U he).2.2.1 B.1 B.2
      exact ⟨⟨_, hs⟩, Subtype.ext hB⟩⟩

/-- **The dimension count** on all right-linear maps: the source of the chart of a string has the dimension of
the space of the operators of `e U` that commute with the right action. -/
theorem string_chart_finrank_olin (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    Module.finrank L.K (stringSourceR Ch e U) = Module.finrank L.K (stringTargetR laws rd e.1 U) :=
  (stringChartEquivR hC hW snake hR hrd hri U he).finrank_eq

/-! ### The multiplication of the string -/

variable {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

/-- **The multiplication of the string cut by `e` is the word product diagram cut by `e`**: the product
`P^† ν (P ⊗ P)` of the vectors, which the chart carries to the composition of operators, cut by `e`, is the
reading of the word product diagram `m_U` at `e`. -/
theorem string_mul_cut (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    ocast R (W.wword_map_append_ty Ch.ty U U).symm rfl
      (ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U))
        (ocomp laws (nestMul laws base U) (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))))) =
      (Diag.wordMul (G := readingGens Ch.ty sp par) U).phys e.1 := by
  have hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1 := by
    intro a e' h
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h
    exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrd hk'
  have hm := heq_phys_wordMul (G := readingGens Ch.ty sp par) hW U
  have hd := (phys_proj hW readingGens_laws (R.isCentral_unit laws)
    (Diag.wordMul (G := readingGens Ch.ty sp par) U)).2
  have hpm : ocomp laws (W.projWord (U.map Ch.ty)) (W.mulWord (U.map Ch.ty)) = W.mulWord (U.map Ch.ty) :=
    eq_of_heq ((heq_ocomp (W.wword_map_append_ty Ch.ty U U).symm rfl rfl HEq.rfl hm.symm).trans
      ((heq_of_eq hd).trans hm))
  rw [← pathChart_mul hW hC U, ocomp_assoc, ocut_ocomp, pathChart_isom hW hC hrd snake hri hlsupp U e k he,
    ← ocut_ocomp, hpm, phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1]
  apply eq_of_heq
  exact (heq_ocast _ _ _).trans (heq_ocut e.1 (W.wword_map_append_ty Ch.ty U U).symm rfl hm.symm)

omit hC snake hR hrd hri in
/-- **The word product diagram cut by `e` multiplies the vectors cut by `e`**: on `x ⊗ y` with `x` cut by `e` it
is the product `m_U (x ⊗ y)` of the string. -/
theorem string_mul_state (U : List (Fin p)) {e : W.Atom} {x y : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : ocut R e.1 x = x) :
    ocomp laws ((Diag.wordMul (G := readingGens Ch.ty sp par) U).phys e.1)
      (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty)) (by simp [wword])
        (W.wword_map_append_ty Ch.ty U U).symm (otensor laws x y)) = W.stateMul _ x y := by
  have h1 : ocomp laws ((Diag.wordMul (G := readingGens Ch.ty sp par) U).phys R.unit)
      (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty)) (by simp [wword])
        (W.wword_map_append_ty Ch.ty U U).symm (otensor laws x y)) =
        ocomp laws (W.mulWord (U.map Ch.ty)) (otensor laws x y) :=
    eq_of_heq (heq_ocomp rfl (W.wword_map_append_ty Ch.ty U U) rfl
      (heq_phys_wordMul (G := readingGens Ch.ty sp par) hW U) (heq_ocast _ _ _))
  rw [phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1]
  refine (ocut_ocomp laws _ _ _).symm.trans ?_
  refine (congrArg (ocut R e.1) h1).trans ?_
  refine (ocomp_ocut_right laws e.2.1.1 _ _ (obimod_mulWord hW _).1 (obimod_mulWord hW _).2.1).symm.trans ?_
  have h4 : ocut R e.1 (otensor laws x y) = otensor laws x y := by
    rw [← otensor_ocut_left laws e.2.1.1, hx]
  exact congrArg (ocomp laws (W.mulWord (U.map Ch.ty))) h4

omit hR hrd hri snake in
/-- **The chart turns the multiplication of the string into composition**: for vectors `x`, `y` of the source,
the chart of `m_U (x ⊗ y)`, `m_U` the word product diagram cut by `e`, is `ch x ∘ ch y`. -/
theorem string_mul_act (U : List (Fin p)) {e : W.Atom} {x y : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : x ∈ stringSourceR Ch e U) (hy : y ∈ stringSourceR Ch e U) :
    W.act Ch U (ocomp laws ((Diag.wordMul (G := readingGens Ch.ty sp par) U).phys e.1)
      (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty)) (by simp [wword])
        (W.wword_map_append_ty Ch.ty U U).symm (otensor laws x y))) =
      ocomp laws (W.act Ch U x) (W.act Ch U y) := by
  exact (congrArg (W.act Ch U) (string_mul_state (sp := sp) (par := par) (e := e) (y := y) hW U hx.2.2.2)).trans
    (act_stateMul_of_olin hW hC U hx.2.1 hy.2.1)

/-- **The signed multiplication of the string is the graded tensor product of the `End(S_i)`** (Lemma 15.75): a
reading `ρ` at `e` reads the multiplication of the string cut by `e` so that, for **arbitrary** coordinates `A`,
`B` of both parities, the operator of the product is the product of the operators. -/
theorem string_mul_signed (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {ρ : W.AtomReading Ch.ty sp par e} (hρ : ρ.Laws) (A B : SiteMatrix ℂ (pieceSites sp par) [] U) :
    opOf U (ρ.omega (U ++ U) U (cplx (ocast R (W.wword_map_append_ty Ch.ty U U).symm rfl
      (ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U))
        (ocomp laws (nestMul laws base U) (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))))))) *
        siteKron A B) = opOf U A * opOf U B := by
  rw [string_mul_cut (sp := sp) (par := par) hC hW snake hR hrd hri U he, AtomReading.omega_phys hW hρ,
    Diag.omega_wordMul_eq]
  exact opOf_wordMulMat_mul U A B

end Chart

/-! ### Inner products, adjoints and the unit -/

/-- **The bend trace of `f^* g` is the inner product of the unbent maps**, for right-linear endomorphisms
`f`, `g` of a word. -/
theorem bendTrace_oadj_ocomp_of_olin (T : List (Fin R.letters)) (f g : R.OMap T T) (hf : R.OLin laws f)
    (hg : R.OLin laws g) :
    bendTrace laws T (ocomp laws (oadj laws f) g) =
      ocomp laws (oadj laws (unbendMap laws T f)) (unbendMap laws T g) := by
  unfold bendTrace unbendMap
  rw [tensor_post _ _ hg, oadj_ocomp, oadj_otensor laws f (oid laws _) hf (leftComm_oid laws _),
    oadj_oid, ocomp_assoc, ocomp_assoc, ocomp_assoc]

/-- **The left multiplication by a right-linear state in the nested algebra is its bend on the first leg**:
`ν_T (n ⊗ 1_{T T^v}) = bend(n) ⊗ 1_{T^v}`. -/
theorem heq_nest_state_of_olin (T : List (Fin R.letters)) {n : R.OMap [] (T ++ R.revDual T)}
    (hn : R.OLin laws n) :
    HEq (ocomp laws (ocast R (u' := (T ++ R.revDual T) ++ (T ++ R.revDual T)) (v' := T ++ R.revDual T) (by simp)
          (by simp) (otensor laws (oid laws T) (otensor laws (capWord laws T) (oid laws (R.revDual T)))))
        (ocast R (List.nil_append _) rfl (otensor laws n (oid laws (T ++ R.revDual T)))))
      (otensor laws (bendMap laws T n) (oid laws (R.revDual T))) := by
  have hf : R.OLin laws (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))) :=
    olin_ocast _ _ (olin_otensor hn (olin_oid _))
  refine HEq.trans ?_ (heq_of_eq (tensor_post (otensor laws (oid laws T) (capWord laws T))
    (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))) hf (R.revDual T))).symm
  refine heq_ocomp (by simp) (by simp) (by simp) ((heq_ocast _ _ _).trans (RecordDatum.heq_otensor_assoc _ _ _).symm) ?_
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws T (R.revDual T))).symm).trans ?_
  refine (RecordDatum.heq_otensor_assoc _ _ _).symm.trans ?_
  exact heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- The projection of a word absorbs its multiplication on the left. -/
theorem projWord_mulWord (hW : W.Laws) (ty : Fin p → W.T) (U : List (Fin p)) :
    ocomp laws (W.projWord (U.map ty)) (W.mulWord (U.map ty)) = W.mulWord (U.map ty) := by
  have hm := heq_phys_wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) hW U
  have hd := (phys_proj hW readingGens_laws (R.isCentral_unit laws)
    (Diag.wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) U)).2
  exact eq_of_heq ((heq_ocomp (W.wword_map_append_ty ty U U).symm rfl rfl HEq.rfl hm.symm).trans
    ((heq_of_eq hd).trans hm))

/-- **A right cut passes a left-linear, right-linear map on its right**: `(g f) k = (g k) f`. -/
theorem rcut_ocomp_of_olin {u v w : List (Fin R.letters)} {k : R.Reg → L.K}
    (hk : R.IsCentral k) (g : R.OMap v w) (f : R.OMap u v)
    (hfl : R.LeftLinear f) (hfr : R.OLin laws f) :
    rcut laws k (ocomp laws g f) = ocomp laws (rcut laws k g) f := by
  have hc : R.OBimod laws (ocut R k (oid laws [])) := obimod_ocut hk (obimod_oid laws [])
  have e1 : otensor laws (ocomp laws g f) (ocut R k (oid laws [])) =
      ocomp laws (otensor laws g (ocut R k (oid laws []))) (otensor laws f (oid laws [])) := by
    rw [otensor_ocomp laws _ _ _ _ hfr hc.2.1, ocomp_oid_right]
  apply eq_of_heq
  unfold rcut
  rw [e1, otensor_oid_nil laws f hfl]
  exact (heq_ocast _ _ _).trans (heq_ocomp (List.append_nil u) (List.append_nil v)
    (List.append_nil w) (heq_ocast _ _ _).symm (heq_ocast _ _ _))

section Adjoint

variable {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hC hW in
/-- **The chart carries the left multiplication by a right-linear state to its action on the first leg**:
`P_U L_x = (act_U x ⊗ 1_{T^v}) P_U`. -/
theorem pathChart_stateLeft_of_olin (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : R.OLin laws x) :
    ocomp laws (W.pathChart Ch U) (W.stateLeft (U.map Ch.ty) x) =
      ocomp laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base))))) (W.pathChart Ch U) := by
  have hP := obimod_pathChart hW hC U
  have e1 : HEq (ocomp laws (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))
        (ocast R (List.nil_append _) rfl (otensor laws x (W.projWord (U.map Ch.ty)))))
      (ocomp laws (ocast R (List.nil_append _) rfl (otensor laws (ocomp laws (W.pathChart Ch U) x)
        (oid laws (R.nflat base U)))) (W.pathChart Ch U)) := by
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [otensor_ocomp laws _ _ _ _ hx hP.2.1, pathChart_proj hW hC U]
    refine (heq_state_ocomp _ _ hP.1).symm.trans ?_
    exact heq_ocomp (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl
  apply eq_of_heq
  unfold WholeLifts.stateLeft
  rw [ocomp_assoc, pathChart_mul hW hC U, ← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl e1).trans ?_
  rw [ocomp_assoc]
  refine heq_ocomp rfl rfl rfl ?_ HEq.rfl
  exact (heq_nest_state_of_olin (U.map base) (olin_ocomp hP.2.2 hx)).trans ((heq_otensor rfl (by simp) rfl rfl
    (heq_act_bendMap U x).symm HEq.rfl).trans (heq_ocast _ _ _).symm)

include hC hW snake hR hrd hri in
/-- **The chart of a string keeps inner products** (Lemma 15.75 (T2e)): for vectors `x`, `y` of the string at a cut
`e` from which it is live, the closure over the string of `(ch x)^* ch y` is `x^* y`. -/
theorem string_chart_inner (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : x ∈ stringSourceR Ch e U) (hy : y ∈ stringSourceR Ch e U) :
    bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) =
      ocomp laws (oadj laws x) y := by
  have hP := obimod_pathChart hW hC U
  have hPP : R.OBimod laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U)) :=
    obimod_ocomp (obimod_oadj laws hP) hP
  have hπ := obimod_projWord hW (U.map Ch.ty)
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1 := by
    intro a e' h
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h
    exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrd hk'
  have eT : bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) =
      ocomp laws (oadj laws (ocomp laws (W.pathChart Ch U) x)) (ocomp laws (W.pathChart Ch U) y) := by
    rw [bendTrace_oadj_ocomp_of_olin _ _ _ (olin_act hW hC U hx.2.1) (olin_act hW hC U hy.2.1),
      ← unbendMap_act_of_olin hW hC snake U hx.2.1, ← unbendMap_act_of_olin hW hC snake U hy.2.1]
    apply eq_of_heq
    exact heq_ocomp rfl (nflat_map base U) rfl (heq_oadj rfl (nflat_map base U) (heq_ocast _ _ _).symm)
      (heq_ocast _ _ _).symm
  have hPy : ocomp laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U)) y = y := by
    conv_lhs => rw [← hy.2.2.2]
    rw [ocomp_ocut_right laws he1 _ _ hPP.1 hPP.2.1, ocut_ocomp,
      pathChart_isom hW hC hrd snake hri hlsupp U e k he, ← ocut_ocomp,
      ← ocomp_ocut_right laws he1 _ _ hπ.1 hπ.2.1, hy.2.2.2, hy.2.2.1]
  rw [eT, oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws (W.pathChart Ch U)), hPy]

include hC hW snake hR hrd hri hra in
/-- **The chart of a string keeps adjoints** (Lemma 15.75 (T2e)): for a vector `x` of the string at a cut `e` from
which it is live, the adjoint vector `x♯ = L_x^† u_U` acts by the adjoint of the action of `x`. -/
theorem act_stateAdj_of_olin (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : x ∈ stringSourceR Ch e U) :
    W.act Ch U (W.stateAdj (U.map Ch.ty) x) = oadj laws (W.act Ch U x) := by
  obtain ⟨-, hxl, -, cx⟩ := hx
  have hP := obimod_pathChart hW hC U
  have hPP : R.OBimod laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U)) :=
    obimod_ocomp (obimod_oadj laws hP) hP
  have hπ := obimod_projWord hW (U.map Ch.ty)
  have hm := obimod_mulWord hW (U.map Ch.ty)
  have hu := obimod_unitWord hW (U.map Ch.ty)
  have hΘ := obimod_readerWord_of laws hrd U
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1 := by
    intro a e' h
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h
    exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrd hk'
  set A := W.act Ch U x with hAdef
  set Lx := W.stateLeft (U.map Ch.ty) x with hLdef
  have hAl : R.OLin laws A := olin_act hW hC U hxl
  have hLL : R.LeftLinear Lx := R.leftLinear_compNode laws hm.1 _
  -- the left multiplication is cut by `e`
  have hLcut : ocut R e.1 Lx = Lx := by
    rw [hLdef]
    unfold WholeLifts.stateLeft
    rw [← ocomp_ocut_right laws he1 _ _ hm.1 hm.2.1, ocut_ocast, ← otensor_ocut_left laws he1, cx]
  have hEoid : oadj laws (ocut R e.1 (oid laws (W.wword (U.map Ch.ty)))) =
      ocut R e.1 (oid laws (W.wword (U.map Ch.ty))) := by
    rw [oadj_ocut laws he1 _ (leftComm_oid laws _), e.2.2.1, oadj_oid]
  have h1 : oadj laws Lx = ocomp laws (oadj laws Lx) (ocut R e.1 (oid laws (W.wword (U.map Ch.ty)))) := by
    conv_lhs => rw [← hLcut, ← ocomp_oid_left laws Lx hLL, ocut_ocomp, oadj_ocomp, hEoid]
  have h2 : ocomp laws (oadj laws Lx) (W.projWord (U.map Ch.ty)) = oadj laws Lx := by
    have : ocomp laws (W.projWord (U.map Ch.ty)) Lx = Lx := by
      rw [hLdef]
      unfold WholeLifts.stateLeft
      rw [ocomp_assoc, projWord_mulWord hW]
    conv_rhs => rw [← this]
    rw [oadj_ocomp, oadj_projWord hW]
  have h3 : ocomp laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U))
        (ocut R e.1 (oid laws (W.wword (U.map Ch.ty)))) =
      ocomp laws (W.projWord (U.map Ch.ty)) (ocut R e.1 (oid laws (W.wword (U.map Ch.ty)))) := by
    rw [ocomp_ocut_right laws he1 _ _ hPP.1 hPP.2.1, ocomp_oid_right,
      pathChart_isom hW hC hrd snake hri hlsupp U e k he, ocomp_ocut_right laws he1 _ _ hπ.1 hπ.2.1,
      ocomp_oid_right]
  have h4 : ocomp laws (oadj laws Lx) (oadj laws (W.pathChart Ch U)) =
      ocomp laws (oadj laws (W.pathChart Ch U)) (oadj laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws A (oid laws (R.revDual (U.map base)))))) := by
    rw [← oadj_ocomp, ← oadj_ocomp, hLdef, pathChart_stateLeft_of_olin hC hW U hxl]
  have eΛ : oadj laws (ocast R (nflat_map base U) (nflat_map base U)
      (otensor laws A (oid laws (R.revDual (U.map base))))) =
      ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (oadj laws A) (oid laws (R.revDual (U.map base)))) := by
    rw [← ocast_oadj, oadj_otensor laws _ _ hAl (leftComm_oid laws _), oadj_oid]
  -- the unit cut by `e`
  have hEu : ocomp laws (W.pathChart Ch U) (ocomp laws (ocut R e.1 (oid laws (W.wword (U.map Ch.ty))))
      (W.unitWord (U.map Ch.ty))) =
      ocast R rfl (nflat_map base U) (ocut R e.1 (unbendMap laws (U.map base) (readerWord laws rd U))) := by
    rw [← ocut_ocomp, ocomp_oid_left laws _ hu.1, ocomp_ocut_right laws he1 _ _ hP.1 hP.2.1,
      pathChart_unit hW hC hrd U, ocut_ocast]
  -- the adjoint of the action absorbs the cut by `e`
  have hAcut : ocut R e.1 A = A := by
    rw [hAdef, ← act_ocut hW hC U he1, cx]
  have hAE : oadj laws A = ocomp laws (oadj laws A) (ocut R e.1 (oid laws (U.map base))) := by
    conv_lhs => rw [← hAcut, ← ocomp_oid_left laws A (leftLinear_act U x), ocut_ocomp, oadj_ocomp,
      oadj_ocut laws he1 _ (leftComm_oid laws _), e.2.2.1, oadj_oid]
  have hAEt : otensor laws (oadj laws A) (oid laws (R.revDual (U.map base))) =
      ocomp laws (otensor laws (oadj laws A) (oid laws (R.revDual (U.map base))))
        (ocut R e.1 (oid laws (U.map base ++ R.revDual (U.map base)))) := by
    conv_lhs => rw [hAE, tensor_post _ _ (olin_ocut _ (olin_oid _)), otensor_ocut_left laws he1, otensor_oid_oid]
  have hAΘ : ocomp laws (oadj laws A) (readerWord laws rd U) = oadj laws A := by
    rw [← oadj_readerWord_of hrd hra U, ← oadj_ocomp, hAdef, readerWord_act_of_olin hC hW snake hrd hri U hxl]
  have hΘA : ocomp laws (readerWord laws rd U) (oadj laws A) = oadj laws A := by
    rw [← oadj_readerWord_of hrd hra U, ← oadj_ocomp, hAdef, act_readerWord_of_olin hW hC hrd hR hri snake U hxl]
  have hcupL : R.LeftLinear (unbendMap laws (U.map base) (readerWord laws rd U)) :=
    R.leftLinear_compNode laws (leftLinear_otensor laws _ _) _
  have hV : ocomp laws (otensor laws (oadj laws A) (oid laws (R.revDual (U.map base))))
      (ocut R e.1 (unbendMap laws (U.map base) (readerWord laws rd U))) =
      unbendMap laws (U.map base) (oadj laws A) := by
    have hc : ocut R e.1 (unbendMap laws (U.map base) (readerWord laws rd U)) =
        ocomp laws (ocut R e.1 (oid laws (U.map base ++ R.revDual (U.map base))))
          (unbendMap laws (U.map base) (readerWord laws rd U)) := by
      rw [← ocut_ocomp, ocomp_oid_left laws _ hcupL]
    rw [hc, ocomp_assoc, ← hAEt]
    unfold unbendMap
    rw [ocomp_assoc, ← otensor_ocomp_oid _ _ _ hΘ, hAΘ]
  have hgoal : ocomp laws (W.pathChart Ch U) (W.stateAdj (U.map Ch.ty) x) =
      ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (oadj laws A)) := by
    have key : ocomp laws (W.pathChart Ch U) (ocomp laws (oadj laws Lx) (W.unitWord (U.map Ch.ty))) =
        ocomp laws (nestCorner laws rd U) (ocomp laws (oadj laws (ocast R (nflat_map base U) (nflat_map base U)
          (otensor laws A (oid laws (R.revDual (U.map base)))))) (ocomp laws (W.pathChart Ch U)
            (ocomp laws (ocut R e.1 (oid laws (W.wword (U.map Ch.ty)))) (W.unitWord (U.map Ch.ty))))) := by
      calc ocomp laws (W.pathChart Ch U) (ocomp laws (oadj laws Lx) (W.unitWord (U.map Ch.ty)))
          = ocomp laws (W.pathChart Ch U) (ocomp laws (ocomp laws (oadj laws Lx)
              (ocomp laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U))
                (ocut R e.1 (oid laws (W.wword (U.map Ch.ty)))))) (W.unitWord (U.map Ch.ty))) := by
            rw [h3, ocomp_assoc laws (oadj laws Lx) (W.projWord (U.map Ch.ty)), h2, ← h1]
        _ = ocomp laws (ocomp laws (W.pathChart Ch U) (ocomp laws (oadj laws Lx) (oadj laws (W.pathChart Ch U))))
              (ocomp laws (W.pathChart Ch U) (ocomp laws (ocut R e.1 (oid laws (W.wword (U.map Ch.ty))))
                (W.unitWord (U.map Ch.ty)))) := by
            simp only [ocomp_assoc]
        _ = _ := by
            rw [h4, ocomp_assoc laws (W.pathChart Ch U) (oadj laws (W.pathChart Ch U)),
              pathChart_coisom hW hC hR hrd snake U, ← ocomp_assoc]
    unfold WholeLifts.stateAdj
    rw [← hLdef, key, hEu, eΛ, ← ocast_ocomp laws rfl (nflat_map base U) (nflat_map base U), hV,
      nestCorner_unbendMap_of_olin hrd snake U (olin_oadj hAl), hAΘ, hΘA]
  exact act_eq_of_pathChart_of_olin snake U ⟨leftLinear_oadj laws _, olin_oadj hAl⟩ hgoal

include hW in
/-- **The adjoint of a vector of a string is a vector of the string** (Lemma 15.75 (T2e)): for `x` in the source at
`e`, the adjoint vector `x♯ = L_x^† u_U` is left-linear, right-linear, in the range and cut by `e`; the cut `p = e π`
is absorbed by `L_x` on its input, since `e` is a scalar on the range. -/
theorem stateAdj_mem_stringSourceR (U : List (Fin p)) (e : W.Atom) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : x ∈ stringSourceR Ch e U) : W.stateAdj (U.map Ch.ty) x ∈ stringSourceR Ch e U := by
  obtain ⟨hxl, hxr, hπx, cx⟩ := hx
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hπ := obimod_projWord hW (U.map Ch.ty)
  have hππ := WholeLifts.projWord_idem hW (U.map Ch.ty)
  have hm := obimod_mulWord hW (U.map Ch.ty)
  have hu := obimod_unitWord hW (U.map Ch.ty)
  have hrx : rcut laws e.1 x = x := by
    conv_lhs => rw [← hπx]
    rw [rcut_ocomp_of_olin he1 _ _ hxl hxr, ← WholeLifts.projWord_ocut_eq_rcut W hW e.2.1 (U.map Ch.ty),
      ← ocut_ocomp, hπx, cx]
  have hπp : ocomp laws (W.projWord (U.map Ch.ty)) (ocut R e.1 (W.projWord (U.map Ch.ty))) =
      ocut R e.1 (W.projWord (U.map Ch.ty)) := by
    rw [ocomp_ocut_right laws he1 _ _ hπ.1 hπ.2.1, hππ]
  have hpa : oadj laws (ocut R e.1 (W.projWord (U.map Ch.ty))) = ocut R e.1 (W.projWord (U.map Ch.ty)) := by
    rw [oadj_ocut laws he1 _ hπ.2.1, e.2.2.1, oadj_projWord hW]
  have hpB := obimod_ocut he1 hπ
  have h := otensor_ocomp laws x (W.projWord (U.map Ch.ty)) (oid laws []) (ocut R e.1 (W.projWord (U.map Ch.ty)))
    (olin_oid _) hπ.2.1
  rw [oid_nil_otensor laws _ hpB.1, ocomp_oid_right, hπp, ← otensor_rcut_left laws he1 x _ hπ.1, hrx] at h
  have hLp : ocomp laws (W.stateLeft (U.map Ch.ty) x) (ocut R e.1 (W.projWord (U.map Ch.ty))) =
      W.stateLeft (U.map Ch.ty) x := by
    unfold WholeLifts.stateLeft
    rw [← ocomp_assoc]
    exact congrArg (ocomp laws (W.mulWord (U.map Ch.ty))) h
  have hpL : ocomp laws (ocut R e.1 (W.projWord (U.map Ch.ty))) (oadj laws (W.stateLeft (U.map Ch.ty) x)) =
      oadj laws (W.stateLeft (U.map Ch.ty) x) := by
    have h2 := congrArg (oadj laws) hLp
    rwa [oadj_ocomp, hpa] at h2
  have hpy : ocomp laws (ocut R e.1 (W.projWord (U.map Ch.ty))) (W.stateAdj (U.map Ch.ty) x) =
      W.stateAdj (U.map Ch.ty) x := by
    unfold WholeLifts.stateAdj
    rw [ocomp_assoc, hpL]
  have hπy : ocomp laws (W.projWord (U.map Ch.ty)) (W.stateAdj (U.map Ch.ty) x) = W.stateAdj (U.map Ch.ty) x := by
    rw [← hpy, ocomp_assoc, hπp]
  have hL : R.OLin laws (W.stateLeft (U.map Ch.ty) x) :=
    olin_ocomp hm.2.2 (olin_ocast _ _ (olin_otensor hxr hπ.2.2))
  refine ⟨leftLinear_ocomp_of_left (laws := laws) (leftLinear_oadj laws _) _, olin_ocomp (olin_oadj hL) hu.2.2, hπy, ?_⟩
  conv_rhs => rw [← hpy]
  rw [← ocut_ocomp, hπy]

include hC hW snake hR hrd hri hra in
/-- **The operators of `e T` commuting with the right action are closed under adjoints** (Lemma 15.75 (T2e)), at a
cut from which the string is live: the adjoint of the chart of `x` is the chart of `x♯`. -/
theorem stringTargetR_oadj (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {B : R.OMap (U.map base) (U.map base)} (hB : B ∈ stringTargetR laws rd e.1 U) :
    oadj laws B ∈ stringTargetR laws rd e.1 U := by
  have hb := string_chart_bijective_olin hC hW snake hR hrd hri U he
  obtain ⟨hs, hBx⟩ := hb.2.2.1 B hB
  have h := hb.1 _ (stateAdj_mem_stringSourceR hW U e hs)
  rwa [act_stateAdj_of_olin hC hW snake hR hrd hri hra U he hs, hBx] at h

include hC hW snake hrd in
/-- **The chart of a string keeps the unit** (Lemma 15.75 (T2e)): the unit of the string cut by `e` is a vector
of the string, and it acts as the identity of `e T`, the readers cut by `e`. -/
theorem string_chart_unit (U : List (Fin p)) (e : W.Atom) :
    ocut R e.1 (W.unitWord (U.map Ch.ty)) ∈ stringSourceR Ch e U ∧
      W.act Ch U (ocut R e.1 (W.unitWord (U.map Ch.ty))) = ocut R e.1 (readerWord laws rd U) := by
  have h := neutralAt_cutUnit hW e (U.map Ch.ty)
  exact ⟨⟨h.1.1.1, h.1.1.2.2, projWord_ocomp_of_neutral hW h.1, h.2⟩,
    by rw [act_ocut hW hC U e.2.1.1, act_unitWord hW hC hrd snake U]⟩

end Adjoint

/-! ### The coordinate inverses -/

/-- **The operators of the coordinates**: the operator map is a linear isomorphism of the signed coordinates of a
word, of both parities, onto all the operators on `S_U`, with the operator coordinates as its inverse. -/
def siteOpEquiv {p : ℕ} (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) (U : List (Fin p)) :
    SiteMatrix ℂ (pieceSites sp par) [] U ≃ₗ[ℂ] Matrix (WordIdx sp U) (WordIdx sp U) ℂ where
  toFun := opOf U
  invFun := VerificationData.opCoordsOf par U
  map_add' A B := by
    ext s s'
    simp only [opOf, Matrix.add_apply, mul_add]
  map_smul' c A := by
    ext s s'
    simp only [opOf, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv := opCoordsOf_opOf U
  right_inv := opOf_opCoordsOf U

/-- **The operator of a coordinate unit is a signed matrix unit**: the coordinate at `y`, of parity
`|row y| + |col y|`, is the operator `± E_{row y, col y}`; odd coordinates are odd matrix units. -/
theorem opOf_coordUnit {p : ℕ} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} (U : List (Fin p))
    (y : WordSiteIdx (pieceSites sp par) U) :
    opOf U (Matrix.of fun y' (_ : WordSiteIdx (pieceSites sp par) []) => if y' = y then (1 : ℂ) else 0) = sgn ℂ (spinorDensity.signExp y) •
      Matrix.single (spinorDensity.rowOf y) (spinorDensity.colOf y) (1 : ℂ) ∧
    SymPlGH.Evaluation.Odd.Overlap.wordParity (pieceSites sp par) y =
      Spinor.Homogeneous.spinParity par (spinorDensity.rowOf y) +
        Spinor.Homogeneous.spinParity par (spinorDensity.colOf y) := by
  refine ⟨?_, VerificationData.wordParity_eq_spinParity y⟩
  ext s s'
  simp only [opOf, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases h : siteIdx (parity := par) s s' = y
  · subst h
    simp [rowOf_siteIdx, colOf_siteIdx]
  · have h' : ¬ (spinorDensity.rowOf y = s ∧ spinorDensity.colOf y = s') := by
      rintro ⟨rfl, rfl⟩
      exact h (siteIdx_rowOf_colOf y)
    simp [h, h']

/-! ### Lemma 15.75 (T2e) -/

/-- **Lemma 15.75 (T2e)**: the coordinates at `e`, carried by the transport, are signed coordinates at the cut
reached; the factors of the letters of a string `T` live from `e` act on `e T` together by an isomorphism `ch_T`
of algebras, which keeps inner products and adjoints, from their product onto the operators on `e T` that
commute with the right action; in the coordinates at `e` this product, with its multiplication, is the graded
tensor product of the algebras `End(S_i)`, the algebra of all matrices of `S_1 ⊗ ⋯ ⊗ S_N`, of both parities;
for `T = T₁ T'`, `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` in the carried coordinates, and the closure of the letters of `T₁`
from the left is the partial trace over their factors.

* For every string `T₁` from `e`, reaching `k₁`, the coordinates carried from `e` along `T₁` are a reading at `k₁`;
* the chart `ch_T` maps the vectors of the string (the whole bimodule, all maps from the unit commuting with the
  right action, cut by `e`) into the operators of `e T` commuting with the right action, every such operator is
  the chart of the cut of its bend, and the cut of the bend inverts the chart;
* it is a map of algebras: the multiplication `P^† ν (P ⊗ P)` that it carries to composition, cut by `e`, is the
  word product diagram cut by `e`, and the chart of a product of vectors by it is the composite of their charts;
  the unit of the string cut by `e` is a vector, acting as the identity of `e T`;
* it keeps inner products, `tr_T((ch x)^* ch y) = x^* y`, and adjoints: the source and the target are closed under
  their adjoints, `x ↦ x♯` and `B ↦ B^†`, and `ch(x♯) = (ch x)^†`;
* taking bimodule maps from the unit on both sides, it restricts to the vectors that commute with both actions and
  the operators that commute with both actions;
* a reading at `e` reads the multiplication as the graded tensor product: for all coordinates `A`, `B`, of both
  parities, the operator of the product is the product of the operators, and the operator map is a bijection of
  the coordinates onto all the operators on `S_T`;
* for `T = T₁ T'` and an operator `X = ch_{T'}(b)` of `T'` with the vector `b` at the cut `k₁` reached, the vector
  `u ⊗ x'` of `1 ⊗ X` at `e` has the matrix `1 ⊗ ω(X)`, `ω` the carried coordinates;
* closing the letters of `T₁` from the left takes the matrix of a vector at `e` of an operator of `T₁ T'` to its
  partial trace over the factors of `T₁`, read in the carried coordinates. -/
theorem lemma_15_75_T2e {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
    {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (U : List (Fin V.pieces)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws) :
    (∀ {T₁ : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm rd e T₁ = some k₁ → (carriedReading Ch T₁ ρ k₁).Laws) ∧
    (((∀ x ∈ stringSourceR Ch e U, W.act Ch U x ∈ stringTargetR laws rd e.1 U) ∧
      (∀ B ∈ stringTargetR laws rd e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSourceR Ch e U ∧
        W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B) ∧
      (∀ x ∈ stringSourceR Ch e U, ocut R e.1 (W.bend Ch U (W.act Ch U x)) = x)) ∧
    ocast R (W.wword_map_append_ty Ch.ty U U).symm rfl
      (ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U))
        (ocomp laws (nestMul laws base U) (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))))) =
      (Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1 ∧
    (∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      W.act Ch U (ocomp laws ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1)
        (ocast R (u' := W.wword (([] : List (Fin V.pieces)).map Ch.ty)) (by simp [wword])
          (W.wword_map_append_ty Ch.ty U U).symm (otensor laws x y))) =
        ocomp laws (W.act Ch U x) (W.act Ch U y)) ∧
    (ocut R e.1 (W.unitWord (U.map Ch.ty)) ∈ stringSourceR Ch e U ∧
      W.act Ch U (ocut R e.1 (W.unitWord (U.map Ch.ty))) = ocut R e.1 (readerWord laws rd U))) ∧
    ((∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) =
        ocomp laws (oadj laws x) y) ∧
      (∀ x ∈ stringSourceR Ch e U, W.stateAdj (U.map Ch.ty) x ∈ stringSourceR Ch e U ∧
        W.act Ch U (W.stateAdj (U.map Ch.ty) x) = oadj laws (W.act Ch U x)) ∧
      (∀ B ∈ stringTargetR laws rd e.1 U, oadj laws B ∈ stringTargetR laws rd e.1 U)) ∧
    ((∀ x ∈ stringSource Ch e U, W.act Ch U x ∈ stringTarget laws rd e.1 U) ∧
      (∀ B ∈ stringTarget laws rd e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSource Ch e U ∧
        W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B)) ∧
    ((∀ A B : SiteMatrix ℂ (pieceSites V.spin V.parity) [] U,
      opOf U (ρ.omega (U ++ U) U (cplx ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1)) *
        siteKron A B) = opOf U A * opOf U B) ∧
      Function.Bijective (opOf (spin := V.spin) (parity := V.parity) (𝕜 := ℂ) U)) ∧
    (∀ {T₁ M : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm rd e T₁ = some k₁ →
      ∀ {b : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt k₁ (U := []) b →
      tpAlong Ch T₁ (U := []) (W.transportPath Ch T₁ (U := []) b) = b ∧
      W.NeutralAt e (U := []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b)) ∧
      ocut R e.1 (W.act Ch (T₁ ++ M ++ []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b))) =
        ocut R e.1 (ocast R (by simp) (by simp)
          (otensor laws (otensor laws (readerWord laws rd T₁) (W.act Ch M b)) (readerWord laws rd []))) ∧
      ρ.op (T₁ ++ M ++ []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b)) =
        VerificationData.midOp T₁ [] M ((carriedReading Ch T₁ ρ k₁).op M b)) ∧
    (∀ {T₁ T' : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm rd e T₁ = some k₁ →
      ∀ {x : R.OMap [] (W.wword (([] ++ T₁ ++ T').map Ch.ty))}, W.NeutralAt e (U := []) x →
      W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x) ∧
      (carriedReading Ch T₁ ρ k₁).op T'
          (tpAlong Ch T₁ (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x)) =
        V.mptr [] T₁ T' (ρ.op ([] ++ T₁ ++ T') x)) := by
  have hb := string_chart_bijective_olin hC hW snake hR hrd hri U he
  have hcut := string_mul_cut (sp := V.spin) (par := V.parity) hC hW snake hR hrd hri U he
  have hbi := string_chart_bijective hC hW snake hR hrd hri hra U he
  refine ⟨fun hek => carriedReading_laws hC hW snake hR hrd hri hra hek hρ,
    ⟨⟨hb.1, hb.2.2.1, hb.2.2.2⟩, hcut, fun x hx y hy => string_mul_act hC hW U hx hy,
      string_chart_unit hC hW snake hrd U e⟩,
    ⟨fun x hx y hy => string_chart_inner hC hW snake hR hrd hri U he hx hy,
      fun x hx => ⟨stateAdj_mem_stringSourceR hW U e hx, act_stateAdj_of_olin hC hW snake hR hrd hri hra U he hx⟩,
      fun B hB => stringTargetR_oadj hC hW snake hR hrd hri hra U he hB⟩,
    ⟨hbi.1, hbi.2.2.1⟩, ⟨fun A B => ?_, (siteOpEquiv V.spin V.parity U).bijective⟩,
    fun hek _ hb' => string_one_tensor hC hW snake hR hrd hri hra hek hρ hb',
    fun hek _ hx => closure_left_partial_trace hC hW snake hR hrd hri hra hek hρ hx⟩
  have h := string_mul_signed hC hW snake hR hrd hri U he hρ A B
  rwa [hcut] at h

end SymPlGH.Paper.Section15Steps
