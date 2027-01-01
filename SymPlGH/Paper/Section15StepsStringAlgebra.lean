module

public import SymPlGH.Paper.Section15StepsTransportString
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.PathMul

/-!
# Lemma 15.75 ((T2) transport along a string): the algebra of a string is the whole graded tensor product

Let `T = Y₁ ⋯ Y_N` be a string of pieces and `e` a cut from which it is live (`W.trm rd e T = some k`).
The source of the chart of the string, `A₁ ⊗ ⋯ ⊗ A_N` cut by `e`, is the space of the vectors of the
string: the bimodule maps from the unit into the product of the lifted algebras of the letters, in its
range, cut by `e` (`stringSource`); no parity is imposed, its coordinate spaces being the whole
`End(S_k)`. The target is the space of the operators of `e T` that commute with the right action: the
bimodule endomorphisms of the string in the range of the projections of its pieces, cut by `e`
(`stringTarget`).

* `string_chart_bijective`: **the chart `ch_T` of the string is a bijection from its source onto all the
  operators of `e T` that commute with the right action**: it maps the source into the target, it respects
  products (formed with the passages of the factors), every operator of the target is the chart of the
  cut of its bend, and the cut of the bend of the chart of a vector is the vector.
* `string_chart_finrank`: **the dimension count**: the source and the target have the same dimension; the
  chart is a linear isomorphism between them (`stringChartEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (Ch : W.LocalCharts rd) (hW : W.Laws) in
/-- **The source of the chart of a string at a cut**: the vectors of the string, bimodule maps from the
unit into the product of the lifted algebras of its letters, in its range, cut by `e`. -/
def stringSource (e : W.Atom) (U : List (Fin p)) : Submodule L.K (R.OMap [] (W.wword (U.map Ch.ty))) where
  carrier := {x | R.OBimod laws x ∧ ocomp laws (W.projWord (U.map Ch.ty)) x = x ∧ ocut R e.1 x = x}
  add_mem' := by
    rintro x y ⟨hx, px, cx⟩ ⟨hy, py, cy⟩
    exact ⟨obimod_add hx hy, by rw [ocomp_add_right, px, py], by rw [ocut_add, cx, cy]⟩
  zero_mem' := ⟨obimod_zero, ocomp_zero_right laws _, ocut_zero _⟩
  smul_mem' := by
    rintro c x ⟨hx, px, cx⟩
    exact ⟨obimod_smul c hx, by rw [ocomp_smul_right, px], by rw [ocut_smul, cx]⟩

variable (laws) in
/-- **The target of the chart of a string at a cut**: the operators of `e T` that commute with the right
action, the bimodule endomorphisms of the string in the range of the projections of its pieces, cut
by `e`. -/
def stringTarget (rd : R.PieceReaders base) (e : R.Reg → L.K) (U : List (Fin p)) :
    Submodule L.K (R.OMap (U.map base) (U.map base)) where
  carrier := {B | R.OBimod laws B ∧ ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)) = B ∧
    ocut R e B = B}
  add_mem' := by
    rintro x y ⟨hx, px, cx⟩ ⟨hy, py, cy⟩
    exact ⟨obimod_add hx hy, by rw [ocomp_add_left, ocomp_add_right, px, py], by rw [ocut_add, cx, cy]⟩
  zero_mem' := ⟨obimod_zero, by rw [ocomp_zero_left, ocomp_zero_right], ocut_zero _⟩
  smul_mem' := by
    rintro c x ⟨hx, px, cx⟩
    exact ⟨obimod_smul c hx, by rw [ocomp_smul_left, ocomp_smul_right, px], by rw [ocut_smul, cx]⟩

section Chart

variable {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hC hW snake hR hrd hri hra

omit hra in
/-- `bend (ch x)` is `x` at a cut from which the string is live, for every vector `x` of the string. -/
theorem bend_act_live_of_proj (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x)
    (hpx : ocomp laws (W.projWord (U.map Ch.ty)) x = x) :
    ocut R e.1 (W.bend Ch U (W.act Ch U x)) = ocut R e.1 x := by
  have hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1 := by
    intro a e' h
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h
    exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrd hk'
  rw [bend_act hW hC snake U hx, ocomp_assoc, ocut_ocomp, pathChart_isom hW hC hrd snake hri hlsupp U e k he,
    ← ocut_ocomp, hpx]

/-- **The chart of a string is a bijection onto the operators commuting with the right action** (Lemma
15.75): at a cut `e` from which the string `U` is live, the chart `ch_U` maps the vectors of the string
(the source, all parities) into the operators of `e U` that commute with the right action, respects
products, and is inverted by the cut of the bend. -/
theorem string_chart_bijective (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    (∀ x ∈ stringSource Ch e U, W.act Ch U x ∈ stringTarget laws rd e.1 U) ∧
    (∀ x ∈ stringSource Ch e U, ∀ y ∈ stringSource Ch e U,
      W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y)) ∧
    (∀ B ∈ stringTarget laws rd e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSource Ch e U ∧
      W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B) ∧
    (∀ x ∈ stringSource Ch e U, ocut R e.1 (W.bend Ch U (W.act Ch U x)) = x) := by
  have hP := obimod_pathChart hW hC U
  have hπ := obimod_projWord hW (U.map Ch.ty)
  have he1 : R.IsCentral e.1 := e.2.1.1
  refine ⟨fun x ⟨hx, _, cx⟩ => ⟨obimod_act hW hC U hx, ?_, ?_⟩, fun x ⟨hx, _⟩ y ⟨hy, _⟩ =>
    act_stateMul hW hC U hx hy, fun B ⟨hB, hBr, cB⟩ => ⟨⟨?_, ?_, ocut_ocut_atom e _⟩, ?_⟩,
    fun x ⟨hx, px, cx⟩ => ?_⟩
  · rw [act_readerWord hW hC hrd hR hri snake U hx, readerWord_act hW hC hrd hri snake U hx]
  · rw [← act_ocut hW hC U he1, cx]
  · exact obimod_ocut he1 (obimod_ocomp (obimod_oadj laws hP) (obimod_ocast _ _ (obimod_unbendMap laws _ hB)))
  · have hπP : ocomp laws (W.projWord (U.map Ch.ty)) (oadj laws (W.pathChart Ch U)) =
        oadj laws (W.pathChart Ch U) := by
      rw [← oadj_projWord hW, ← oadj_ocomp, pathChart_proj hW hC U]
    rw [ocomp_ocut_right laws he1 _ _ hπ.1 hπ.2.1]
    unfold bend
    rw [ocomp_assoc, hπP]
  · rw [act_bend_ocut hW hC hR hrd snake U he1 hB hBr, cB]
  · rw [bend_act_live_of_proj hC hW snake hR hrd hri U he hx px, cx]

/-- **The chart of a string as a linear isomorphism** from its source onto the operators of `e U` that
commute with the right action. -/
def stringChartEquiv (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    stringSource Ch e U ≃ₗ[L.K] stringTarget laws rd e.1 U :=
  LinearEquiv.ofBijective
    (((W.actLinW Ch U).comp (stringSource Ch e U).subtype).codRestrict (stringTarget laws rd e.1 U)
      (fun x => (string_chart_bijective hC hW snake hR hrd hri hra U he).1 x.1 x.2))
    ⟨fun x y hxy => by
      have h := (string_chart_bijective hC hW snake hR hrd hri hra U he).2.2.2
      have hv : W.act Ch U x.1 = W.act Ch U y.1 := congrArg Subtype.val hxy
      apply Subtype.ext
      rw [← h x.1 x.2, ← h y.1 y.2, hv],
     fun B => by
      obtain ⟨hs, hB⟩ := (string_chart_bijective hC hW snake hR hrd hri hra U he).2.2.1 B.1 B.2
      exact ⟨⟨_, hs⟩, Subtype.ext hB⟩⟩

/-- **The dimension count** (Lemma 15.75): the source of the chart of a string, the whole graded tensor
product of the algebras of its letters cut by `e`, has the dimension of the space of the operators of
`e U` that commute with the right action. -/
theorem string_chart_finrank (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) :
    Module.finrank L.K (stringSource Ch e U) = Module.finrank L.K (stringTarget laws rd e.1 U) :=
  (stringChartEquiv hC hW snake hR hrd hri hra U he).finrank_eq

end Chart

end SymPlGH.Paper.Section15Steps
