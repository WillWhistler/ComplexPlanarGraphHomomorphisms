module

public import SymPlGH.Evaluation.Odd.Record.PhaseAction
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCorner
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral
public import SymPlGH.Evaluation.Odd.Record.PathGap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole lifts as the neutral side of the phase calculation

See Section 15.

`WholeLifts.phaseAction S Ch c₀`: over the shared data `S`, the whole lifts `W` with local charts `Ch` of the pieces at
the readers of `S` cut by `c₀`: the neutral word of a word of pieces is the word of the whole types of its pieces, with
the range projections, the product, unit and crossing of the whole letters, the unit word, the action of a state
through the chart of its path, and the corner `c₀`. `WholeLifts.phaseAction_laws`: its laws, from the laws of the whole
lifts and of the charts, `c₀` a central self-adjoint idempotent passing the readers, the readers being idempotent
bimodule maps and the bends standard.

Auxiliary: the neutral word of a piece is nonempty when the ambient word of its whole type is
(`phaseAction_nw_ne_nil`); the range projection and the unit word of a concatenation (`projWord_append`,
`unitWord_append`); the unit
word acts as the readers (`act_unitWord`); the readers cut by `c₀` (`cutReaders`): absorbed by the readers on either
side (`readerWord_comp_cutReaders`, `cutReaders_comp_readerWord`), the readers of a nonempty word cut
(`readerWord_cutReaders_cons`), the readers of a word passing the cut (`ocut_readerWord_eq_rcut`), and below the cut the
readers cut on either side and around an operator (`ocut_readerWord_cutReaders`, `rcut_readerWord_cutReaders`,
`ocut_readersAround_cutReaders`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-- **The range projection of a concatenation** is the tensor product of the range projections. -/
theorem projWord_append (hW : W.Laws) : ∀ U V : List W.T,
    W.projWord (U ++ V) = ocast R (W.wword_append U V).symm (W.wword_append U V).symm
      (otensor laws (W.projWord U) (W.projWord V))
  | [], V => by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact (heq_of_eq (oid_nil_otensor laws (W.projWord V) (leftLinear_projWord hW V))).symm
  | t :: U, V => by
    apply eq_of_heq
    refine (W.heq_projWord_cons t (U ++ V)).trans ?_
    refine (heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U V) HEq.rfl
      ((heq_of_eq (projWord_append hW U V)).trans (heq_ocast _ _ _))).trans ?_
    refine (heq_otensor_assoc (W.proj t) (W.projWord U) (W.projWord V)).symm.trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor (W.wword_cons t U).symm (W.wword_cons t U).symm rfl rfl (W.heq_projWord_cons t U).symm
      HEq.rfl

/-- **The unit word of a concatenation** is the tensor product of the unit words. -/
theorem unitWord_append (hW : W.Laws) : ∀ U V : List W.T,
    W.unitWord (U ++ V) = ocast R rfl (W.wword_append U V).symm (otensor laws (W.unitWord U) (W.unitWord V))
  | [], V => by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact (heq_of_eq (oid_nil_otensor laws (W.unitWord V) (obimod_unitWord hW V).1)).symm
  | t :: U, V => by
    apply eq_of_heq
    refine (W.heq_unitWord_cons t (U ++ V)).trans ?_
    refine (heq_otensor rfl rfl rfl (W.wword_append U V) HEq.rfl
      ((heq_of_eq (unitWord_append hW U V)).trans (heq_ocast _ _ _))).trans ?_
    refine (heq_otensor_assoc (W.unit t) (W.unitWord U) (W.unitWord V)).symm.trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor rfl (W.wword_cons t U).symm rfl rfl (W.heq_unitWord_cons t U).symm HEq.rfl

/-- The word projections of equal words are heterogeneously equal. -/
theorem heq_projWord_of_eq {U U' : List W.T} (h : U = U') : HEq (W.projWord U) (W.projWord U') := by
  subst h; rfl

/-- The unit words of equal words are heterogeneously equal. -/
theorem heq_unitWord_of_eq {U U' : List W.T} (h : U = U') : HEq (W.unitWord U) (W.unitWord U') := by
  subst h; rfl

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
variable (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)

include hW hC hrb snake in
/-- **The unit word of a path acts as the readers of the path.** -/
theorem act_unitWord (U : List (Fin p)) : W.act Ch U (W.unitWord (U.map Ch.ty)) = readerWord laws rd U := by
  have hS := obimod_readerWord_of laws hrb U
  have hin : HEq (ocast R rfl (by simp [nflat] : R.nflat base U ++ U.map base =
        U.map base ++ (R.revDual (U.map base) ++ U.map base))
        (otensor laws (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (readerWord laws rd U)))
          (oid laws (U.map base))))
      (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (U.map base))
        (otensor laws (unbendMap laws (U.map base) (readerWord laws rd U)) (oid laws (U.map base)))) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl (nflat_map base U).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_ocast _ _ _).symm)
  apply eq_of_heq
  unfold act
  rw [pathChart_unit hW hC hrb U]
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl hin).trans ?_
  rw [bend_unbendMap laws snake _ _ hS]
  exact heq_ocast _ _ _

end Path

/-! ## The readers cut by a central idempotent passing the letters -/

section CutReaders

variable {p : ℕ} {base : Fin p → Fin R.letters}

variable (R) in
/-- **The readers cut by a central element** `c₀`. -/
def cutReaders (c₀ : R.Reg → L.K) (rd : R.PieceReaders base) : R.PieceReaders base :=
  fun a => ocut R c₀ (rd a)

variable {c₀ : R.Reg → L.K} {rd : R.PieceReaders base} (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
  (hrb : ∀ a, R.OBimod laws (rd a))

include hc₀ hrb in
/-- The cut readers are bimodule maps. -/
theorem obimod_cutReaders (a : Fin p) : R.OBimod laws (cutReaders R c₀ rd a) :=
  obimod_ocut hc₀ (hrb a)

include hc₀ hc₀i hrb in
/-- The cut readers of idempotent readers are idempotent. -/
theorem cutReaders_idem (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) :
    ocomp laws (cutReaders R c₀ rd a) (cutReaders R c₀ rd a) = cutReaders R c₀ rd a := by
  show ocomp laws (ocut R c₀ (rd a)) (ocut R c₀ (rd a)) = ocut R c₀ (rd a)
  rw [← ocut_ocomp, ocomp_ocut_right laws hc₀ _ _ (hrb a).1 (hrb a).2.1, ocut_ocut laws, hc₀i, hri a]

include hc₀ hrb in
/-- **The readers of a word absorb the cut readers of the word.** -/
theorem readerWord_comp_cutReaders (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) : ∀ U : List (Fin p),
    ocomp laws (readerWord laws rd U) (readerWord laws (cutReaders R c₀ rd) U) = readerWord laws (cutReaders R c₀ rd) U
  | [] => ocomp_oid_right laws _
  | a :: U => by
    have h : ocomp laws (rd a) (cutReaders R c₀ rd a) = cutReaders R c₀ rd a := by
      show ocomp laws (rd a) (ocut R c₀ (rd a)) = ocut R c₀ (rd a)
      rw [ocomp_ocut_right laws hc₀ _ _ (hrb a).1 (hrb a).2.1, hri a]
    show ocomp laws (otensor laws (rd a) (readerWord laws rd U))
        (otensor laws (cutReaders R c₀ rd a) (readerWord laws (cutReaders R c₀ rd) U)) =
      otensor laws (cutReaders R c₀ rd a) (readerWord laws (cutReaders R c₀ rd) U)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_cutReaders hc₀ hrb a) (obimod_readerWord_of laws hrb U),
      readerWord_comp_cutReaders hri U, h]

include hc₀ hc₀i hrb in
/-- **The cut readers of a nonempty word are the readers of the word cut**, the readers passing the cut. -/
theorem readerWord_cutReaders_cons (hpass : ∀ a, ocut R c₀ (rd a) = rcut laws c₀ (rd a)) :
    ∀ (a : Fin p) (U : List (Fin p)),
      readerWord laws (cutReaders R c₀ rd) (a :: U) = ocut R c₀ (readerWord laws rd (a :: U))
  | a, [] => otensor_ocut_left laws hc₀ (rd a) (oid laws [])
  | a, b :: U => by
    show otensor laws (ocut R c₀ (rd a)) (readerWord laws (cutReaders R c₀ rd) (b :: U)) =
      ocut R c₀ (otensor laws (rd a) (readerWord laws rd (b :: U)))
    rw [readerWord_cutReaders_cons hpass b U,
      ← otensor_rcut_left laws hc₀ _ _ (obimod_readerWord_of laws hrb (b :: U)).1, rcut_ocut laws hc₀, ← hpass a,
      ocut_ocut laws, hc₀i, otensor_ocut_left laws hc₀]

include hc₀ hc₀i hrb in
/-- **Below the cut, the cut readers of a word are its readers.** -/
theorem ocut_readerWord_cutReaders (hpass : ∀ a, ocut R c₀ (rd a) = rcut laws c₀ (rd a)) {e : R.Reg → L.K}
    (he : R.prod e c₀ = e) : ∀ U : List (Fin p),
      ocut R e (readerWord laws (cutReaders R c₀ rd) U) = ocut R e (readerWord laws rd U)
  | [] => rfl
  | a :: U => by rw [readerWord_cutReaders_cons hc₀ hc₀i hrb hpass a U, ocut_ocut laws, he]

include hc₀ hrb in
/-- **The cut readers are self-adjoint**, the readers and `c₀` being self-adjoint. -/
theorem cutReaders_adj (hc₀s : R.star c₀ = c₀) (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) :
    oadj laws (cutReaders R c₀ rd a) = cutReaders R c₀ rd a := by
  show oadj laws (ocut R c₀ (rd a)) = ocut R c₀ (rd a)
  rw [oadj_ocut laws hc₀ _ (hrb a).2.1, hc₀s, hra a]

include hc₀ hrb in
/-- **The cut readers of a word absorb the readers of the word.** -/
theorem cutReaders_comp_readerWord (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) : ∀ U : List (Fin p),
    ocomp laws (readerWord laws (cutReaders R c₀ rd) U) (readerWord laws rd U) = readerWord laws (cutReaders R c₀ rd) U
  | [] => ocomp_oid_right laws _
  | a :: U => by
    have h : ocomp laws (cutReaders R c₀ rd a) (rd a) = cutReaders R c₀ rd a := by
      show ocomp laws (ocut R c₀ (rd a)) (rd a) = ocut R c₀ (rd a)
      rw [← ocut_ocomp, hri a]
    show ocomp laws (otensor laws (cutReaders R c₀ rd a) (readerWord laws (cutReaders R c₀ rd) U))
        (otensor laws (rd a) (readerWord laws rd U)) =
      otensor laws (cutReaders R c₀ rd a) (readerWord laws (cutReaders R c₀ rd) U)
    rw [otensor_ocomp_obimod laws _ _ _ _ (hrb a) (obimod_readerWord_of laws (obimod_cutReaders hc₀ hrb) U),
      cutReaders_comp_readerWord hri U, h]

include hc₀ in
/-- **The readers of a word pass the cut**, when the readers of the pieces pass it. -/
theorem ocut_readerWord_eq_rcut (hpass : ∀ a, ocut R c₀ (rd a) = rcut laws c₀ (rd a)) : ∀ U : List (Fin p),
    ocut R c₀ (readerWord laws rd U) = rcut laws c₀ (readerWord laws rd U)
  | [] => (rcut_eq_ocut_of_nil hc₀ (obimod_oid laws [])).symm
  | a :: U => by
    show ocut R c₀ (otensor laws (rd a) (readerWord laws rd U)) =
      rcut laws c₀ (otensor laws (rd a) (readerWord laws rd U))
    rw [← otensor_ocut_left laws hc₀, hpass a,
      otensor_rcut_left laws hc₀ _ _ (leftLinear_readerWord (laws := laws) rd U), ocut_readerWord_eq_rcut hpass U,
      otensor_rcut_right]

include hc₀ hc₀i hrb in
/-- **Below the cut, the right cut of the cut readers of a word is that of its readers.** -/
theorem rcut_readerWord_cutReaders (hpass : ∀ a, ocut R c₀ (rd a) = rcut laws c₀ (rd a)) {e : R.Reg → L.K}
    (hec : R.IsCentral e) (he : R.prod e c₀ = e) : ∀ U : List (Fin p),
      rcut laws e (readerWord laws (cutReaders R c₀ rd) U) = rcut laws e (readerWord laws rd U)
  | [] => rfl
  | a :: U => by
    rw [readerWord_cutReaders_cons hc₀ hc₀i hrb hpass a U, ocut_readerWord_eq_rcut hc₀ hpass, rcut_rcut hc₀ hec,
      prod_comm_of_central hc₀, he]

include hc₀ hc₀i hrb in
/-- **Below the cut, the cut readers around an operator are the readers around it**, the operator passing the cut on
the right. -/
theorem ocut_readersAround_cutReaders (hpass : ∀ a, ocut R c₀ (rd a) = rcut laws c₀ (rd a)) {e : R.Reg → L.K}
    (hec : R.IsCentral e) (he : R.prod e c₀ = e) (Lw M Rw : List (Fin p)) {B : R.OMap (M.map base) (M.map base)}
    (hB : rcut laws c₀ B = B) :
    ocut R e (otensor laws (otensor laws (readerWord laws (cutReaders R c₀ rd) Lw) B)
        (readerWord laws (cutReaders R c₀ rd) Rw)) =
      ocut R e (otensor laws (otensor laws (readerWord laws rd Lw) B) (readerWord laws rd Rw)) := by
  have hRw : otensor laws (otensor laws (readerWord laws (cutReaders R c₀ rd) Lw) B)
      (readerWord laws (cutReaders R c₀ rd) Rw) =
      otensor laws (otensor laws (readerWord laws (cutReaders R c₀ rd) Lw) B) (readerWord laws rd Rw) := by
    cases Rw with
    | nil => rfl
    | cons b Rw =>
      rw [readerWord_cutReaders_cons hc₀ hc₀i hrb hpass b Rw,
        ← otensor_rcut_left laws hc₀ _ _ (leftLinear_readerWord (laws := laws) rd (b :: Rw)), ← otensor_rcut_right,
        hB]
  rw [hRw, ← otensor_ocut_left laws hec (otensor laws (readerWord laws (cutReaders R c₀ rd) Lw) B),
    ← otensor_ocut_left laws hec (readerWord laws (cutReaders R c₀ rd) Lw),
    ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass he, otensor_ocut_left laws hec, otensor_ocut_left laws hec]

end CutReaders

variable (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K)

/-- **The neutral side of the whole lifts** (Lemma 15.17): the word of whole types of a word of pieces, the
range projections, the product and unit of the whole letters, their crossing, the unit word, the action of the
states through the chart of the path, and the corner `c₀`. The charts are those of the readers cut by `c₀`. -/
def phaseAction : PhaseAction S where
  nw U := W.wword (U.map Ch.ty)
  nw_nil := rfl
  nw_append U U' := by simp [WholeLifts.wword]
  projWord U := W.projWord (U.map Ch.ty)
  mul a := ocast R (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) (W.mul (Ch.ty a))
  unit a := ocast R rfl (by simp [WholeLifts.wword]) (W.unit (Ch.ty a))
  symm a c := ocast R (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) (W.cross (Ch.ty a) (Ch.ty c))
  unitState U := W.unitWord (U.map Ch.ty)
  act U := W.actLinW Ch U
  corner := c₀

variable {S Ch}

/-- **The neutral word of a piece is nonempty** when the ambient word of its whole type is. -/
theorem phaseAction_nw_ne_nil (hword : ∀ b, W.word (Ch.ty b) ≠ []) (b : Fin S.pieces) :
    (phaseAction S Ch c₀).nw [b] ≠ [] := by
  show W.wword [Ch.ty b] ≠ []
  simpa [WholeLifts.wword] using hword b

/-- **The laws of the neutral side of the whole lifts at the cut readers** (Section 15): the
charts being those of the readers cut by `c₀`, a central self-adjoint idempotent passing the readers, from the laws of
the whole lifts and of the charts, the readers being idempotent bimodule maps and the bends standard. -/
theorem phaseAction_laws_cut {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)} (hW : W.Laws)
    (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (S.reader a))
    (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a) (snake : R.Snake) (hc₀ : R.IsCentral c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a)) :
    (phaseAction S Ch c₀).Laws where
  projWord_nil := rfl
  projWord_append U U' := by
    apply eq_of_heq
    refine (heq_projWord_of_eq (List.map_append ..)).trans ?_
    rw [projWord_append hW]
    exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
  projWord_idem U := projWord_idem hW (U.map Ch.ty)
  projWord_adj U := oadj_projWord hW (U.map Ch.ty)
  obimod_projWord U := obimod_projWord hW (U.map Ch.ty)
  unitState_nil := rfl
  unitState_append U U' := by
    apply eq_of_heq
    refine (heq_unitWord_of_eq (List.map_append ..)).trans ?_
    rw [unitWord_append hW]
    exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
  unitState_single a := by
    show W.unitWord [Ch.ty a] = ocast R rfl (by simp [WholeLifts.wword]) (W.unit (Ch.ty a))
    exact eq_of_heq ((heq_unitWord_single hW (Ch.ty a)).trans (heq_ocast _ _ _).symm)
  corner_central := hc₀
  corner_idem := hc₀i
  corner_star := hc₀s
  obimod_reader := hrb
  obimod_act U x hx := obimod_act hW hC U hx
  act_ocut U _ hz x := act_ocut hW hC U hz x
  readerWord_act U x hx := by
    have h1 := readerWord_act hW hC (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) snake U hx
    exact (congrArg (ocomp laws (readerWord laws S.reader U)) h1.symm).trans ((ocomp_assoc laws _ _ _).trans
      ((congrArg (fun F => ocomp laws F (W.act Ch U x)) (readerWord_comp_cutReaders hc₀ hrb hri U)).trans h1))
  act_unitState U := by
    show ocut R c₀ (W.act Ch U (W.unitWord (U.map Ch.ty))) = ocut R c₀ (readerWord laws S.reader U)
    rw [act_unitWord hW hC (obimod_cutReaders hc₀ hrb) snake U]
    exact ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass hc₀i U

/-- **The laws of the neutral side of the whole lifts** (Section 15), from the laws of the whole
lifts and of the charts of the readers cut by the corner `c₀`, a central self-adjoint idempotent passing the readers,
the readers of the pieces being idempotent bimodule maps and the bends standard. -/
theorem phaseAction_laws {c₀ : R.Reg → L.K} (hW : W.Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hrb : ∀ a, R.OBimod laws (S.reader a))
    (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a) (snake : R.Snake) (hc₀ : R.IsCentral c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a)) :
    (phaseAction S Ch c₀).Laws := by
  obtain rfl : rd₀ = cutReaders R c₀ S.reader := funext hrd
  exact phaseAction_laws_cut hW hC hrb hri snake hc₀ hc₀i hc₀s hpass

/-! ## The member at an atom -/

/-- **The neutral maps at an atom**, as a subspace. -/
def neutralAtSpan (e : W.Atom) (U U' : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword U')) where
  carrier := {f | W.NeutralAt e f}
  add_mem' {f g} hf hg := ⟨neutralMap_add hf.1 hg.1, by rw [ocut_add, hf.2, hg.2]⟩
  zero_mem' := ⟨neutralMap_zero, ocut_zero e.1⟩
  smul_mem' c f hf := ⟨neutralMap_smul c hf.1, by rw [ocut_smul, hf.2]⟩

/-- A map is in the neutral span at an atom exactly when it is neutral there. -/
theorem mem_neutralAtSpan {e : W.Atom} {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} :
    f ∈ neutralAtSpan e U U' ↔ W.NeutralAt e f := Iff.rfl

variable (S Ch) in
/-- **The member of the whole lifts at an atom** (Lemmas 15.16 and 15.17): the atom `e`, below the corner `c₀`,
as the component, every piece read, the neutral maps at `e` as the actual maps, and the reading of a reading at `e`
with the spin spaces and parities of `S` as the fibre; the neutral maps of the empty word at `e` being the scalars on
`e`. -/
def atomComp (hW : W.Laws) (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (ρ : W.AtomReading Ch.ty S.spin S.parity e)
    (hρ : ρ.Laws) (hscalar : ∀ f : R.OMap [] [], W.NeutralAt e (U := []) (U' := []) f →
      ∃ c : L.K, f = c • ocut R e.1 (oid laws [])) :
    PhaseComp (phaseAction S Ch c₀) where
  comp := e.1
  comp_central := e.2.1.1
  comp_idem := e.2.2.2.1
  comp_star := e.2.2.1
  comp_ne_zero := e.2.2.2.2.1
  comp_corner := he
  Live _ := True
  dead_zero _ h := (h trivial).elim
  actual U U' := neutralAtSpan e (U.map Ch.ty) (U'.map Ch.ty)
  omega U U' := ρ.omega U U'
  actual_cut _ _ _ hf := hf.2
  actual_proj _ _ _ hf := hf.1.2.1
  actual_bimodule _ hf := hf.1.1
  id_mem U := ⟨neutralMap_ocut hW e.2.1 (neutralMap_projWord hW _),
    (ocut_ocut laws e.1 e.1 _).trans (congrArg (fun z => ocut R z ((phaseAction S Ch c₀).projWord U)) e.2.2.2.1)⟩
  mul_mem a := ⟨neutralMap_ocut hW e.2.1 (neutralMap_mul hW (Ch.ty a)),
    (ocut_ocut laws e.1 e.1 _).trans (congrArg (fun z => ocut R z ((phaseAction S Ch c₀).mul a)) e.2.2.2.1)⟩
  unit_mem a := ⟨neutralMap_ocut hW e.2.1 (neutralMap_unit hW (Ch.ty a)),
    (ocut_ocut laws e.1 e.1 _).trans (congrArg (fun z => ocut R z ((phaseAction S Ch c₀).unit a)) e.2.2.2.1)⟩
  symm_mem a c := ⟨neutralMap_ocut hW e.2.1 (neutralMap_cross hW (Ch.ty a) (Ch.ty c)),
    (ocut_ocut laws e.1 e.1 _).trans (congrArg (fun z => ocut R z ((phaseAction S Ch c₀).symm a c)) e.2.2.2.1)⟩
  comp_mem f _ hf hg := ⟨neutralMap_ocomp hW hf.1 hg.1,
    (ocut_ocomp laws _ _ _).trans (congrArg (fun G => ocomp laws G f) hg.2)⟩
  tensor_mem f g hf hg := ⟨neutralMap_of_heq (List.map_append ..).symm (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (neutralMap_otensor hW hf.1 hg.1),
    (ocut_ocast _ _ _ _).trans (congrArg (ocast R _ _)
      ((otensor_ocut_left laws e.2.1.1 f g).symm.trans (congrArg (fun F => otensor laws F g) hf.2)))⟩
  adj_mem f hf := ⟨neutralMap_oadj hW hf.1,
    ((congrArg (oadj laws) hf.2.symm).trans ((oadj_ocut laws e.2.1.1 f hf.1.1.2.1).trans
      (congrArg (fun z => ocut R z (oadj laws f)) e.2.2.1))).symm⟩
  omega_comp f g hf hg := hρ.omega_comp f g hf hg
  omega_id U _ := hρ.omega_id U
  omega_tensor f g hf hg := hρ.omega_tensor f g hf hg
  omega_adj f hf := hρ.omega_adj f hf
  omega_faithful_span s z hs h := hρ.omega_faithful s z hs h
  omega_even f hf := hρ.omega_even f hf
  omega_mul a _ := hρ.omega_mul a
  omega_unit a _ := hρ.omega_unit a
  omega_symm a c _ _ := hρ.omega_cross a c
  unit_scalar g hg := hscalar g hg

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
