module

public import SymPlGH.Paper.Section15TwistTable
public import SymPlGH.Paper.Section15TwistVerShared
public import SymPlGH.Evaluation.Odd.Record.ChartSlot
public import SymPlGH.Evaluation.Odd.Record.TermSlotMove
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPartsInput
public import SymPlGH.Evaluation.Odd.Record.TermTensor
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseDataOf

/-!
# The densities at a moved cut are the twisted densities (Section 15, the form at every cut)

A slot permutation `g` carries a cut `e'` to the cut `e = α_g e'`, the readers of shared data to
their twists by `g` (`VerShared.slotTwist`), and a shaped input `x` to the input `x.moved g` with
conjugated slot labels and moved reader slots. The tree and cap densities of `x` at `e`, compressed
by the projections onto the pieces of the moved readers, are the twists by `g` of those of
`x.moved g⁻¹` at `e'`:

* `termOf_movedLabels_eq_otwist`: the term of an expression with labels moved by `g` is the twist of
  its term;
* `readerWord_twistReaders`, `pieceProj_twistReaders`: the word of the twisted readers is the twisted
  word, and the projection onto the pieces at `α_g z` is the twisted projection at `z`;
* `PhaseComp.stateDensity_twist`, `PhaseComp.costateDensity_twist`: at two members of the phase
  calculation over the shared data and their move by `g`, whose components are `z` and `α_g z`, the
  compressed densities of a twisted state (costate) are the twisted densities;
* `PhaseComp.stateDensity_moved`, `PhaseComp.costateDensity_moved`: the tree and cap densities of a
  shaped input at the moved member are the twists of those of the input moved by `g⁻¹`; one vanishes
  exactly when the other does (`stateDensity_moved_eq_zero_iff`, `costateDensity_moved_eq_zero_iff`).
* `WholeLifts.atomMember_stateDensity_moved`, `WholeLifts.atomMember_costateDensity_moved`: the same at
  the members of the whole lifts at an atom `e'` and at an atom `e` with `e = α_g e'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

namespace RecordDatum

/-- **The slot twist of any opened map is left linear**: it is extended on the left from its value at
the unit. -/
theorem leftLinear_otwist (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    R.LeftLinear (otwist laws g f) :=
  R.leftLinear_leftExtend laws _

/-- **The term of an expression with labels moved by `g` is the slot twist of its term.** -/
theorem termOf_movedLabels_eq_otwist (g : R.Perms) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Record.termOf R laws e (VerificationInput.movedLabels g e ℓ) = otwist laws g (Record.termOf R laws e ℓ) := by
  exact (RecordDatum.termOf_movedLabels R laws g e ℓ).trans
    (otwist_eq_moveRef laws g (leftLinear_termOf' laws e ℓ)).symm

/-- **The term of an expression is the slot twist of the term with the labels moved by `g⁻¹`.** -/
theorem termOf_eq_otwist_movedLabels_inv (g : R.Perms) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Record.termOf R laws e ℓ = otwist laws g (Record.termOf R laws e (VerificationInput.movedLabels g⁻¹ e ℓ)) := by
  rw [← termOf_movedLabels_eq_otwist, VerificationInput.movedLabels_movedLabels, mul_inv_cancel,
    VerificationInput.movedLabels_one]

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The word of the twisted readers is the twisted word of the readers.** -/
theorem readerWord_twistReaders (g : R.Perms) (rd : R.PieceReaders base) :
    ∀ U : List (Fin p), readerWord laws (twistReaders laws g rd) U = otwist laws g (readerWord laws rd U)
  | [] => (otwist_oid laws g []).symm
  | a :: U => by
    show otensor laws (otwist laws g (rd a)) (readerWord laws (twistReaders laws g rd) U) =
      otwist laws g (otensor laws (rd a) (readerWord laws rd U))
    rw [readerWord_twistReaders g rd U, otwist_otensor]

/-- **The projection onto the pieces of the twisted readers at `α_g z` is the twisted projection at
`z`.** -/
theorem pieceProj_twistReaders (g : R.Perms) (rd : R.PieceReaders base) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (U : List (Fin p)) :
    pieceProj laws (twistReaders laws g rd) (R.slotAction g *ᵥ z) U = otwist laws g (pieceProj laws rd z U) := by
  unfold pieceProj
  rw [otwist_ocut laws g hz, readerWord_twistReaders]

/-- The projection onto the pieces at a central element is left linear. -/
theorem leftLinear_pieceProj (rd : R.PieceReaders base) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (U : List (Fin p)) : R.LeftLinear (pieceProj laws rd z U) :=
  leftLinear_ocut laws hz (leftLinear_readerWord (laws := laws) rd U)

/-- **The compression of a cut operator by the projections onto the pieces commutes with the twist**:
at `α_g z` with the twisted readers it is the twist of the compression at `z`. -/
theorem compress_twistReaders (g : R.Perms) (rd : R.PieceReaders base) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (U : List (Fin p)) {M : R.OMap (U.map base) (U.map base)} (hM : R.LeftLinear M) :
    ocomp laws (pieceProj laws (twistReaders laws g rd) (R.slotAction g *ᵥ z) U)
        (ocomp laws (ocut R (R.slotAction g *ᵥ z) (otwist laws g M))
          (pieceProj laws (twistReaders laws g rd) (R.slotAction g *ᵥ z) U)) =
      otwist laws g (ocomp laws (pieceProj laws rd z U) (ocomp laws (ocut R z M) (pieceProj laws rd z U))) := by
  rw [pieceProj_twistReaders laws g rd hz, otwist_ocomp laws g (leftLinear_pieceProj laws rd hz U),
    otwist_ocomp laws g (leftLinear_ocut laws hz hM), otwist_ocut laws g hz]

/-- A left-linear map with zero slot twist is zero. -/
theorem eq_zero_of_otwist_eq_zero' (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v}
    (hf : R.LeftLinear f) (h : otwist laws g f = 0) : f = 0 := by
  rw [← otwist_inv_otwist laws g hf, h]
  exact (otwistL laws g⁻¹ u v).map_zero

end RecordDatum

namespace PhaseComp

variable {laws} {V : VerShared R laws} {A : PhaseAction V} {g : R.Perms} {A' : PhaseAction (V.slotTwist g)}
  (C : PhaseComp A) (C' : PhaseComp A')

/-- **The compressed density of a twisted state at the moved member is the twisted density**: at a
member `C` over the shared data and a member `C'` over the data moved by `g` whose component is
`α_g` of that of `C`. -/
theorem stateDensity_twist (hc : C'.comp = R.slotAction g *ᵥ C.comp) (U : List (Fin V.pieces))
    {t : R.OMap [] (U.map V.base)} (ht : R.LeftLinear t) :
    C'.stateDensity U (otwist laws g t) = otwist laws g (C.stateDensity U t) := by
  show ocomp laws (pieceProj laws (twistReaders laws g V.reader) C'.comp U)
      (ocomp laws (ocut R C'.comp (ocomp laws (otwist laws g t) (oadj laws (otwist laws g t))))
        (pieceProj laws (twistReaders laws g V.reader) C'.comp U)) = _
  rw [hc, ← otwist_oadj, ← otwist_ocomp laws g ht]
  exact compress_twistReaders laws g V.reader C.comp_central U (leftLinear_ocomp_of_left laws ht _)

/-- **The compressed density of a twisted costate at the moved member is the twisted density.** -/
theorem costateDensity_twist (hc : C'.comp = R.slotAction g *ᵥ C.comp) (U : List (Fin V.pieces))
    (c : R.OMap (U.map V.base) []) :
    C'.costateDensity U (otwist laws g c) = otwist laws g (C.costateDensity U c) := by
  show ocomp laws (pieceProj laws (twistReaders laws g V.reader) C'.comp U)
      (ocomp laws (ocut R C'.comp (ocomp laws (oadj laws (otwist laws g c)) (otwist laws g c)))
        (pieceProj laws (twistReaders laws g V.reader) C'.comp U)) = _
  rw [hc, ← otwist_oadj, ← otwist_ocomp laws g (leftLinear_oadj laws c)]
  exact compress_twistReaders laws g V.reader C.comp_central U (leftLinear_ocomp_of_left laws (leftLinear_oadj laws c) _)

theorem leftLinear_stateDensity (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base)) :
    R.LeftLinear (C.stateDensity U t) :=
  leftLinear_ocomp_of_left laws (leftLinear_pieceProj laws V.reader C.comp_central U) _

theorem leftLinear_costateDensity (U : List (Fin V.pieces)) (c : R.OMap (U.map V.base) []) :
    R.LeftLinear (C.costateDensity U c) :=
  leftLinear_ocomp_of_left laws (leftLinear_pieceProj laws V.reader C.comp_central U) _

/-- **The tree density of a shaped input at the moved member is the twist of the tree density of the
input moved by `g⁻¹`.** -/
theorem stateDensity_moved (hc : C'.comp = R.slotAction g *ᵥ C.comp) (x : ShapedInput R)
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    C'.stateDensity U (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels)) =
      otwist laws g (C.stateDensity U
        (ocast R rfl hU.symm (termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels))) := by
  have h : ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels) =
      otwist laws g (ocast R rfl hU.symm (termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) := by
    rw [otwist_ocast]
    exact congrArg _ (termOf_eq_otwist_movedLabels_inv laws g x.tree x.treeLabels)
  exact (congrArg (C'.stateDensity U) h).trans
    (stateDensity_twist C C' hc U (leftLinear_ocast _ _ (leftLinear_termOf' laws _ _)))

/-- **The cap density of a shaped input at the moved member is the twist of the cap density of the
input moved by `g⁻¹`.** -/
theorem costateDensity_moved (hc : C'.comp = R.slotAction g *ᵥ C.comp) (x : ShapedInput R)
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    C'.costateDensity U (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels)) =
      otwist laws g (C.costateDensity U
        (ocast R hU.symm rfl (termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels))) := by
  have h : ocast R hU.symm rfl (termOf R laws x.caps x.capLabels) =
      otwist laws g (ocast R hU.symm rfl (termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels)) := by
    rw [otwist_ocast]
    exact congrArg _ (termOf_eq_otwist_movedLabels_inv laws g x.caps x.capLabels)
  exact (congrArg (C'.costateDensity U) h).trans (costateDensity_twist C C' hc U _)

/-- **The tree density at the moved member vanishes exactly when that of the input moved by `g⁻¹`
does.** -/
theorem stateDensity_moved_eq_zero_iff (hc : C'.comp = R.slotAction g *ᵥ C.comp) (x : ShapedInput R)
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    C'.stateDensity U (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels)) = 0 ↔
      C.stateDensity U (ocast R rfl hU.symm (termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) = 0 := by
  refine (Eq.congr_left (stateDensity_moved C C' hc x U hU)).trans ?_
  refine ⟨eq_zero_of_otwist_eq_zero' laws g (leftLinear_stateDensity C U _), fun h => ?_⟩
  rw [h]
  exact (otwistL laws g _ _).map_zero

/-- **The cap density at the moved member vanishes exactly when that of the input moved by `g⁻¹`
does.** -/
theorem costateDensity_moved_eq_zero_iff (hc : C'.comp = R.slotAction g *ᵥ C.comp) (x : ShapedInput R)
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    C'.costateDensity U (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels)) = 0 ↔
      C.costateDensity U (ocast R hU.symm rfl (termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels)) = 0 := by
  refine (Eq.congr_left (costateDensity_moved C C' hc x U hU)).trans ?_
  refine ⟨eq_zero_of_otwist_eq_zero' laws g (leftLinear_costateDensity C U _), fun h => ?_⟩
  rw [h]
  exact (otwistL laws g _ _).map_zero

end PhaseComp

namespace RecordDatum.WholeLifts

variable {laws} {W : R.WholeLifts laws} (hW : W.Laws) (hsplit : W.Split) (S : VerShared R laws) (g : R.Perms)
  {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) {rd₁ : R.PieceReaders (S.slotTwist g).base}
  (Ch' : W.LocalCharts rd₁) (c₀ c₁ : R.Reg → L.K) {e e' : W.Atom} (hee : e.1 = R.slotAction g *ᵥ e'.1)
  (he : R.prod e.1 c₁ = e.1) (he' : R.prod e'.1 c₀ = e'.1)
  (ρ : W.AtomReading Ch'.ty (S.slotTwist g).spin (S.slotTwist g).parity e) (hρ : ρ.Laws)
  (ρ' : W.AtomReading Ch.ty S.spin S.parity e') (hρ' : ρ'.Laws)

include hee in
/-- **The tree density at the member of an atom `e = α_g e'` over the moved shared data is the twist of
the tree density at the member of `e'` of the input moved by `g⁻¹`.** -/
theorem atomMember_stateDensity_moved (x : ShapedInput R) (U : List (Fin S.pieces)) (hU : U.map S.base = x.word) :
    (atomMember (S.slotTwist g) Ch' c₁ hW hsplit e he ρ hρ).stateDensity U
        (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels)) =
      otwist laws g ((atomMember S Ch c₀ hW hsplit e' he' ρ' hρ').stateDensity U
        (ocast R rfl hU.symm (termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels))) :=
  PhaseComp.stateDensity_moved _ _ hee x U hU

include hee in
/-- **The cap density at the member of an atom `e = α_g e'` over the moved shared data is the twist of
the cap density at the member of `e'` of the input moved by `g⁻¹`.** -/
theorem atomMember_costateDensity_moved (x : ShapedInput R) (U : List (Fin S.pieces))
    (hU : U.map S.base = x.word) :
    (atomMember (S.slotTwist g) Ch' c₁ hW hsplit e he ρ hρ).costateDensity U
        (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels)) =
      otwist laws g ((atomMember S Ch c₀ hW hsplit e' he' ρ' hρ').costateDensity U
        (ocast R hU.symm rfl (termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels))) :=
  PhaseComp.costateDensity_moved _ _ hee x U hU

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
