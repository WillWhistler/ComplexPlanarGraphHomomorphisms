module

public import SymPlGH.Evaluation.Odd.Record.PathAction
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectsRead
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace comparison at an atom and the readers on a read tree state

See Section 15.

* `WholeLifts.trace_act_adj_ocut_act_at`: at an atom from which a path is live, the trace of `act(y₁)^* (z act(y₂))`
  is the trace of `z (y₁^* y₂)` for neutral states `y₁`, `y₂` at the atom and a central `z`, with standard bends.
* `pieceProj_ocut_of_readerWord_fix`: a state fixed by the readers of a word, `Θ_U u = u`, is fixed by the projection
  onto the pieces once cut by a central idempotent `z`, `P_U (z u) = z u`.
* `VerShared.readerWord_termOf_readAll`: the readers of the pieces selected through a table with its slot law by a
  tree state read on every letter fix the tree state; `VerShared.treeSelects_readAll_at`: hence the projection onto
  the selected pieces at a central idempotent `z` fixes the tree state cut by `z`; at a verification datum through its
  shared data, at its table of pieces
  (`VerificationData.readerWord_termOf_readAll`, `VerificationData.treeSelects_readAll_at`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Bend

/-! ## The trace comparison at an atom -/

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {p : ℕ}
  {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- **The trace of `act(y₁)^* (z act(y₂))` at an atom is the trace of `z (y₁^* y₂)`** (Lemma 15.24, standard
bends): for neutral states `y₁`, `y₂` at an atom `e` from which the path is live, the atom lying under the left support
of each live reader, and a central `z`. The pairing of the two actions bends to `y₁^* y₂` at `e` (`bendTrace_act_adj`),
and both sides are cut by `e`. -/
theorem trace_act_adj_ocut_act_at (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hb : R.StandardBends) {z : R.Reg → L.K} (hz : R.IsCentral z) (U : List (Fin p)) {e k : W.Atom}
    (he : W.trm rd e U = some k) {y₁ y₂ : R.OMap [] (W.wword (U.map Ch.ty))} (h₁ : W.NeutralAt e (U := []) y₁)
    (h₂ : W.NeutralAt e (U := []) y₂) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (W.act Ch U y₁)) (ocut R z (W.act Ch U y₂)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws y₁) y₂))) := by
  have hA₁ := obimod_oadj laws (obimod_act hW hC U h₁.1.1)
  have hy₁ := obimod_oadj laws h₁.1.1
  have hact : ocut R e.1 (W.act Ch U y₂) = W.act Ch U y₂ :=
    (act_ocut hW hC U e.2.1.1 y₂).symm.trans (congrArg (W.act Ch U) h₂.2)
  have hcut : ocut R e.1 (ocomp laws (oadj laws (W.act Ch U y₁)) (W.act Ch U y₂)) =
      ocomp laws (oadj laws (W.act Ch U y₁)) (W.act Ch U y₂) :=
    (ocomp_ocut_right laws e.2.1.1 _ _ hA₁.1 hA₁.2.1).symm.trans
      (congrArg (ocomp laws (oadj laws (W.act Ch U y₁))) hact)
  have hbt : bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U y₁)) (W.act Ch U y₂)) =
      ocomp laws (oadj laws y₁) y₂ :=
    (congrArg (bendTrace laws (U.map base)) hcut.symm).trans
      ((bendTrace_ocut laws e.2.1.1 _ _).trans
        ((bendTrace_act_adj hW hC hrb snake hri hlsupp U he h₁.1 h₂.1).trans
          ((ocomp_ocut_right laws e.2.1.1 _ _ hy₁.1 hy₁.2.1).symm.trans
            (congrArg (ocomp laws (oadj laws y₁)) h₂.2))))
  rw [← trace_bendTrace laws snake hb (U.map base), ocomp_ocut_right laws hz _ _ hA₁.1 hA₁.2.1,
    bendTrace_ocut laws hz, hbt]

end RecordDatum.WholeLifts

/-! ## The projection onto the pieces of a word fixing a state -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **A state fixed by the readers of a word is fixed by the projection onto the pieces, once cut**
(Lemmas 15.17 and 15.24): `Θ_U u = u` gives `P_U (z u) = z u` with `P_U = z Θ_U`, at a central idempotent `z`. -/
theorem pieceProj_ocut_of_readerWord_fix (rd : R.PieceReaders base) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (U : List (Fin p)) (hΘ : R.OBimod laws (readerWord laws rd U))
    {w : List (Fin R.letters)} (h : U.map base = w) (t : R.OMap [] w)
    (hfix : ocomp laws (readerWord laws rd U) (ocast R rfl h.symm t) = ocast R rfl h.symm t) :
    ocomp laws (pieceProj laws rd z U) (ocut R z (ocast R rfl h.symm t)) = ocut R z (ocast R rfl h.symm t) := by
  show ocomp laws (ocut R z (readerWord laws rd U)) _ = _
  rw [← ocut_ocomp, ocomp_ocut_right laws hz _ _ hΘ.1 hΘ.2.1, ocut_ocut laws, hzz, hfix]

end RecordDatum

/-! ## The readers on a read tree state -/

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The readers of the pieces selected by a tree state read on every letter fix the tree state**
(Lemmas 15.17, 15.23 and 15.24; this also gives `P_U u = u`): `Θ_U u = u`, the slots of the selected
pieces being those the
readers of the tree read on the letters of the pieces. -/
theorem readerWord_termOf_readAll (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    (hsel : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (sel a (some i)) : ℕ) = i.val) {w : List (Fin R.letters)}
    (U : List (Fin V.pieces))
    (h : U.map V.base = w)
    {t₀ : Expr R.signature [] w} (ht₀ : IsFlatTreeState t₀) (t : Expr R.signature [] w) (he : t = readAll t₀)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (hU : U = treeSel R.slotAct (R.pieceOfTable sel) t ℓ) :
    ocomp laws (readerWord laws V.reader U) (ocast R rfl h.symm (termOf R laws t ℓ)) =
      ocast R rfl h.symm (termOf R laws t ℓ) := by
  subst h he
  rw [ocast_rfl]
  have hfix : R.selL laws (U.map V.base) (V.pieceSlots U) *
      atUnit (R.regAlgebra laws) (termOf R laws (readAll t₀) ℓ) =
        atUnit (R.regAlgebra laws) (termOf R laws (readAll t₀) ℓ) := by
    refine R.selL_mul_of_fix laws _ _ fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := V.mem_pieceSlots hx
    obtain ⟨sl, hsl, hsl'⟩ := R.treeSel_readAll sel ht₀ ℓ
    have hqw : q < (U.map V.base).length := by simpa using hq
    have hUq : U[q] = sel (U.map V.base)[q] (some (sl ⟨q, hqw⟩)) := by
      rw [List.getElem_of_eq (hU.trans hsl') hq, List.getElem_ofFn]
      rfl
    rw [hUq, hsel ((U.map V.base)[q]) (by simp)]
    obtain ⟨y, hy, j, rs, hj, hi⟩ := R.readSlot_some (hsl ⟨q, hqw⟩)
    exact R.posReader_termX_flat laws (readAll_flat ht₀) ℓ y hy j q rs _ hj hi
  have hT : R.LeftLinear (termOf R laws (readAll t₀) ℓ) := R.term_leftLinear laws (readAll t₀) ℓ
  have hlhs : R.LeftLinear (ocomp laws (readerWord laws V.reader U) (termOf R laws (readAll t₀) ℓ)) :=
    R.leftLinear_compNode laws (V.obimod_readerWord U).1 _
  have key : ∀ {F G : R.OMap [] (U.map V.base)}, R.LeftLinear F → R.LeftLinear G →
      atUnit (R.regAlgebra laws) F = atUnit (R.regAlgebra laws) G → F = G := by
    intro F G hF hG hFG
    rw [R.eq_leftExtend_atUnit laws hF, R.eq_leftExtend_atUnit laws hG, hFG]
  refine key hlhs hT ?_
  rw [ocomp, atUnit_compNode, V.atUnit_readerWord U, hfix]

/-- **The projection onto the selected pieces at a central idempotent fixes a read tree state cut by
it** (Lemmas 15.17 and 15.24): `P_U (z u) = z u` with `P_U = z Θ_U`. -/
theorem treeSelects_readAll_at (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    (hsel : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (sel a (some i)) : ℕ) = i.val) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z)
    {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (h : U.map V.base = w)
    {t₀ : Expr R.signature [] w} (ht₀ : IsFlatTreeState t₀) (t : Expr R.signature [] w) (he : t = readAll t₀)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (hU : U = treeSel R.slotAct (R.pieceOfTable sel) t ℓ) :
    ocomp laws (pieceProj laws V.reader z U) (ocut R z (ocast R rfl h.symm (termOf R laws t ℓ))) =
      ocut R z (ocast R rfl h.symm (termOf R laws t ℓ)) :=
  pieceProj_ocut_of_readerWord_fix V.reader hz hzz U (V.obimod_readerWord U) h _
    (V.readerWord_termOf_readAll sel hsel U h ht₀ t he ℓ hU)

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The readers of the pieces selected by a tree state read on every letter fix the tree state**, at a verification
datum (`VerShared.readerWord_termOf_readAll` at its shared data). -/
theorem readerWord_termOf_readAll {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (h : U.map V.base = w)
    {t₀ : Expr R.signature [] w} (ht₀ : IsFlatTreeState t₀) (t : Expr R.signature [] w) (he : t = readAll t₀)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (hU : U = treeSel R.slotAct (R.pieceOfTable V.pieceAt) t ℓ) :
    ocomp laws (readerWord laws V.reader U) (ocast R rfl h.symm (termOf R laws t ℓ)) =
      ocast R rfl h.symm (termOf R laws t ℓ) :=
  V.toShared.readerWord_termOf_readAll V.pieceAt (fun a _ i => V.slotOf_of_pieceAt _ a i rfl) U h ht₀ t he ℓ hU

/-- **The projection onto the selected pieces at a central idempotent fixes a read tree state cut by it**, at a
verification datum (`VerShared.treeSelects_readAll_at` at its shared data). -/
theorem treeSelects_readAll_at {z : R.Reg → L.K} (hz : R.IsCentral z) (hzz : R.prod z z = z)
    {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (h : U.map V.base = w)
    {t₀ : Expr R.signature [] w} (ht₀ : IsFlatTreeState t₀) (t : Expr R.signature [] w) (he : t = readAll t₀)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (hU : U = treeSel R.slotAct (R.pieceOfTable V.pieceAt) t ℓ) :
    ocomp laws (pieceProj laws V.reader z U) (ocut R z (ocast R rfl h.symm (termOf R laws t ℓ))) =
      ocut R z (ocast R rfl h.symm (termOf R laws t ℓ)) :=
  V.toShared.treeSelects_readAll_at V.pieceAt (fun a _ i => V.slotOf_of_pieceAt _ a i rfl) hz hzz U
    h ht₀ t he ℓ hU

end VerificationData

end SymPlGH.Evaluation.Odd.Record
