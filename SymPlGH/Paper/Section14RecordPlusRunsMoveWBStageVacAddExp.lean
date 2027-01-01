module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveLocalAddForm

/-!
# The expansion of the emitted vector of the disk (Theorem 14.10, Lemma 14.40)

At a record whose expressions hold the nodes of the emitted vector of the disk after `n` nodes (the hold map of the
right wire at `n`, the cup of `M` at `n + 1`, their tensor at `n + 2`, the identity of `M^∨` at `n + 3`, the map `j`
beside it at `n + 4`, the composite `G` at `n + 5`, the base vector of the right wire at `n + 6` and `G` applied to
it at `n + 7`), the expansion of the emitted vector is `β ; ((H ⊗ C) ; (J ⊗ I))` (`Record.vacDisk_plusAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (es : List ENode)

/-- **The expansion of a cup** is the cup of the port of its node. -/
theorem plusFrom_cup_vac {i p : ℕ} (hi : i < es.length) (he : es[i] = .cup p) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none = some (.cup (Cat.flatAddr ws p, false)) := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  rfl

end PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {R : Record}

theorem plusAt_cup_vac {j p : ℕ} (he : R.exprs[j]? = some (.cup p)) :
    Record.plusAt Cat (Cat.legTag R.program) K R j = some (.cup (Cat.flatAddr R.program p, false)) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  unfold Record.plusAt
  exact PlusCatalogue.plusFrom_cup_vac Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej

/-- **The expansion of the emitted vector of the disk.** -/
theorem Record.vacDisk_plusAt (hT : R.WellTyped K) {n jm hT' cT bT pA pAd : ℕ} {xH xJ xB : CExpr P.R.signature}
    {sH tH sJ tJ sB tB : List Item}
    (h0 : R.exprs[n]? = some (.fixedMap hT' [cT] [cT])) (h1 : R.exprs[n + 1]? = some (.cup pA))
    (h2 : R.exprs[n + 2]? = some (.mtensor n (n + 1))) (h3 : R.exprs[n + 3]? = some (.ident pAd))
    (h4 : R.exprs[n + 4]? = some (.mtensor jm (n + 3))) (h5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)))
    (h6 : R.exprs[n + 6]? = some (.fixed bT [] [cT])) (h7 : R.exprs[n + 7]? = some (.apply (n + 5) (n + 6)))
    (hjm : jm < n) (hxH : Record.plusAt Cat (Cat.legTag R.program) K R n = some xH)
    (hxJ : Record.plusAt Cat (Cat.legTag R.program) K R jm = some xJ)
    (hxB : Record.plusAt Cat (Cat.legTag R.program) K R (n + 6) = some xB)
    (hlH : R.exprLegs K n = some (sH, tH)) (hlJ : R.exprLegs K jm = some (sJ, tJ))
    (hlB : R.exprLegs K (n + 6) = some (sB, tB)) :
    Record.plusAt Cat (Cat.legTag R.program) K R (n + 7) =
      some (.comp xB (.comp (.tensor xH (.cup (Cat.flatAddr R.program pA, false)))
        (.tensor xJ (.identity (Cat.flatAddr R.program pAd, false))))) := by
  have hC := plusAt_cup_vac Cat K h1
  obtain ⟨hlI, hI⟩ := plusAt_ident_sl Cat K h3
  have hlC : R.exprLegs K (n + 1) = some ([], [Item.node pA false, Item.node pA true]) := by
    obtain ⟨hj, hej⟩ := exprs_get_of_getElem? h1
    rw [exprLegs_eq K R _ hj, hej]; rfl
  obtain ⟨hl2, h2'⟩ := plusAt_mtensor_sl Cat K h2 (by omega) (by omega) hxH hC hlH hlC
  obtain ⟨hl4, h4'⟩ := plusAt_mtensor_sl Cat K h4 (by omega) (by omega) hxJ hI hlJ hlI
  obtain ⟨hl5, h5'⟩ := plusAt_mcomp_sl Cat K hT h5 (by omega) (by omega) h2' h4' hl2 hl4
  obtain ⟨-, h7'⟩ := plusAt_apply_sl Cat K hT h7 (by omega) (by omega) hxB h5' hlB hl5
  exact h7'

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- **The emitted vector of the disk corresponds to the content of the disk**, through the runs of the stored form of
the disk (its map `j` at `jm`): a content with one more target, the letter of `M^∨`. -/
theorem Record.vacDisk_localAdd (hT : R.WellTyped K) {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (hFR : Record.FormRunsE Cat K R fm back fwd bBack bFwd NewM NewC)
    {n hT' cT bT pA pAd : ℕ} {xH xB : CExpr P.R.signature} {sH tH sJ tJ sB tB : List Item}
    (h0 : R.exprs[n]? = some (.fixedMap hT' [cT] [cT])) (h1 : R.exprs[n + 1]? = some (.cup pA))
    (h2 : R.exprs[n + 2]? = some (.mtensor n (n + 1))) (h3 : R.exprs[n + 3]? = some (.ident pAd))
    (h4 : R.exprs[n + 4]? = some (.mtensor fm.map (n + 3))) (h5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)))
    (h6 : R.exprs[n + 6]? = some (.fixed bT [] [cT])) (h7 : R.exprs[n + 7]? = some (.apply (n + 5) (n + 6)))
    (hjm : fm.map < n) (hxH : Record.plusAt Cat (Cat.legTag R.program) K R n = some xH)
    (hxJ : Record.plusAt Cat (Cat.legTag R.program) K R fm.map = some (Record.nodeTagged Cat K R fm.map))
    (hxB : Record.plusAt Cat (Cat.legTag R.program) K R (n + 6) = some xB)
    (hlH : R.exprLegs K n = some (sH, tH)) (hlJ : R.exprLegs K fm.map = some (sJ, tJ))
    (hlB : R.exprLegs K (n + 6) = some (sB, tB))
    (h1l : (portWordAt (Cat.plusProgram R.program) (Cat.flatAddr R.program pAd, false)).length = 1) :
    LocalAdd (Cat.plusProgram R.program) (Record.nodeTagged Cat K R fm.node) (Record.nodeTagged Cat K R (n + 7))
      (fun x => back (unshiftL (leafCount (.comp xB (.tensor xH (.cup (Cat.flatAddr R.program pA, false))))) x))
      (fun y => shiftL (leafCount (.comp xB (.tensor xH (.cup (Cat.flatAddr R.program pA, false))))) (fwd y))
      (newMid (.comp xB (.tensor xH (.cup (Cat.flatAddr R.program pA, false)))) (Record.nodeTagged Cat K R fm.map) NewM)
      NewC (leafCount (.comp xB (.tensor xH (.cup (Cat.flatAddr R.program pA, false)))) +
        leafCount (Record.nodeTagged Cat K R fm.map), 0) (Record.legsAgree Cat K R) := by
  have hX := Record.vacDisk_plusAt Cat K hT h0 h1 h2 h3 h4 h5 h6 h7 hjm hxH hxJ hxB hlH hlJ hlB
  have e : Record.nodeTagged Cat K R (n + 7) = .comp xB (.comp (.tensor xH (.cup (Cat.flatAddr R.program pA, false)))
      (.tensor (Record.nodeTagged Cat K R fm.map) (.identity (Cat.flatAddr R.program pAd, false)))) := by
    show (Record.plusAt Cat (Cat.legTag R.program) K R (n + 7)).getD _ = _
    rw [hX]; rfl
  rw [e]
  refine LocalAdd.assoc (localAdd_mapComp hFR.mapRunsX (bu := false) ?_)
  simp only [runTgt, h1l, lettersAt, List.range_one, List.map_cons, List.map_nil]

end SymPlGH.Paper.Section14Record
