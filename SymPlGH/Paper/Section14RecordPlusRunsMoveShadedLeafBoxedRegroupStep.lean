module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleState
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareCover
public import SymPlGH.Paper.Section14RecordPlusRunsRegroupChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsMergeRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleNorm

/-!
# The runs of the shaded doubled leaf: the box regrouped along its output list (Lemma
14.39(d))

After the cups of `W` are absorbed (`Record.slUncupped`), the box with its cups is regrouped along its output list
(`Record.slRegrouped`): the content of the box face, the box regrouped along the contour of the closed tree of the leaf,
is composed with the identities on the strings of the nodes of the output list (`slRegroupOut`). This is a subdivision
by no cup (`Record.cupSub_regroup`), so it keeps the runs of the diagram (`Record.slUncupped_regroup_link`) given the
chains of the regrouped record and the old occurrences of the leaves of the old nodes: the nodes written for the
entries of the output list are duals (`slRegroupNodes_new_dual`), no letters, and occur only in the new identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The nodes written for the entries of a list are duals.** -/
theorem slRegroupNodes_new_dual : ∀ (D : List (ℕ × Bool)) (ws₀ more ws : WordProgram),
    ws = (slRegroupNodes ws₀ D).2 ++ more → ∀ m, ws₀.length ≤ m → m < (slRegroupNodes ws₀ D).2.length →
    ∃ x, ws.getD m .empty = .dual x
  | [], ws₀, _, _, _, m, h1, h2 => by simp [slRegroupNodes] at h2; omega
  | x :: xs, ws₀, more, ws, hws, m, h1, h2 => by
    simp only [slRegroupNodes] at hws h2
    by_cases hm : (slNearNode ws₀ x.1 x.2).2.length ≤ m
    · exact slRegroupNodes_new_dual xs _ more ws hws m hm h2
    · obtain ⟨m', hm'⟩ := slRegroupNodes_prog (slNearNode ws₀ x.1 x.2).2 xs
      unfold slNearNode at hm hm' hws
      cases hx : x.2 with
      | true => simp only [hx, ↓reduceIte] at hm; omega
      | false =>
        simp only [hx, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton] at hm hm' hws
        have hmeq : m = ws₀.length + 0 := by omega
        rw [hm'] at hws
        obtain ⟨hg, -⟩ := getD_appended (ws := ws) (base := ws₀) (new := [.dual x.1]) (more := m' ++ more)
          (by rw [hws]; simp) (i := 0) (by simp)
        exact ⟨x.1, by rw [hmeq]; simpa using hg⟩

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- The entries of the output list of the box. -/
abbrev slOutList : List (ℕ × Bool) := (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse

/-- **The regrouped record is the record after the cups with the box content replaced.** -/
theorem slRegrouped_eq :
    r.slRegrouped ops scale R d N =
      (r.slUncupped ops scale R d N).regroupRec r.faces.length (r.slBoxR ops scale d N).2.node := by
  set A := (r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node) with hA
  have hl : A.length = r.faces.length := by simp [hA, slPreBox_faces_length]
  have hUf : (r.slUncupped ops scale R d N).faces =
      A ++ [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] := rfl
  have hF : (r.slUncupped ops scale R d N).faces.set r.faces.length
      (((r.slUncupped ops scale R d N).faces.getD r.faces.length ([], [], 0)).1,
        ((r.slUncupped ops scale R d N).faces.getD r.faces.length ([], [], 0)).2.1, (r.slBoxR ops scale d N).2.node) =
      A ++ [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slBoxR ops scale d N).2.node)] := by
    rw [hUf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self,
      List.set_append_right _ _ (by omega), hl, Nat.sub_self]
    rfl
  unfold Record.regroupRec
  rw [hF]
  rfl

theorem slBoxR_program (hcs : r.slOutList d ≠ []) : (r.slBoxR ops scale d N).1.program =
    (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).2 := by
  rw [slBoxR_eq]
  show (slRegroup (r.slOutList d) (r.slCoarse ops scale d N)).1.program = _
  unfold slRegroup
  rw [if_neg hcs]
  simp only [Record.pushExprs_program]

/-- **The box regrouped along its output list keeps the runs of the diagram** (see the head of the file). -/
theorem slUncupped_regroup_link {K₀ : ℕ} {X : CExpr P.R.signature} {tX : List Item}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (tgtLen : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program) (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length)
    (tgtLen' : (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program) (Record.tagF Cat K (r.slRegrouped ops scale R d N)
      r.faces.length) 0).length = (Record.readingSlots Cat (r.slRegrouped ops scale R d N) r.faces.length).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems (r.slUncupped ops scale R d N))
    (hK₀r : ∀ p d', (K₀, p, d') ∉ Record.readoutItems (r.slUncupped ops scale R d N))
    (hK₀s : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale R d N) f, t.1 ≠ K₀)
    (chains : PlusRunInvW Cat K (r.slUncupped ops scale R d N) →
      Record.WRibbonsChain Cat K (r.slRegrouped ops scale R d N))
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
    (leafOcc : PlusRunInvW Cat K (r.slUncupped ops scale R d N) → ∀ q,
      (q < (r.slCoarse ops scale d N).1.program.length ∨ (r.slBoxR ops scale d N).1.program.length ≤ q) ∧
        q < R.program.length → ∀ p x,
      Record.WOcc Cat K (r.slRegrouped ops scale R d N) q p x →
      ∃ y, Record.WOcc Cat K (r.slUncupped ops scale R d N) q p y ∧
        Record.WLinked Cat K (r.slUncupped ops scale R d N) y
          (cupBack r.faces.length r.faces.length 0 0 K₀
            (regroupTr (Cat.plusProgram (r.slUncupped ops scale R d N).program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
              (Cat.identChainE R.program (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1))
            [] (Record.tgtF Cat K (r.slUncupped ops scale R d N) r.faces.length) x)) :
    Record.RunLink Cat K (r.slUncupped ops scale R d N) (r.slRegrouped ops scale R d N) := by
  set U := r.slUncupped ops scale R d N with hU
  set qs := (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1 with hqs
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length (r.slCoarse ops scale d N).1.program (r.slOutList d)
    rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  have hUp : U.program = R.program := rfl
  have hfa : r.faces.length < U.faces.length := by
    show r.faces.length < (_ ++ [_]).length
    simp [slPreBox_faces_length]
  have hcontU : Record.faceContent U r.faces.length = (r.slCoarse ops scale d N).2.node := by
    have hUf : U.faces = ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
        [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] := rfl
    unfold Record.faceContent
    rw [hUf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [slPreBox_faces_length])]
    simp [slPreBox_faces_length]
  have hXt : Record.tagF Cat K U r.faces.length = X := by
    show Record.nodeTagged Cat K U (Record.faceContent U r.faces.length) = X
    rw [hcontU]; exact nodeTagged_of_expAt hX
  obtain ⟨-, -, hexp⟩ := slRegroup_expAt (Cat := Cat) (K := K) hcs hc
  have hB := hexp U hext hT X tX hX
  have htag : Record.nodeTagged Cat K U (r.slBoxR ops scale d N).2.node =
      .comp (Record.tagF Cat K U r.faces.length) (Cat.identChainE R.program qs) := by
    rw [hXt]; exact nodeTagged_of_expAt hB
  have hQ : Cat.identChainE R.program qs = Cat.idPorts R.program (qs.map fun q => (Cat.flatAddr R.program q, false)) :=
    identChainE_eq_idPorts_ne qs hqne
  have hreg := slRegrouped_eq ops scale r R d N
  rw [hreg] at tgtLen' chains leafOcc ⊢
  set Q := Cat.identChainE R.program qs with hQdef
  set o := leafCount (Record.tagF Cat K U r.faces.length) with ho
  have hQs : runSrc (Cat.plusProgram U.program) Q o = runTgt (Cat.plusProgram U.program) Q o := by
    rw [hQ]; exact PlusCatalogue.runSrc_idPorts Cat R.program _ _ o
  have hQj : ∀ x y φ, ¬ RunJoins (Cat.plusProgram U.program) Q o x y φ := by
    rw [hQ]; exact PlusCatalogue.runJoins_idPorts Cat R.program _ _ o
  have hQl : ∀ e ∈ leavesFrom Q o, ∀ x, (x ∈ (runSrc (Cat.plusProgram U.program) e.2 e.1).map Prod.fst ∨
      x ∈ (runTgt (Cat.plusProgram U.program) e.2 e.1).map Prod.fst) →
      x ∈ (runSrc (Cat.plusProgram U.program) Q o).map Prod.fst := by
    rw [hQ]; exact idPorts_leaf_letters Cat R.program _ _ o
  have hQn : ((runSrc (Cat.plusProgram U.program) Q o).map Prod.fst).Nodup := by
    rw [hQ]; exact idPorts_src_nodup Cat R.program _ _ o
  have hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t := by
    intro e he l s t h
    rw [hQ] at he
    obtain ⟨w, hw⟩ := PlusCatalogue.leavesFrom_idPorts_tables Cat R.program _ 0 e he
    rw [hw] at h; cases h
  have hlen : (runTgt (Cat.plusProgram U.program) (Record.tagF Cat K U r.faces.length) 0).length =
      (runSrc (Cat.plusProgram U.program) Q o).length := by
    rw [tgtLen _ hfa, hQs]
    have h2 := tgtLen'
    have hT2 : Record.tagF Cat K (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node) r.faces.length =
        .comp (Record.tagF Cat K U r.faces.length) Q := by
      show Record.nodeTagged Cat K _ (Record.faceContent _ _) = _
      rw [regroupRec_content_self hfa]; exact htag
    rw [hT2, regroupRec_slots hfa] at h2
    simp only [runTgt, Nat.zero_add] at h2
    exact h2.symm
  refine regroup_runLink_old (K := K) (K₀ := K₀) hfa htag hQs hQj hQl hQn hlen hQt tgtLen hK₀c hK₀r hK₀s
    (fun q ⟨c, o, hq⟩ => ?_) chains leafOcc
  have hlt : q < R.program.length := by
    by_contra h
    have hUR : U.program = R.program := rfl
    rw [hUR, List.getD_eq_default _ _ (by omega)] at hq
    cases hq
  refine ⟨?_, hlt⟩
  by_contra hno
  simp only [not_or, not_lt, not_le] at hno
  obtain ⟨more, hmore⟩ := hRprog
  rw [slBoxR_program ops scale r d N hcs] at hmore hno
  obtain ⟨x, hx⟩ := slRegroupNodes_new_dual _ _ more R.program hmore q hno.1 hno.2
  have : U.program.getD q .empty = R.program.getD q .empty := rfl
  rw [this, hx] at hq
  cases hq

end Record

end SymPlGH.Paper.Section14Record
