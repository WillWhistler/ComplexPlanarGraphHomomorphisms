module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncuppedFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14CompositeRegroupChecks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths

/-!
# The runs of the shaded doubled leaf: the target of the regrouped box (proof of Lemma 14.23)

The regrouped box is the box with its cups composed with the identity on the nodes written for the output list
(`slRegroup`); the composition of a well-typed record matches the strings of the target of the box and the source of
the identity (`mcomp_words`). So the target of the content of the box face after the regrouping is as long as before
it, and as long as the reading of the box face (`Record.slRegrouped_tgtLen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A composition of a well-typed record matches the strings of its two nodes.** -/
theorem mcomp_words {R : Record} (hT : R.WellTyped K) {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b)) (ha : a < j)
    (hb : b < j) {sa ta sb tb : List Item} (hla : R.exprLegs K a = some (sa, ta))
    (hlb : R.exprLegs K b = some (sb, tb)) :
    itemsWord R.program ta = itemsWord R.program sb ∧ R.exprLegs K j = some (sa, tb) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, hb, ite_true, hla, hlb, Option.bind_some] at hlg'
  split at hlg'
  · rename_i hw
    refine ⟨hw, ?_⟩
    rw [exprLegs_eq K R j hj, hej]
    simp only [ENode.legs, ha, hb, ite_true, hla, hlb, Option.bind_some]
    rw [if_pos hw]
  · cases hlg'

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The target of the content of the box face after the regrouping is as long as its reading**, when it is before. -/
theorem slRegrouped_tgtLen {r R : Record} {d N : ℕ} (hcs : r.slOutList d ≠ [])
    (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hT : (r.slUncupped ops scale R d N).WellTyped K) (hcov : Record.Covered Cat K (r.slUncupped ops scale R d N))
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    {X : CExpr P.R.signature} {tX : List Item}
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (hlen : (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
      (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length).length) :
    (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
      (Record.tagF Cat K (r.slRegrouped ops scale R d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slRegrouped ops scale R d N) r.faces.length).length := by
  set U := r.slUncupped ops scale R d N with hU
  set rf := r.slCoarse ops scale d N with hrf
  set cs := r.slOutList d with hcsd
  have hBR : r.slBoxR ops scale d N = slRegroup cs rf := rfl
  set qs := (slRegroupNodes rf.1.program cs).1 with hqs
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length rf.1.program cs; rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
  set r₁ : Record := { rf.1 with program := (slRegroupNodes rf.1.program cs).2 } with hr₁
  set g := r₁.exprs.length with hg
  set n₁ := (slIdents g qs).length with hn₁
  set n₂ := (slIdents (g + n₁) qs).length with hn₂
  have hn₂p : 0 < n₂ := by rw [hn₂, hq₀]; exact slIdents_length_pos (g + n₁) q₀ qs₀
  set Ns : List ENode := slIdents g qs ++ slIdents (g + n₁) qs ++ [.mcomp rf.2.map (g + n₁ - 1),
    .mcomp rf.2.node (g + n₁ + n₂ - 1)] with hNs
  have e : slRegroup cs rf = (r₁.pushExprs Ns, ⟨g + n₁ + n₂ + 1, rf.2.right, rf.2.left, g + n₁ + n₂⟩) := by
    unfold slRegroup; rw [if_neg hcs]
  have hgl : g = rf.1.exprs.length := rfl
  have hc : rf.2.node < g := slCoarse_node_lt ops scale r d N
  have he : (r₁.pushExprs Ns).exprs[g + (n₁ + n₂ + 1)]? = some (.mcomp rf.2.node (g + n₁ + n₂ - 1)) := by
    refine pushExprs_getElem? r₁ Ns _ _ ?_
    rw [hNs, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hB : ∀ i (e : ENode), (slIdents (g + n₁) qs)[i]? = some e → (r₁.pushExprs Ns).exprs[g + n₁ + i]? = some e := by
    intro i e hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [show g + n₁ + i = g + (n₁ + i) by omega]
    refine pushExprs_getElem? r₁ Ns _ _ ?_
    rw [hNs, List.getElem?_append_left (by simp [← hn₁]; omega), List.getElem?_append_right (by omega)]
    have h' : n₁ + i - (slIdents g qs).length = i := by rw [← hn₁]; omega
    rw [h']; exact hi
  have hext' : (r₁.pushExprs Ns).Extends U := by
    have := hext; rw [hBR, e] at this; exact this
  -- the legs of the identity
  have hid : U.exprLegs K (g + n₁ + n₂ - 1) = some (qs.map (Item.node · false), qs.map (Item.node · false)) := by
    have := (Section14Composite.slIdents_port_legs (Cat := Cat) (leg := Cat.legTag U.program) (K := K) (Rf := U)
      qs (g + n₁) hqne (fun k hk => hext'.getElem?_mg (hB k _ (List.getElem?_eq_getElem hk)))).2
    rw [← hn₂] at this; exact this
  have he' := hext'.getElem?_mg he
  rw [show g + (n₁ + n₂ + 1) = g + n₁ + n₂ + 1 by omega] at he'
  obtain ⟨hw, hlj⟩ := mcomp_words hT he' (by omega) (by omega) hX.2 hid
  -- the content of the box face after the regrouping
  have hnode : (r.slBoxR ops scale d N).2.node = g + n₁ + n₂ + 1 := by rw [hBR, e]
  have hUf : U.faces = ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ r.slVFar ops R d], rf.2.node)] := rfl
  have hRf : (r.slRegrouped ops scale R d N).faces = ((r.slPreBox ops R d).faces.set
      (Section14Record.faceOf r (r.graph.L d))
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slBoxR ops scale d N).2.node)] := rfl
  have e1 : (r.slRegrouped ops scale R d N).faces.getD r.faces.length ([], [], 0) =
      ([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slBoxR ops scale d N).2.node) := by
    rw [hRf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [slPreBox_faces_length])]
    simp [slPreBox_faces_length]
  have e2 : U.faces.getD r.faces.length ([], [], 0) = ([], [r.slBoxCr d ++ r.slVFar ops R d], rf.2.node) := by
    rw [hUf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [slPreBox_faces_length])]
    simp [slPreBox_faces_length]
  have hcB : Record.faceContent (r.slRegrouped ops scale R d N) r.faces.length = g + n₁ + n₂ + 1 := by
    unfold Record.faceContent; rw [e1, hnode]
  have hcU : Record.faceContent U r.faces.length = rf.2.node := by
    unfold Record.faceContent; rw [e2]
  have htag : Record.tagF Cat K (r.slRegrouped ops scale R d N) r.faces.length =
      Record.nodeTagged Cat K U (g + n₁ + n₂ + 1) := by
    unfold Record.tagF; rw [hcB]
    exact congrFun (nodeTagged_congr (Cat := Cat) (K := K) (r := U) (r' := r.slRegrouped ops scale R d N) rfl rfl) _
  have hslots : Record.readingSlots Cat (r.slRegrouped ops scale R d N) r.faces.length =
      Record.readingSlots Cat U r.faces.length := by
    rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, e1, e2, faceReading_single, faceReading_single]
    rfl
  rw [htag, hslots, ← hlen]
  unfold Record.tagF
  rw [hcU]
  rw [(Record.nodeTagged_lengths (r := U) hWL hOW hT hcov hlj 0).2,
    (Record.nodeTagged_lengths (r := U) hWL hOW hT hcov hX.2 0).2]
  have hin : ∀ (c : ℕ) (s t : List Item), U.exprLegs K c = some (s, t) → ∀ it ∈ t, it.InProgram U.program := by
    intro c s t hl it hit
    obtain ⟨src, tgt, hl', -, -, hp⟩ := hT c (Record.exprLegs_lt hl)
    rw [hl] at hl'; cases hl'
    exact hp it (List.mem_append_right _ hit)
  rw [pLen_ports_flatW _ (hin _ _ _ hlj), pLen_ports_flatW _ (hin _ _ _ hX.2), hw]

end Record

end SymPlGH.Paper.Section14Record
