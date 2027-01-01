module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunPad
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunHold
public import SymPlGH.Paper.Section14RecordPlusRunsFormBaseVector
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeAt
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormsAt

/-!
# The runs of the emitted vector (Lemma 14.11, (B2), (B5); proof of Lemma 14.23, the stored forms)

The form of the emitted vector is the node itself, read as a map applied to its base vectors. With another wire
`a`, the map is the gathering map of the single wire `a` (a local tensor with a marker on each leg), the cup of the
exposed wire placed beside it, and the tensor of the identity of the dual with the aligned map; the node is the map
applied to the base vector of `a`. So the runs of the map follow those of the node as for a map applied to a base
vector (`formRunsX_baseVector`), the two bracketings of the composite having the same runs (`formAtX_emitSome`).
Without another wire, the map starts with the cup, has no source letters, and is applied to the box `1`, which has
no letters (`formRunsX_padLeft`, `formAtX_emitNone`). The codes of the map are those of the gathering map, then those
of the tensor; the target items of the node are those of the tensor (`tgtNodesAt_emitSome`, `tgtNodesAt_emitNone`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-! ## The legs and expansions of the nodes -/

theorem exprLegs_of_typed (hT : R.WellTyped K) {j : ℕ} (hj : j < R.exprs.length) :
    ∃ s t, R.exprLegs K j = some (s, t) := by
  obtain ⟨s, t, h, -⟩ := hT j hj; exact ⟨s, t, h⟩

theorem lt_of_getElem?_eq_some {j : ℕ} {e : ENode} (h : R.exprs[j]? = some e) : j < R.exprs.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- The expansion of a tensor or a composite of two maps. -/
theorem nodeTagged_binop (hE : Record.ExpOK Cat K R) {j a b : ℕ} {e : ENode} (he : R.exprs[j]? = some e)
    (ha : a < j) (hb : b < j) (hop : e = .mtensor a b ∨ e = .mcomp a b) :
    (e = .mtensor a b → Record.nodeTagged Cat K R j =
        .tensor (Record.nodeTagged Cat K R a) (Record.nodeTagged Cat K R b)) ∧
      (e = .mcomp a b → Record.nodeTagged Cat K R j =
        .comp (Record.nodeTagged Cat K R a) (Record.nodeTagged Cat K R b)) := by
  have hj := lt_of_getElem?_eq_some he
  obtain ⟨sa, ta, hla⟩ := exprLegs_of_typed (K := K) hE.typed (show a < R.exprs.length by omega)
  obtain ⟨sb, tb, hlb⟩ := exprLegs_of_typed (K := K) hE.typed (show b < R.exprs.length by omega)
  have hxa := hE.plusAt hla
  have hxb := hE.plusAt hlb
  have hej : R.exprs[j] = e := (List.getElem?_eq_some_iff.mp he).2
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> apply nodeTagged_eq_of_plusAt <;>
    rw [plusAt_eq Cat _ K R j hj, hej] <;> simp [PlusCatalogue.nodePlus, ha, hb, hxa, hxb]

/-- The target items of a tensor of two maps. -/
theorem exprLegs_mtensor_tgt (hT : R.WellTyped K) {j a b : ℕ} (he : R.exprs[j]? = some (.mtensor a b))
    (ha : a < j) (hb : b < j) {s t : List Item} (hl : R.exprLegs K j = some (s, t)) :
    ∃ sa ta sb tb, R.exprLegs K a = some (sa, ta) ∧ R.exprLegs K b = some (sb, tb) ∧ t = ta ++ tb := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [exprLegs_eq K R j hj, hej] at hl
  simp only [ENode.legs, ha, hb, ite_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
  obtain ⟨x, hx, y, hy, he'⟩ := hl
  simp only [Prod.mk.injEq] at he'
  exact ⟨x.1, x.2, y.1, y.2, hx, hy, he'.2.symm⟩

/-- The target items of a composite of two maps are those of its second map. -/
theorem exprLegs_mcomp_tgt (hT : R.WellTyped K) {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b))
    (ha : a < j) (hb : b < j) {s t : List Item} (hl : R.exprLegs K j = some (s, t)) :
    ∃ sb, R.exprLegs K b = some (sb, t) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [exprLegs_eq K R j hj, hej] at hl
  simp only [ENode.legs, ha, hb, ite_true, Option.bind_eq_some_iff] at hl
  obtain ⟨x, hx, y, hy, he'⟩ := hl
  split at he'
  · simp only [Option.some.injEq, Prod.mk.injEq] at he'
    exact ⟨y.1, by rw [hy, ← he'.2]⟩
  · cases he'

/-- The target items of an identity are nodes of the program. -/
theorem tgtNodesAt_ident (hT : R.WellTyped K) {j p : ℕ} (he : R.exprs[j]? = some (.ident p)) :
    Record.TgtNodesAt K R j := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  intro sa ta h it hit
  obtain ⟨src, tgt, hl, -, -, hin⟩ := hT j hj
  have hl' := hl
  rw [exprLegs_eq K R j hj, hej] at hl'
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl'
  rw [hl] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2, ← hl'.2] at hit
  simp only [List.mem_singleton] at hit
  subst hit
  have := hin _ (List.mem_append_right _ (by rw [← hl'.2]; exact List.mem_singleton_self _))
  simpa [itemIsNode, Item.InProgram] using this

/-! ## With another wire -/

theorem flatW_legWord_letters (ws : WordProgram) (l : List ℕ) : ∀ a ∈ Cat.flatW (legWord ws l), a ∈ Cat.letters := by
  intro a ha
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
  exact Cat.wl_listed b a hb

/-- **The runs of the emitted vector with another wire** (see the head of the file): at `n` the gathering map of the
wire at `pA`, at `n + 1` the cup of the exposed wire, at `n + 2` the two side by side (the cup on the left for
`side`), at `n + 4` a tensor of two maps, at `n + 5` the composite, at `n + 6` its scalar multiple (the map), at
`n + 7` the base vector of the wire and at `n + 8` the map applied to it (the node). The codes of the map are those of
the gathering map, then those of the two maps of the tensor. -/
theorem formAtX_emitSome (hE : Record.ExpOK Cat K R)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    (side : Bool) {n t t' pA pc a b ci : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : R.exprs[n + 1]? = some (.cup pc))
    (e2 : R.exprs[n + 2]? = some (if side then .mtensor (n + 1) n else .mtensor n (n + 1)))
    (e4 : R.exprs[n + 4]? = some (.mtensor a b)) (ha : a < n + 4) (hb : b < n + 4)
    (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4))) (e6 : R.exprs[n + 6]? = some (.scalar ci (n + 5)))
    (e7 : R.exprs[n + 7]? = some (.fixed t' [] [pA])) (e8 : R.exprs[n + 8]? = some (.apply (n + 6) (n + 7)))
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (n + 8))) :
    Record.FormAtX Cat K R (n + 6) (n + 8) ∧ ∃ k : Fin P.R.signature.coupons,
      codesAt (Record.nodeTagged Cat K R (n + 6)) 0 =
        codesAt (Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program [pA]))
          (Cat.flatW (legWord R.program [pA]))) 0 ++
          (codesAt (Record.nodeTagged Cat K R a) 0 ++ codesAt (Record.nodeTagged Cat K R b) 0) := by
  have h8 := lt_of_getElem?_eq_some e8
  -- the gathering map
  obtain ⟨hj0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
  have hl0 : R.exprLegs K n = some ([Item.node pA false], [Item.node pA false]) := by
    rw [exprLegs_eq K R n hj0, hej0]; rfl
  have hp0 := hE.plusAt hl0
  rw [plusAt_eq Cat _ K R _ hj0, hej0] at hp0
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hp0
  obtain ⟨k, hk, -⟩ := hp0
  have eW := nodeTagged_eq_of_plusAt (plusAt_fixedMap (K := K) e0 hk)
  -- the cup
  obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
  have eC : Record.nodeTagged Cat K R (n + 1) = .cup (Cat.flatAddr R.program pc, false) := by
    apply nodeTagged_eq_of_plusAt
    rw [plusAt_eq Cat _ K R _ hj1, hej1]; rfl
  -- the tensors and the composite
  have e4' := (nodeTagged_binop hE e4 ha hb (.inl rfl)).1 rfl
  have e5' := (nodeTagged_binop hE e5 (by omega) (by omega) (.inr rfl)).2 rfl
  -- the map
  obtain ⟨-, hp6⟩ := plusAt_scalar_sl Cat K e6 (by omega)
  have e6' : Record.nodeTagged Cat K R (n + 6) = Record.nodeTagged Cat K R (n + 5) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp6; rw [hp6]
  -- the base vector and the node
  obtain ⟨hj7, hej7⟩ := List.getElem?_eq_some_iff.mp e7
  have hl7 : R.exprLegs K (n + 7) = some ([], [Item.node pA false]) := by
    rw [exprLegs_eq K R (n + 7) hj7, hej7]; rfl
  obtain ⟨k', hk', eG⟩ := plusAt_fixed_shape e7 (hE.plusAt hl7)
  obtain ⟨s6, t6, hl6⟩ := exprLegs_of_typed (K := K) hE.typed (show n + 6 < R.exprs.length by omega)
  obtain ⟨hl8, hp8⟩ := plusAt_apply_sl Cat K hE.typed e8 (by omega) (by omega) (hE.plusAt hl7) (hE.plusAt hl6) hl7 hl6
  have e8' := nodeTagged_eq_of_plusAt hp8
  have hnil : Cat.flatW (legWord R.program []) = [] := rfl
  rw [hnil] at eG
  -- the shape of the map
  have hlet := flatW_legWord_letters (Cat := Cat) R.program [pA]
  have hEa : portWordAt (Cat.plusProgram R.program) (Cat.emptyAddr R.program, false) = [] := by
    rw [portWordAt, if_neg (by simp), Cat.word_emptyAddr]
  have hu : ∀ c ∈ Cat.flatW (legWord R.program [pA]),
      (portWordAt (Cat.plusProgram R.program) (Cat.leafAddr R.program c, true)).length = 1 :=
    fun c hc => portWordAt_leafAddr_true_length R.program (hlet c hc)
  have hin : (P.R.signature.input k).length = (Cat.flatW (legWord R.program [pA])).length := by
    rw [(Cat.fixed_words _ _ _ k hk).1, List.length_map]; rfl
  have hcupc : codesAt (CExpr.cup (S := P.R.signature) (Cat.flatAddr R.program pc, false)) 0 = [] := rfl
  refine ⟨⟨⟨s6, t6, hl6, hl8⟩, ?_⟩, k, ?_⟩
  · rw [e8', eG, e6', e5']
    rw [e8', eG] at hsh
    obtain ⟨hj2, hej2⟩ := List.getElem?_eq_some_iff.mp e2
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at e2
      have e2' := (nodeTagged_binop hE e2 (by omega) (by omega) (.inl rfl)).1 rfl
      rw [e2', eW, eC]
      rw [e6', e5', e2', eW, eC] at hsh
      exact ⟨_, _, _, _, _, _, formRunsX_holdVector (r := R) (n + 7) k' (Cat.flatW (legWord R.program [pA])) _ 0 _
        (holdShape_cupRight (Cat := Cat) (r := R) n k _ _ _ _ hEa hu hin hlet hlet) hlet hpos hsh⟩
    · simp only [↓reduceIte] at e2
      have e2' := (nodeTagged_binop hE e2 (by omega) (by omega) (.inl rfl)).1 rfl
      rw [e2', eW, eC]
      rw [e6', e5', e2', eW, eC] at hsh
      exact ⟨_, _, _, _, _, _, formRunsX_holdVector (r := R) (n + 7) k' (Cat.flatW (legWord R.program [pA])) _ 1 _
        (holdShape_cupLeft (Cat := Cat) (r := R) n k _ _ _ _ hEa hu hin hlet hlet) hlet hpos hsh⟩
  · rw [e6', e5', codesAt_comp, e4', codesAt_tensor]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at e2
      rw [(nodeTagged_binop hE e2 (by omega) (by omega) (.inl rfl)).1 rfl, codesAt_tensor, eW, eC, hcupc,
        List.append_nil]
    · simp only [↓reduceIte] at e2
      rw [(nodeTagged_binop hE e2 (by omega) (by omega) (.inl rfl)).1 rfl, codesAt_tensor, eW, eC, hcupc,
        List.nil_append]

/-- **The target items of the emitted vector with another wire** are those of the two maps of the tensor. -/
theorem tgtNodesAt_emitSome (hT : R.WellTyped K) {n a b ci : ℕ}
    (e4 : R.exprs[n + 4]? = some (.mtensor a b)) (ha : a < n + 4) (hb : b < n + 4)
    (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4))) (e6 : R.exprs[n + 6]? = some (.scalar ci (n + 5)))
    (e8 : R.exprs[n + 8]? = some (.apply (n + 6) (n + 7)))
    (hTa : Record.TgtNodesAt K R a) (hTb : Record.TgtNodesAt K R b) : Record.TgtNodesAt K R (n + 8) := by
  have h8 := lt_of_getElem?_eq_some e8
  obtain ⟨s7, t7, hl7⟩ := exprLegs_of_typed (K := K) hT (show n + 7 < R.exprs.length by omega)
  obtain ⟨s6, t6, hl6⟩ := exprLegs_of_typed (K := K) hT (show n + 6 < R.exprs.length by omega)
  intro sa ta h it hit
  obtain ⟨hj8, hej8⟩ := List.getElem?_eq_some_iff.mp e8
  rw [exprLegs_eq K R (n + 8) hj8, hej8] at h
  simp only [ENode.legs, show n + 7 < n + 8 by omega, show n + 6 < n + 8 by omega, ite_true, hl7, hl6,
    Option.bind_some] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hit
    have hl5 : R.exprLegs K (n + 5) = some (s6, t6) := by rw [← exprLegs_scalar e6 (by omega)]; exact hl6
    obtain ⟨s4, hl4⟩ := exprLegs_mcomp_tgt hT e5 (by omega) (by omega) hl5
    obtain ⟨sa', ta', sb', tb', hla, hlb, rfl⟩ := exprLegs_mtensor_tgt hT e4 ha hb hl4
    rcases List.mem_append.mp hit with hit | hit
    · exact hTa _ _ hla it hit
    · exact hTb _ _ hlb it hit
  · cases h

/-! ## Without another wire -/

/-- **The runs of the emitted vector without another wire** (see the head of the file): at `n` the cup, at `n + 2`
a tensor of two maps, at `n + 3` the composite, at `n + 4` its scalar multiple (the map), at `n + 5` the box `1` and
at `n + 6` the map applied to it (the node). The codes of the map are those of the two maps of the tensor. -/
theorem formAtX_emitNone (hE : Record.ExpOK Cat K R)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    {n t' pc a b ci : ℕ}
    (e0 : R.exprs[n]? = some (.cup pc)) (e2 : R.exprs[n + 2]? = some (.mtensor a b)) (ha : a < n + 2)
    (hb : b < n + 2) (e3 : R.exprs[n + 3]? = some (.mcomp n (n + 2)))
    (e4 : R.exprs[n + 4]? = some (.scalar ci (n + 3))) (e5 : R.exprs[n + 5]? = some (.fixed t' [] []))
    (e6 : R.exprs[n + 6]? = some (.apply (n + 4) (n + 5)))
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (n + 6))) :
    Record.FormAtX Cat K R (n + 4) (n + 6) ∧
      codesAt (Record.nodeTagged Cat K R (n + 4)) 0 =
        codesAt (Record.nodeTagged Cat K R a) 0 ++ codesAt (Record.nodeTagged Cat K R b) 0 := by
  have h6 := lt_of_getElem?_eq_some e6
  obtain ⟨hj0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
  have hl0 : R.exprLegs K n = some ([], [Item.node pc false, Item.node pc true]) := by
    rw [exprLegs_eq K R n hj0, hej0]; rfl
  have eC : Record.nodeTagged Cat K R n = .cup (Cat.flatAddr R.program pc, false) := by
    apply nodeTagged_eq_of_plusAt
    rw [plusAt_eq Cat _ K R _ hj0, hej0]; rfl
  have e2' := (nodeTagged_binop hE e2 ha hb (.inl rfl)).1 rfl
  have e3' := (nodeTagged_binop hE e3 (by omega) (by omega) (.inr rfl)).2 rfl
  obtain ⟨-, hp4⟩ := plusAt_scalar_sl Cat K e4 (by omega)
  have e4' : Record.nodeTagged Cat K R (n + 4) = Record.nodeTagged Cat K R (n + 3) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp4; rw [hp4]
  obtain ⟨hj5, hej5⟩ := List.getElem?_eq_some_iff.mp e5
  have hl5 : R.exprLegs K (n + 5) = some ([], []) := by rw [exprLegs_eq K R (n + 5) hj5, hej5]; rfl
  obtain ⟨k', hk', eU⟩ := plusAt_fixed_shape e5 (hE.plusAt hl5)
  obtain ⟨s4, t4, hl4⟩ := exprLegs_of_typed (K := K) hE.typed (show n + 4 < R.exprs.length by omega)
  obtain ⟨hl6, hp6⟩ := plusAt_apply_sl Cat K hE.typed e6 (by omega) (by omega) (hE.plusAt hl5) (hE.plusAt hl4) hl5 hl4
  have e6' := nodeTagged_eq_of_plusAt hp6
  have hw := Cat.fixed_words _ _ _ k' hk'
  have hin : P.R.signature.input k' = [] := by rw [hw.1]; rfl
  have hout : P.R.signature.output k' = [] := by rw [hw.2]; rfl
  obtain ⟨hU1, hU2, hU3⟩ := wrapOcc_nil_facts (Cat := Cat) R.program (n + 5) hin hout
  have hnil : Cat.flatW (legWord R.program []) = [] := rfl
  rw [hnil] at eU
  refine ⟨⟨⟨s4, t4, hl4, hl6⟩, ?_⟩, ?_⟩
  · rw [e6', eU]
    rw [e6', eU] at hsh
    exact ⟨_, _, _, _, _, _, formRunsX_padLeft hU1 hU2 (fun q hq β hQ => hU3 _ β hQ (Cat.flatAddr_lt R.program q hq))
      (by rw [e4', e3', eC]; rfl) hpos hsh.comp_right⟩
  · rw [e4', e3', codesAt_comp, e2', codesAt_tensor, eC]
    rfl

/-- **The target items of the emitted vector without another wire** are those of the two maps of the tensor. -/
theorem tgtNodesAt_emitNone (hT : R.WellTyped K) {n a b ci : ℕ}
    (e2 : R.exprs[n + 2]? = some (.mtensor a b)) (ha : a < n + 2) (hb : b < n + 2)
    (e3 : R.exprs[n + 3]? = some (.mcomp n (n + 2))) (e4 : R.exprs[n + 4]? = some (.scalar ci (n + 3)))
    (e6 : R.exprs[n + 6]? = some (.apply (n + 4) (n + 5)))
    (hTa : Record.TgtNodesAt K R a) (hTb : Record.TgtNodesAt K R b) : Record.TgtNodesAt K R (n + 6) := by
  have h6 := lt_of_getElem?_eq_some e6
  obtain ⟨s5, t5, hl5⟩ := exprLegs_of_typed (K := K) hT (show n + 5 < R.exprs.length by omega)
  obtain ⟨s4, t4, hl4⟩ := exprLegs_of_typed (K := K) hT (show n + 4 < R.exprs.length by omega)
  intro sa ta h it hit
  obtain ⟨hj6, hej6⟩ := List.getElem?_eq_some_iff.mp e6
  rw [exprLegs_eq K R (n + 6) hj6, hej6] at h
  simp only [ENode.legs, show n + 5 < n + 6 by omega, show n + 4 < n + 6 by omega, ite_true, hl5, hl4,
    Option.bind_some] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hit
    have hl3 : R.exprLegs K (n + 3) = some (s4, t4) := by rw [← exprLegs_scalar e4 (by omega)]; exact hl4
    obtain ⟨s2, hl2⟩ := exprLegs_mcomp_tgt hT e3 (by omega) (by omega) hl3
    obtain ⟨sa', ta', sb', tb', hla, hlb, rfl⟩ := exprLegs_mtensor_tgt hT e2 ha hb hl2
    rcases List.mem_append.mp hit with hit | hit
    · exact hTa _ _ hla it hit
    · exact hTb _ _ hlb it hit
  · cases h

end SymPlGH.Paper.Section14Record
