module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOuterL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsDisk
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# The expansion of the emitted vector (Lemma 14.11, (B2), (B5); Lemma 14.40)

With another wire at `pA`, the nodes of the emitted vector on the left side of the hub are the gathering map of the
wire alone at `n`, the cup of the exposed wire at `n + 1`, their tensor at `n + 2`, the identity of the dual at
`n + 3`, the tensor of the aligned map with it at `n + 4`, the composite at `n + 5`, its scalar multiple at `n + 6`,
the base vector of the wire at `n + 7` and the map applied to it at `n + 8`. Its expansion is
`G ; ((H ⊗ cup) ; (J ⊗ I))` (`emitSomeL_tagged`), with `G` and `H` the local tensors of the base vector and of the
gathering map with their markers, which have the runs of gathering maps; the legs of their markers carry the letters
of the wire, the target legs starting where the letter is read forwards and the source legs where it is read as a
dual (`emitSomeL_flags`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The markers of a local tensor with its legs: the source legs at the first leaves, the target legs after the
tensor, each with the code of its leg. -/
theorem wrapOcc_marker_code (ws : WordProgram) (i : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
    {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v)) :
    (∃ j < u.length, e.1 = j ∧ e.2.1 = legCode i 0 j) ∨
      (∃ j < v.length, e.1 = u.length + 2 + j ∧ e.2.1 = legCode i 0 (u.length + j)) := by
  have hI : Cat.wrapOcc ws (Cat.legTag ws i 0) k u v =
      .comp (markersOn Cat ws i 0 u) (.comp (.occ k) (markersOn Cat ws i u.length v)) := rfl
  rw [hI, mem_markers_comp] at he
  rcases he with he | ⟨e', he', rfl⟩
  · obtain ⟨j, hj, h1, h2⟩ := mem_markers_markersOn (Cat := Cat) (ws := ws) (i := i) u 0 he
    exact .inl ⟨j, hj, h1, by rw [h2, Nat.zero_add]⟩
  · rw [mem_markers_comp] at he'
    rcases he' with he' | ⟨e'', he'', rfl⟩
    · simp [markers, leavesFrom] at he'
    · obtain ⟨j, hj, h1, h2⟩ := mem_markers_markersOn (Cat := Cat) (ws := ws) (i := i) v u.length he''
      refine .inr ⟨j, hj, ?_, h2⟩
      simp only [h1, leafCount, leafCount_markersOn]
      omega

section Emitted

variable {R : Record}

/-- **The expansion of the emitted vector on the left side of the hub** (see the head of the file). -/
theorem emitSomeL_tagged (hE : Record.ExpOK Cat K R) {n t t' pA pM pD j ci : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : R.exprs[n + 1]? = some (.cup pM))
    (e2 : R.exprs[n + 2]? = some (.mtensor n (n + 1))) (e3 : R.exprs[n + 3]? = some (.ident pD))
    (e4 : R.exprs[n + 4]? = some (.mtensor j (n + 3))) (hj : j < n + 4)
    (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4))) (e6 : R.exprs[n + 6]? = some (.scalar ci (n + 5)))
    (e7 : R.exprs[n + 7]? = some (.fixed t' [] [pA])) (e8 : R.exprs[n + 8]? = some (.apply (n + 6) (n + 7))) :
    ∃ kH kG, Cat.fixed t (legWord R.program [pA]) (legWord R.program [pA]) = some kH ∧
      Cat.fixed t' (legWord R.program []) (legWord R.program [pA]) = some kG ∧
      Record.nodeTagged Cat K R (n + 8) =
        emitLE (Cat.wrapOcc R.program (Cat.legTag R.program (n + 7) 0) kG [] (Cat.flatW (legWord R.program [pA])))
          (Cat.wrapOcc R.program (Cat.legTag R.program n 0) kH (Cat.flatW (legWord R.program [pA]))
            (Cat.flatW (legWord R.program [pA])))
          (Record.nodeTagged Cat K R j) (Cat.flatAddr R.program pM, false) (Cat.flatAddr R.program pD, false) := by
  have h8 := lt_of_getElem?_eq_some e8
  obtain ⟨kH, hkH⟩ := vacFixedMap_some hE.cov e0
  have eW := nodeTagged_eq_of_plusAt (plusAt_fixedMap (K := K) e0 hkH)
  obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
  have eC : Record.nodeTagged Cat K R (n + 1) = .cup (Cat.flatAddr R.program pM, false) := by
    apply nodeTagged_eq_of_plusAt
    rw [plusAt_eq Cat _ K R _ hj1, hej1]; rfl
  obtain ⟨-, hpI⟩ := plusAt_ident_sl Cat K e3
  have eI := nodeTagged_eq_of_plusAt hpI
  have e2' := (nodeTagged_binop hE e2 (by omega) (by omega) (.inl rfl)).1 rfl
  have e4' := (nodeTagged_binop hE e4 hj (by omega) (.inl rfl)).1 rfl
  have e5' := (nodeTagged_binop hE e5 (by omega) (by omega) (.inr rfl)).2 rfl
  obtain ⟨-, hp6⟩ := plusAt_scalar_sl Cat K e6 (by omega)
  have e6' : Record.nodeTagged Cat K R (n + 6) = Record.nodeTagged Cat K R (n + 5) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp6; rw [hp6]
  have hl7 := vacFixed_legs (K := K) e7
  obtain ⟨kG, hkG, eG⟩ := plusAt_fixed_shape e7 (hE.plusAt hl7)
  obtain ⟨s6, t6, hl6⟩ := exprLegs_of_typed (K := K) hE.typed (show n + 6 < R.exprs.length by omega)
  obtain ⟨-, hp8⟩ := plusAt_apply_sl Cat K hE.typed e8 (by omega) (by omega) (hE.plusAt hl7) (hE.plusAt hl6) hl7 hl6
  have e8' := nodeTagged_eq_of_plusAt hp8
  refine ⟨kH, kG, hkH, hkG, ?_⟩
  rw [e8', eG, e6', e5', e2', e4', eW, eC, eI]
  rfl

/-- The local tensors of the base vector and of the gathering map have the runs of gathering maps. -/
theorem emitSome_gather {ws : WordProgram} {i t t' pA : ℕ} {kH kG : Fin P.R.signature.coupons}
    (hkH : Cat.fixed t (legWord ws [pA]) (legWord ws [pA]) = some kH)
    (hkG : Cat.fixed t' (legWord ws []) (legWord ws [pA]) = some kG) (i' : ℕ) :
    GatherShape (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i' 0) kG [] (Cat.flatW (legWord ws [pA]))) 0
        (Cat.flatW (legWord ws [pA])).length (fun j => 2 + j) (fun j => legCode i' 0 j) ∧
      GatherShape (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) kH (Cat.flatW (legWord ws [pA]))
        (Cat.flatW (legWord ws [pA]))) (Cat.flatW (legWord ws [pA])).length (Cat.flatW (legWord ws [pA])).length
        (fun j => (Cat.flatW (legWord ws [pA])).length + 2 + j)
        (fun j => legCode i 0 ((Cat.flatW (legWord ws [pA])).length + j)) := by
  have hG := gatherShape_fixed (Cat := Cat) ws i' t' [] [pA] hkG
  have h0 : Cat.flatW (legWord ws []) = [] := rfl
  rw [h0] at hG
  simp only [List.length_nil, Nat.zero_add] at hG
  exact ⟨hG, gatherShape_fixed (Cat := Cat) ws i t [pA] [pA] hkH⟩

end Emitted

section Flags

variable {R : Record}

theorem legFlags_of {i o : ℕ} {u w : Word} (hw : Record.legWords Cat K R i 0 = some (u, w)) (ho : o < (u ++ w).length) :
    Record.markerAux Cat K R (0, legCode i 0 o, (0, false)) = !Cat.isColour ((u ++ w).getD o (0, false)) ∧
      Record.runStarts Cat K R i 0 o =
        ((if o < u.length then ((u ++ w).getD o (0, false)).2 else !((u ++ w).getD o (0, false)).2) &&
          !Cat.isColour ((u ++ w).getD o (0, false))) := by
  have hl : Record.legLetter Cat K R i 0 o = some ((u ++ w).getD o (0, false)) := by
    unfold Record.legLetter; rw [hw]
    simp only [Option.bind_some]
    rw [List.getElem?_eq_getElem ho, List.getD_eq_getElem _ _ ho]
  constructor
  · unfold Record.markerAux Record.legAux; rw [legOfCode_legCode]; simp only; rw [hl]
  · unfold Record.runStarts Record.legLeaving Record.legAux; rw [hl, hw]

theorem emitMarkerAux_code {r : Record} (e : ℕ × ℕ × (ℕ × Bool)) :
    Record.markerAux Cat K r e = Record.markerAux Cat K r (0, e.2.1, (0, false)) := rfl

/-- **The flags of the legs of the base vector and of the gathering map** (see the head of the file). -/
theorem emitSome_flags {n t t' pA : ℕ} {kH kG : Fin P.R.signature.coupons}
    (e0 : R.exprs[n]? = some (.fixedMap t [pA] [pA])) (hkH : Cat.fixed t (legWord R.program [pA]) (legWord R.program [pA]) = some kH)
    (e7 : R.exprs[n + 7]? = some (.fixed t' [] [pA]))
    (hkG : Cat.fixed t' (legWord R.program []) (legWord R.program [pA]) = some kG) :
    (∀ i < (Cat.flatW (legWord R.program [pA])).length,
      ∀ e ∈ markers (Cat.wrapOcc R.program (Cat.legTag R.program (n + 7) 0) kG [] (Cat.flatW (legWord R.program [pA]))),
      e.1 = 2 + i → Record.markerAux Cat K R e = !Cat.isColour ((Cat.flatW (legWord R.program [pA])).getD i (0, false)) ∧
        Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
          (!((Cat.flatW (legWord R.program [pA])).getD i (0, false)).2 &&
            !Cat.isColour ((Cat.flatW (legWord R.program [pA])).getD i (0, false)))) ∧
    (∀ i < (Cat.flatW (legWord R.program [pA])).length,
      ∀ e ∈ markers (Cat.wrapOcc R.program (Cat.legTag R.program n 0) kH (Cat.flatW (legWord R.program [pA]))
        (Cat.flatW (legWord R.program [pA]))),
      e.1 = i → Record.markerAux Cat K R e = !Cat.isColour ((Cat.flatW (legWord R.program [pA])).getD i (0, false)) ∧
        Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
          (((Cat.flatW (legWord R.program [pA])).getD i (0, false)).2 &&
            !Cat.isColour ((Cat.flatW (legWord R.program [pA])).getD i (0, false)))) ∧
    (∀ i < (Cat.flatW (legWord R.program [pA])).length,
      ∀ e ∈ markers (Cat.wrapOcc R.program (Cat.legTag R.program n 0) kH (Cat.flatW (legWord R.program [pA]))
        (Cat.flatW (legWord R.program [pA]))),
      e.1 = (Cat.flatW (legWord R.program [pA])).length + 2 + i →
        Record.markerAux Cat K R e = !Cat.isColour ((Cat.flatW (legWord R.program [pA])).getD i (0, false)) ∧
        Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
          (!((Cat.flatW (legWord R.program [pA])).getD i (0, false)).2 &&
            !Cat.isColour ((Cat.flatW (legWord R.program [pA])).getD i (0, false)))) := by
  set v := Cat.flatW (legWord R.program [pA]) with hv
  have gβ : R.exprs.getD (n + 7) (.cup 0) = .fixed t' [] [pA] := by rw [List.getD_eq_getElem?_getD, e7]; rfl
  have gh : R.exprs.getD n (.cup 0) = .fixedMap t [pA] [pA] := by rw [List.getD_eq_getElem?_getD, e0]; rfl
  have wβ : Record.legWords Cat K R (n + 7) 0 = some ([], v) := by
    unfold Record.legWords; rw [gβ]; dsimp only; rw [if_pos ⟨rfl, by rw [hkG]; rfl⟩]; rfl
  have wh : Record.legWords Cat K R n 0 = some (v, v) := by
    unfold Record.legWords; rw [gh]; dsimp only; rw [if_pos ⟨rfl, by rw [hkH]; rfl⟩]
  refine ⟨fun i hi e he h1 => ?_, fun i hi e he h1 => ?_, fun i hi e he h1 => ?_⟩
  · rcases wrapOcc_marker_code R.program (n + 7) kG [] v he with ⟨j, hj, -⟩ | ⟨j, hj, h2, h3⟩
    · simp at hj
    · simp only [List.length_nil] at h2 h3
      have hji : j = i := by omega
      subst hji
      obtain ⟨f1, f2⟩ := legFlags_of (K := K) wβ (o := j) (by simpa using hj)
      rw [emitMarkerAux_code, h3, legOfCode_legCode]
      simp only [Nat.zero_add]
      rw [f1, f2, List.length_nil, if_neg (Nat.not_lt_zero _), List.nil_append]
      exact ⟨rfl, rfl⟩
  · rcases wrapOcc_marker_code R.program n kH v v he with ⟨j, hj, h2, h3⟩ | ⟨j, hj, h2, -⟩
    · have hji : j = i := by omega
      subst hji
      obtain ⟨f1, f2⟩ := legFlags_of (K := K) wh (o := j) (by simp; omega)
      rw [emitMarkerAux_code, h3, legOfCode_legCode, f1, f2, if_pos hj, List.getD_append _ _ _ _ hj]
      exact ⟨rfl, rfl⟩
    · omega
  · rcases wrapOcc_marker_code R.program n kH v v he with ⟨j, hj, h2, -⟩ | ⟨j, hj, h2, h3⟩
    · omega
    · have hji : j = i := by omega
      subst hji
      obtain ⟨f1, f2⟩ := legFlags_of (K := K) wh (o := v.length + j) (by simp; omega)
      rw [emitMarkerAux_code, h3, legOfCode_legCode, f1, f2, if_neg (by omega),
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact ⟨rfl, rfl⟩

end Flags

section Typing

variable {R : Record}

theorem exprLegs_binop_of {j a b : ℕ} {e : ENode} (he : R.exprs[j]? = some e) (ha : a < j) (hb : b < j)
    {la lb : List Item × List Item} (hla : R.exprLegs K a = some la) (hlb : R.exprLegs K b = some lb)
    (hop : e = .mtensor a b) : R.exprLegs K j = some (la.1 ++ lb.1, la.2 ++ lb.2) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [exprLegs_eq K R j hj, hej, hop]
  simp [ENode.legs, ha, hb, hla, hlb]

theorem mcomp_words_of (hT : R.WellTyped K) {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b)) (ha : a < j)
    (hb : b < j) {la lb : List Item × List Item} (hla : R.exprLegs K a = some la)
    (hlb : R.exprLegs K b = some lb) : itemsWord R.program la.2 = itemsWord R.program lb.1 := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  rw [exprLegs_eq K R j hj, hej] at hlg
  simp only [ENode.legs, ha, hb, ite_true, hla, hlb, Option.bind_some] at hlg
  split at hlg
  · assumption
  · cases hlg

/-- **The words at the source of the aligned map in the emitted vector**: the letters of the other wire, then those
of the exposed wire; the cup and the identity of the dual read as many letters as the exposed wire. -/
theorem emitSomeL_typing (hE : Record.ExpOK Cat K R) {n t pA pM pD j : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : R.exprs[n + 1]? = some (.cup pM))
    (e2 : R.exprs[n + 2]? = some (.mtensor n (n + 1))) (e3 : R.exprs[n + 3]? = some (.ident pD))
    (e4 : R.exprs[n + 4]? = some (.mtensor j (n + 3))) (hj : j < n + 4)
    (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)))
    (hwD : R.program.word pD = WordNode.dualWord (R.program.word pM)) (hpM : pM < R.program.length)
    (hpD : pD < R.program.length) {sJ tJ : List Item} (hlJ : R.exprLegs K j = some (sJ, tJ)) :
    Cat.flatW (itemsWord R.program sJ) = Cat.flatW (legWord R.program [pA]) ++ Cat.flatW (R.program.word pM) ∧
      (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R j) 0).length =
        (Cat.flatW (legWord R.program [pA])).length + (Cat.flatW (R.program.word pM)).length ∧
      (portWordAt (Cat.plusProgram R.program) (Cat.flatAddr R.program pM, false)).length =
        (Cat.flatW (R.program.word pM)).length ∧
      (portWordAt (Cat.plusProgram R.program) (Cat.flatAddr R.program pD, false)).length =
        (Cat.flatW (R.program.word pM)).length := by
  have h5 := lt_of_getElem?_eq_some e5
  have hl0 : R.exprLegs K n = some ([Item.node pA false], [Item.node pA false]) := by
    obtain ⟨hj0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
    rw [exprLegs_eq K R n hj0, hej0]; rfl
  have hl1 : R.exprLegs K (n + 1) = some ([], [Item.node pM false, Item.node pM true]) := by
    obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
    rw [exprLegs_eq K R (n + 1) hj1, hej1]; rfl
  obtain ⟨hl3, -⟩ := plusAt_ident_sl Cat K e3
  have hl2 := exprLegs_binop_of (K := K) e2 (by omega) (by omega) hl0 hl1 rfl
  have hl4 := exprLegs_binop_of (K := K) e4 hj (by omega) hlJ hl3 rfl
  have hw := mcomp_words_of hE.typed e5 (by omega) (by omega) hl2 hl4
  simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Item.word, hwD,
    List.append_nil, List.nil_append] at hw
  have hsJ : itemsWord R.program sJ = R.program.word pA ++ R.program.word pM := by
    have : (R.program.word pA ++ R.program.word pM) ++ WordNode.dualWord (R.program.word pM) =
        itemsWord R.program sJ ++ WordNode.dualWord (R.program.word pM) := by
      rw [List.append_assoc, hw]; rfl
    exact (List.append_cancel_right this).symm
  have hfa : Cat.flatW (legWord R.program [pA]) = Cat.flatW (R.program.word pA) := by
    simp [legWord]
  have h1 : Cat.flatW (itemsWord R.program sJ) =
      Cat.flatW (legWord R.program [pA]) ++ Cat.flatW (R.program.word pM) := by
    rw [hsJ, hfa]; simp [PlusCatalogue.flatW]
  refine ⟨h1, ?_, length_portWordAt_flatAddr (Cat := Cat) (ws := R.program) hpM false, ?_⟩
  · obtain ⟨src, tgt, hlg, -, -, hin⟩ := hE.typed j (by omega)
    rw [hlJ] at hlg
    simp only [Option.some.injEq, Prod.mk.injEq] at hlg
    obtain ⟨rfl, rfl⟩ := hlg
    rw [(Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hlJ 0).1,
      pLen_ports_flatW (Cat := Cat) _ (fun it hit => hin it (List.mem_append_left _ hit)), h1, List.length_append]
  · rw [length_portWordAt_flatAddr (Cat := Cat) (ws := R.program) hpD false, hwD, length_flatW_dualWord]

end Typing

section Letters

/-- **The source letters of the aligned map and the letters of the readout**: the source letters are those of the
other wire, then those of the exposed wire; the readout reads the dual string of the exposed wire, so its letter
`m - 1 - i` is the source letter `|v| + i` read the other way. -/
theorem emit_srcL {sJ : List Item} {ws : WordProgram} {v : Word} {W0 : Word}
    (h1 : Cat.flatW (itemsWord ws sJ) = v ++ Cat.flatW W0) :
    (∀ j < v.length, (Cat.flatW (itemsWord ws sJ)).getD j (0, false) = v.getD j (0, false)) ∧
      ∀ i < (Cat.flatW W0).length, ∃ a, (Cat.flatW (WordNode.dualWord W0))[(Cat.flatW W0).length - 1 - i]? = some a ∧
        a.1 = ((Cat.flatW (itemsWord ws sJ)).getD (v.length + i) (0, false)).1 ∧
        a.2 = !((Cat.flatW (itemsWord ws sJ)).getD (v.length + i) (0, false)).2 := by
  refine ⟨fun j hj => by rw [h1, List.getD_append _ _ _ _ hj], fun i hi => ?_⟩
  have hd : Cat.flatW (WordNode.dualWord W0) = WordNode.dualWord (Cat.flatW W0) := Cat.flatMap_wl_dualWord W0
  rw [hd, h1, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  refine ⟨((Cat.flatW W0)[i].1, !(Cat.flatW W0)[i].2), ?_, ?_, ?_⟩
  · simp only [WordNode.dualWord, List.getElem?_map]
    rw [List.getElem?_reverse (by omega), show (Cat.flatW W0).length - 1 - ((Cat.flatW W0).length - 1 - i) = i by omega,
      List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_getElem _ _ hi]

end Letters

end SymPlGH.Paper.Section14Record
