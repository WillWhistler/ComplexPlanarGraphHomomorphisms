module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvTyping

/-!
# The unshaded bigon on records: the emitted vector has its items (Theorem 14.10, `The content`)

The nodes of the emitted vector have their items and typecheck (`vacDisk_typed`): with the items `S T` of the map `J`
of the old form, `G` has the target items `T M^∨` (the dual of the letter node `pA` of `M`, written at `P`), and so
does the emitted vector, on the empty source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit}

/-- An old node of a well-typed record keeps its items in an extension. -/
theorem vtyped_old {s R : Record} (hO : OldExprs K s) (h : s.Extends R) {i : ℕ} (hi : i < s.exprs.length) :
    VTyped R.program (R.exprLegs K i) (nodeValue K R i) := by
  obtain ⟨src, tgt, he, hs, ht, hon⟩ := hO.typed i hi
  obtain ⟨more, hm⟩ := h.program
  refine ⟨src, tgt, ?_, ?_, ?_, ?_⟩
  · rw [exprLegs_extend hO.detached h hO.backward hO.below (itemsOn_of_wellTyped hO.typed) i hi, he]
  · rw [nodeValue_extend hO.detached h hO.backward hO.below i hi, hm,
      itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit), hs]
  · rw [nodeValue_extend hO.detached h hO.backward hO.below i hi, hm,
      itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_right _ hit), ht]
  · intro it hit; rw [hm]; exact (hon it hit).append more

theorem envL_lt (R : Record) {n k j : ℕ} (h : j < n + k) :
    (fun j => if j < n + k then R.exprLegs K j else none) j = R.exprLegs K j := by simp [h]

theorem envV_lt (R : Record) {n k j : ℕ} (h : j < n + k) :
    (fun j => if j < n + k then nodeValue K R j else NVal.unit) j = nodeValue K R j := by simp [h]

section Disk

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The emitted vector with a right wire has its items.** -/
theorem vacDisk_typed_some (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (s : Record)
    (hO : OldExprs K s) {b N : ℕ} (hR : fm.right = some b) (hpA : pA < s.program.length)
    (hpw : s.program.word pA = [K.wire N]) (hj : fm.map < s.exprs.length)
    (hJs : (nodeValue K s fm.map).src = [K.wire b, K.wire N]) {Sj Tj : List Item}
    (hJ : s.exprLegs K fm.map = some (Sj, Tj)) :
    let R := vacDiskStep ops uTag pA fi fm s
    (∀ k (hk : k < 8), VTyped R.program (R.exprLegs K (s.exprs.length + k)) (nodeValue K R (s.exprs.length + k))) ∧
      R.ExprTypedFrom K s.exprs.length ∧
      R.exprLegs K (s.exprs.length + 7) = some ([], Tj ++ [Item.node s.program.length false]) ∧
      R.exprLegs K (s.exprs.length + 5) = some ([Item.node (s.program.length + 1) false],
        Tj ++ [Item.node s.program.length false]) := by
  intro R
  obtain ⟨hp, he, -⟩ := vacDiskStep_parts ops uTag pA fi fm s
  rw [hR] at hp he
  set P := s.program.length with hP
  have hext : s.Extends R := ⟨⟨_, hp⟩, ⟨_, he⟩⟩
  have hRl : R.program.length = P + 2 := by rw [hp]; simp [hP]
  have wA : R.program.word pA = [K.wire N] := by rw [hext.word pA hpA, hpw]
  have wD : R.program.word P = WordNode.dualWord [K.wire N] := by
    rw [hp, show s.program ++ ([WordNode.dual pA] ++ (some b).toList.map fun b => WordNode.letter (K.wire b).1 (K.wire b).2)
      = (s.program ++ [WordNode.dual pA]) ++ [WordNode.letter (K.wire b).1 (K.wire b).2] by simp,
      WordProgram.word_append _ _ (by simp [hP])]
    rw [show P = s.program.length from hP.symm, word_snoc]
    simp [WordNode.read, hpw]
  have wB : R.program.word (P + 1) = [K.wire b] := by
    rw [hp, show s.program ++ ([WordNode.dual pA] ++ (some b).toList.map fun b => WordNode.letter (K.wire b).1 (K.wire b).2)
      = (s.program ++ [WordNode.dual pA]) ++ [WordNode.letter (K.wire b).1 (K.wire b).2] by simp]
    rw [show P + 1 = (s.program ++ [WordNode.dual pA]).length by simp [hP], word_snoc]
    rfl
  set D := vacDiskNodes ops uTag s.exprs.length fm.map pA P (P + 1) (some b) with hD
  have hDl : D.length = 8 := rfl
  have L := fun k (hk : k < 8) => vac_legs_at K (R := R) (s := s) (D := D) he k (by rw [hDl]; exact hk)
  have V := fun k (hk : k < 8) => vac_value_at K (R := R) (s := s) (D := D) he k (by rw [hDl]; exact hk)
  have oJ := vtyped_old hO hext hj
  have eJ : R.exprLegs K fm.map = some (Sj, Tj) := by
    rw [exprLegs_extend hO.detached hext hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ hj, hJ]
  have vJ : nodeValue K R fm.map = nodeValue K s fm.map := nodeValue_extend hO.detached hext hO.backward hO.below _ hj
  generalize hn : s.exprs.length = n at *
  clear_value D
  subst hD
  -- node n: the gathering map of the right wire alone
  have L0 := L 0 (by omega)
  have V0 := V 0 (by omega)
  simp only [Nat.add_zero] at L0 V0
  have t0 : VTyped R.program (R.exprLegs K n) (nodeValue K R n) := by
    rw [L0, V0]; exact vtyped_fixedMap K _ _ _ _ _ _ (by simp; omega) (by simp; omega)
  have l0 : R.exprLegs K n = some ([Item.node (P + 1) false], [Item.node (P + 1) false]) := by
    rw [L0]; rfl
  have v0 : (nodeValue K R n).src = [K.wire b] ∧ (nodeValue K R n).tgt = [K.wire b] := by
    rw [V0]; simp [vacDiskNodes, ENode.value, legWord, wB]
  -- node n + 1: the cup of `M`
  have t1 : VTyped R.program (R.exprLegs K (n + 1)) (nodeValue K R (n + 1)) := by
    rw [L 1 (by omega), V 1 (by omega)]; exact vtyped_cup K _ _ _ _ (by omega)
  have l1 : R.exprLegs K (n + 1) = some ([], [Item.node pA false, Item.node pA true]) := by
    rw [L 1 (by omega)]; rfl
  -- node n + 2: the two side by side
  have r2 := vtyped_mtensor K R.program (fun j => if j < n + 2 then R.exprLegs K j else none)
    (fun j => if j < n + 2 then nodeValue K R j else NVal.unit) n (n + 1)
    (by rw [if_pos (by omega)]; exact l0) (by rw [if_pos (by omega)]; exact l1)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t0) (by rw [if_pos (by omega), if_pos (by omega)]; exact t1)
  have t2 : VTyped R.program (R.exprLegs K (n + 2)) (nodeValue K R (n + 2)) := by
    rw [L 2 (by omega), V 2 (by omega)]; exact r2.1
  have l2 : R.exprLegs K (n + 2) = some ([Item.node (P + 1) false] ++ [],
      [Item.node (P + 1) false] ++ [Item.node pA false, Item.node pA true]) := by
    rw [L 2 (by omega)]; exact r2.2
  have v2 : (nodeValue K R (n + 2)).tgt = [K.wire b] ++ ([K.wire N] ++ WordNode.dualWord [K.wire N]) := by
    rw [V 2 (by omega)]
    simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.value, NVal.tensor,
      if_pos (show n < n + 2 by omega), if_pos (show n + 1 < n + 2 by omega)]
    rw [v0.2, V 1 (by omega)]
    simp [vacDiskNodes, ENode.value, NVal.cupOf, wA]
  have v2s : (nodeValue K R (n + 2)).src = [K.wire b] := by
    rw [V 2 (by omega)]
    simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.value, NVal.tensor,
      if_pos (show n < n + 2 by omega), if_pos (show n + 1 < n + 2 by omega)]
    rw [v0.1, V 1 (by omega)]
    simp [vacDiskNodes, ENode.value, NVal.cupOf]
  -- node n + 3: ident P
  have t3 : VTyped R.program (R.exprLegs K (n + 3)) (nodeValue K R (n + 3)) := by
    rw [L 3 (by omega), V 3 (by omega)]; exact vtyped_ident K _ _ _ _ (by omega)
  have l3 : R.exprLegs K (n + 3) = some ([Item.node P false], [Item.node P false]) := by
    rw [L 3 (by omega)]; rfl
  have v3 : (nodeValue K R (n + 3)).src = WordNode.dualWord [K.wire N] ∧
      (nodeValue K R (n + 3)).tgt = WordNode.dualWord [K.wire N] := by
    rw [V 3 (by omega)]; exact ⟨wD, wD⟩
  -- node n + 4: J ⊗ id
  have r4 := vtyped_mtensor K R.program (fun j => if j < n + 4 then R.exprLegs K j else none)
    (fun j => if j < n + 4 then nodeValue K R j else NVal.unit) fm.map (n + 3) (xa := (Sj, Tj))
    (xb := ([Item.node P false], [Item.node P false])) (by rw [if_pos (by omega)]; exact eJ)
    (by rw [if_pos (by omega)]; exact l3) (by rw [if_pos (by omega), if_pos (by omega)]; exact oJ)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t3)
  have t4 : VTyped R.program (R.exprLegs K (n + 4)) (nodeValue K R (n + 4)) := by
    rw [L 4 (by omega), V 4 (by omega)]; exact r4.1
  have l4 : R.exprLegs K (n + 4) = some (Sj ++ [Item.node P false], Tj ++ [Item.node P false]) := by
    rw [L 4 (by omega)]; exact r4.2
  have v4 : (nodeValue K R (n + 4)).src = [K.wire b, K.wire N] ++ WordNode.dualWord [K.wire N] := by
    rw [V 4 (by omega)]
    simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.value, NVal.tensor,
      if_pos (show fm.map < n + 4 by omega), if_pos (show n + 3 < n + 4 by omega), vJ, hJs, v3.1]
  -- node n + 5: G
  have r5 := vtyped_mcomp K R.program (fun j => if j < n + 5 then R.exprLegs K j else none)
    (fun j => if j < n + 5 then nodeValue K R j else NVal.unit) (n + 2) (n + 4)
    (by rw [if_pos (by omega)]; exact l2) (by rw [if_pos (by omega)]; exact l4)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t2)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t4)
    (by rw [if_pos (by omega), if_pos (by omega), v2, v4]; simp)
  have t5 : VTyped R.program (R.exprLegs K (n + 5)) (nodeValue K R (n + 5)) := by
    rw [L 5 (by omega), V 5 (by omega)]; exact r5.1
  have l5 : R.exprLegs K (n + 5) = some ([Item.node (P + 1) false], Tj ++ [Item.node P false]) := by
    rw [L 5 (by omega)]; exact r5.2.trans (by simp)
  have v5s : (nodeValue K R (n + 5)).src = [K.wire b] := by
    rw [V 5 (by omega)]
    simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.value, NVal.comp,
      if_pos (show n + 2 < n + 5 by omega), v2s]
  -- node n + 6: the base vector
  have t6 : VTyped R.program (R.exprLegs K (n + 6)) (nodeValue K R (n + 6)) := by
    rw [L 6 (by omega), V 6 (by omega)]
    exact vtyped_fixed K _ _ _ _ _ _ (by simp) (by simp; omega)
  have l6 : R.exprLegs K (n + 6) = some ([], [Item.node (P + 1) false]) := by
    rw [L 6 (by omega)]; rfl
  have v6 : (nodeValue K R (n + 6)).tgt = [K.wire b] := by
    rw [V 6 (by omega)]; simp [vacDiskNodes, ENode.value, legWord, wB]
  -- node n + 7: the emitted vector
  have r7 := vtyped_apply K R.program (fun j => if j < n + 7 then R.exprLegs K j else none)
    (fun j => if j < n + 7 then nodeValue K R j else NVal.unit) (n + 5) (n + 6)
    (by rw [if_pos (by omega)]; exact l5) (by rw [if_pos (by omega)]; exact l6)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t5)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t6)
    (by rw [if_pos (by omega), if_pos (by omega), v6, v5s])
  have t7 : VTyped R.program (R.exprLegs K (n + 7)) (nodeValue K R (n + 7)) := by
    rw [L 7 (by omega), V 7 (by omega)]; exact r7.1
  have l7 : R.exprLegs K (n + 7) = some ([], Tj ++ [Item.node P false]) := by
    rw [L 7 (by omega)]; exact r7.2
  refine ⟨fun k hk => ?_, fun i hi hle => ?_, l7, l5⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
    · exact t5
    · exact t6
    · exact t7
  · have hi' : i - n < 8 := by rw [he, List.length_append] at hi; simp [vacDiskNodes] at hi; omega
    have e : R.exprs[i] = (vacDiskNodes ops uTag n fm.map pA P (P + 1) (some b))[i - n]'(by
        simp [vacDiskNodes]; omega) := by
      rw [List.getElem_of_eq he, List.getElem_append_right (by omega)]
      simp only [hn]
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
    simp only [show n + k - n = k by omega] at hi' ⊢
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [vacDiskNodes]
    · simp [vacDiskNodes]
    · simp [vacDiskNodes]
    · simp [vacDiskNodes]
    · simp [vacDiskNodes]
    · simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [v2, v4]; simp
    · simp [vacDiskNodes]
    · simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [v6, v5s]

/-- **The emitted vector without a right wire has its items.** -/
theorem vacDisk_typed_none (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (s : Record)
    (hO : OldExprs K s) {N : ℕ} (hR : fm.right = none) (hpA : pA < s.program.length)
    (hpw : s.program.word pA = [K.wire N]) (hj : fm.map < s.exprs.length)
    (hJs : (nodeValue K s fm.map).src = [K.wire N]) {Sj Tj : List Item}
    (hJ : s.exprLegs K fm.map = some (Sj, Tj)) :
    let R := vacDiskStep ops uTag pA fi fm s
    (∀ k (hk : k < 6), VTyped R.program (R.exprLegs K (s.exprs.length + k)) (nodeValue K R (s.exprs.length + k))) ∧
      R.ExprTypedFrom K s.exprs.length ∧
      R.exprLegs K (s.exprs.length + 5) = some ([], Tj ++ [Item.node s.program.length false]) ∧
      R.exprLegs K (s.exprs.length + 3) = some ([], Tj ++ [Item.node s.program.length false]) := by
  intro R
  obtain ⟨hp, he, -⟩ := vacDiskStep_parts ops uTag pA fi fm s
  rw [hR] at hp he
  set P := s.program.length with hP
  have hext : s.Extends R := ⟨⟨_, hp⟩, ⟨_, he⟩⟩
  have hRl : R.program.length = P + 1 := by rw [hp]; simp [hP]
  have wA : R.program.word pA = [K.wire N] := by rw [hext.word pA hpA, hpw]
  have wD : R.program.word P = WordNode.dualWord [K.wire N] := by
    rw [hp, show s.program ++ ([WordNode.dual pA] ++ (none : Option ℕ).toList.map fun b =>
      WordNode.letter (K.wire b).1 (K.wire b).2) = s.program ++ [WordNode.dual pA] by simp]
    rw [show P = s.program.length from hP.symm, word_snoc]
    simp [WordNode.read, hpw]
  set D := vacDiskNodes ops uTag s.exprs.length fm.map pA P (P + 1) none with hD
  have hDl : D.length = 6 := rfl
  have L := fun k (hk : k < 6) => vac_legs_at K (R := R) (s := s) (D := D) he k (by rw [hDl]; exact hk)
  have V := fun k (hk : k < 6) => vac_value_at K (R := R) (s := s) (D := D) he k (by rw [hDl]; exact hk)
  have oJ := vtyped_old hO hext hj
  have eJ : R.exprLegs K fm.map = some (Sj, Tj) := by
    rw [exprLegs_extend hO.detached hext hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ hj, hJ]
  have vJ : nodeValue K R fm.map = nodeValue K s fm.map := nodeValue_extend hO.detached hext hO.backward hO.below _ hj
  generalize hn : s.exprs.length = n at *
  clear_value D
  subst hD
  -- node n: the cup of `M`
  have L0 := L 0 (by omega)
  have V0 := V 0 (by omega)
  simp only [Nat.add_zero] at L0 V0
  have t0 : VTyped R.program (R.exprLegs K n) (nodeValue K R n) := by
    rw [L0, V0]; exact vtyped_cup K _ _ _ _ (by omega)
  have l0 : R.exprLegs K n = some ([], [Item.node pA false, Item.node pA true]) := by
    rw [L0]; rfl
  have v0 : (nodeValue K R n).src = [] ∧ (nodeValue K R n).tgt = [K.wire N] ++ WordNode.dualWord [K.wire N] := by
    rw [V0]; simp [vacDiskNodes, ENode.value, NVal.cupOf, wA]
  -- node n + 1: ident P
  have t1 : VTyped R.program (R.exprLegs K (n + 1)) (nodeValue K R (n + 1)) := by
    rw [L 1 (by omega), V 1 (by omega)]; exact vtyped_ident K _ _ _ _ (by omega)
  have l1 : R.exprLegs K (n + 1) = some ([Item.node P false], [Item.node P false]) := by
    rw [L 1 (by omega)]; rfl
  have v1 : (nodeValue K R (n + 1)).src = WordNode.dualWord [K.wire N] := by
    rw [V 1 (by omega)]; exact wD
  -- node n + 2: J ⊗ id
  have r2 := vtyped_mtensor K R.program (fun j => if j < n + 2 then R.exprLegs K j else none)
    (fun j => if j < n + 2 then nodeValue K R j else NVal.unit) fm.map (n + 1) (xa := (Sj, Tj))
    (xb := ([Item.node P false], [Item.node P false])) (by rw [if_pos (by omega)]; exact eJ)
    (by rw [if_pos (by omega)]; exact l1) (by rw [if_pos (by omega), if_pos (by omega)]; exact oJ)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t1)
  have t2 : VTyped R.program (R.exprLegs K (n + 2)) (nodeValue K R (n + 2)) := by
    rw [L 2 (by omega), V 2 (by omega)]; exact r2.1
  have l2 : R.exprLegs K (n + 2) = some (Sj ++ [Item.node P false], Tj ++ [Item.node P false]) := by
    rw [L 2 (by omega)]; exact r2.2
  have v2 : (nodeValue K R (n + 2)).src = [K.wire N] ++ WordNode.dualWord [K.wire N] := by
    rw [V 2 (by omega)]
    simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.value, NVal.tensor,
      if_pos (show fm.map < n + 2 by omega), if_pos (show n + 1 < n + 2 by omega), vJ, hJs, v1]
  -- node n + 3: G
  have r3 := vtyped_mcomp K R.program (fun j => if j < n + 3 then R.exprLegs K j else none)
    (fun j => if j < n + 3 then nodeValue K R j else NVal.unit) n (n + 2)
    (by rw [if_pos (by omega)]; exact l0) (by rw [if_pos (by omega)]; exact l2)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t0)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t2)
    (by rw [if_pos (by omega), if_pos (by omega), v0.2, v2])
  have t3 : VTyped R.program (R.exprLegs K (n + 3)) (nodeValue K R (n + 3)) := by
    rw [L 3 (by omega), V 3 (by omega)]; exact r3.1
  have l3 : R.exprLegs K (n + 3) = some ([], Tj ++ [Item.node P false]) := by
    rw [L 3 (by omega)]; exact r3.2
  have v3s : (nodeValue K R (n + 3)).src = [] := by
    rw [V 3 (by omega)]
    simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.value, NVal.comp,
      if_pos (show n < n + 3 by omega), v0.1]
  -- node n + 4: the number one
  have t4 : VTyped R.program (R.exprLegs K (n + 4)) (nodeValue K R (n + 4)) := by
    rw [L 4 (by omega), V 4 (by omega)]
    exact vtyped_fixed K _ _ _ _ _ _ (by simp) (by simp)
  have l4 : R.exprLegs K (n + 4) = some ([], []) := by
    rw [L 4 (by omega)]; rfl
  have v4 : (nodeValue K R (n + 4)).tgt = [] := by
    rw [V 4 (by omega)]; simp [vacDiskNodes, ENode.value, legWord]
  -- node n + 5: the emitted vector
  have r5 := vtyped_apply K R.program (fun j => if j < n + 5 then R.exprLegs K j else none)
    (fun j => if j < n + 5 then nodeValue K R j else NVal.unit) (n + 3) (n + 4)
    (by rw [if_pos (by omega)]; exact l3) (by rw [if_pos (by omega)]; exact l4)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t3)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t4)
    (by rw [if_pos (by omega), if_pos (by omega), v4, v3s])
  have t5 : VTyped R.program (R.exprLegs K (n + 5)) (nodeValue K R (n + 5)) := by
    rw [L 5 (by omega), V 5 (by omega)]; exact r5.1
  have l5 : R.exprLegs K (n + 5) = some ([], Tj ++ [Item.node P false]) := by
    rw [L 5 (by omega)]; exact r5.2
  refine ⟨fun k hk => ?_, fun i hi hle => ?_, l5, l3⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
    · exact t5
  · have hi' : i - n < 6 := by rw [he, List.length_append] at hi; simp [vacDiskNodes] at hi; omega
    have e : R.exprs[i] = (vacDiskNodes ops uTag n fm.map pA P (P + 1) none)[i - n]'(by
        simp [vacDiskNodes]; omega) := by
      rw [List.getElem_of_eq he, List.getElem_append_right (by omega)]
      simp only [hn]
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
    simp only [show n + k - n = k by omega] at hi' ⊢
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [vacDiskNodes]
    · simp [vacDiskNodes]
    · simp [vacDiskNodes]
    · simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [v0.2, v2]
    · simp [vacDiskNodes]
    · simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [v4, v3s]

end Disk

end SymPlGH.Paper.Section14Record
