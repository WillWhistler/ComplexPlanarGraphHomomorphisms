module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvRotTyped

/-!
# The unshaded bigon on records: the juxtaposition with `β_N` has its items (Theorem 14.10, `The content`)

The nodes of the juxtaposition of a content with its form and the base vector `β_N` on the node `pA` of its letter
have their items and typecheck; with the target items `T` of the content and of its map, the new content and map have
the target items `T pA` (`vacJuxt_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem wireNodes_append (K : RecordKit) (a b : List (Option ℕ)) : wireNodes K (a ++ b) = wireNodes K a ++ wireNodes K b := by
  simp [wireNodes]

theorem length_wireNodes (K : RecordKit) (os : List (Option ℕ)) :
    (wireNodes K os).length = (os.flatMap Option.toList).length := by
  simp [wireNodes]

/-- **The juxtaposition with `β_N` keeps the items.** -/
theorem vacJuxt_typed (ops : KitFormOps K Kt letters bank Gen) {N pA : ℕ} (rf : Record × BVForm)
    (hO : OldExprs K rf.1) (hf : rf.1.FormSoundAt K Kt rf.2) (hR : OptBank bank true rf.2.right)
    (hL : OptBank bank false rf.2.left) (hpA : pA < rf.1.program.length) (hpw : rf.1.program.word pA = [K.wire N])
    {S T : List Item} (hc : rf.1.exprLegs K rf.2.node = some ([], T)) (hm : rf.1.exprLegs K rf.2.map = some (S, T)) :
    let R := (vacJuxtStep ops N pA rf).1
    (∀ k (hk : k < 7), VTyped R.program (R.exprLegs K (rf.1.exprs.length + k)) (nodeValue K R (rf.1.exprs.length + k))) ∧
      R.ExprTypedFrom K rf.1.exprs.length ∧
      R.exprLegs K (rf.1.exprs.length + 6) = some ([], T ++ [Item.node pA false]) ∧
      ∃ S', R.exprLegs K (rf.1.exprs.length + 5) = some (S', T ++ [Item.node pA false]) := by
  intro R
  obtain ⟨he, hp, -, -, -⟩ := vacJuxtStep_eq ops N pA rf
  set f := rf.2 with hfd
  set gR := ops.gatherR f.right f.left none (some N) with hgR
  set gL := ops.gatherL f.right f.left none (some N) with hgL
  set b := rf.1.program.length with hb
  have hext : rf.1.Extends R := ⟨⟨_, hp⟩, ⟨_, he⟩⟩
  have wA : R.program.word pA = [K.wire N] := by rw [hext.word pA hpA, hpw]
  have hpl : R.program.length = b + ([gR, gL, f.right, f.left].flatMap Option.toList).length := by
    rw [hp, List.length_append, length_wireNodes]
  have hsrc : ∀ p ∈ wireAddrs b [gR, gL], p < R.program.length := fun p hp' => by
    have := (mem_wireAddrs b [gR, gL] p hp').2; rw [hpl]; simp at this ⊢; omega
  have hsl : (wireAddrs b [gR, gL]).length = ([gR, gL].flatMap Option.toList).length := length_wireAddrs _ _
  have htgt : ∀ p ∈ wireAddrs (b + (wireAddrs b [gR, gL]).length) [f.right, f.left] ++ [pA], p < R.program.length :=
    fun p hp' => by
      rcases List.mem_append.mp hp' with h | h
      · have := (mem_wireAddrs _ [f.right, f.left] p h).2; rw [hpl, hsl] at *; simp at this ⊢; omega
      · simp only [List.mem_singleton] at h; subst h; exact lt_of_lt_of_le hpA hext.programLength_le
  have wT : legWord R.program (wireAddrs (b + (wireAddrs b [gR, gL]).length) [f.right, f.left]) =
      K.baseWordOf f.right f.left := by
    have e : R.program = (rf.1.program ++ wireNodes K [gR, gL]) ++ wireNodes K [f.right, f.left] ++ [] := by
      rw [hp, show [gR, gL, f.right, f.left] = [gR, gL] ++ [f.right, f.left] from rfl, wireNodes_append]; simp
    have hl : (rf.1.program ++ wireNodes K [gR, gL]).length = b + (wireAddrs b [gR, gL]).length := by
      rw [List.length_append, length_wireNodes, hsl]
    rw [e, ← hl, legWord_wireAddrs, baseWordOf_eq]
  set D := vacJuxtNodes ops N pA rf.1.exprs.length rf.1.program.length rf.2 with hD
  have hDl : D.length = 7 := rfl
  have L := fun k (hk : k < 7) => vac_legs_at K (R := R) (s := rf.1) (D := D) he k (by rw [hDl]; exact hk)
  have V := fun k (hk : k < 7) => vac_value_at K (R := R) (s := rf.1) (D := D) he k (by rw [hDl]; exact hk)
  have oM := vtyped_old hO hext hf.2.1
  have oN := vtyped_old hO hext hf.1
  have eM : R.exprLegs K f.map = some (S, T) := by
    rw [exprLegs_extend hO.detached hext hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ hf.2.1, hm]
  have eN : R.exprLegs K f.node = some ([], T) := by
    rw [exprLegs_extend hO.detached hext hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ hf.1, hc]
  have vM : nodeValue K R f.map = nodeValue K rf.1 f.map :=
    nodeValue_extend hO.detached hext hO.backward hO.below _ hf.2.1
  have hMs : (nodeValue K rf.1 f.map).src = K.baseWordOf f.right f.left := by
    rw [hf.2.2.1]; exact (vacBaseOf_shape ops hR hL).2
  have hnlt := hf.1
  have hmlt := hf.2.1
  generalize hn : rf.1.exprs.length = n at *
  clear_value D
  subst hD
  -- node n: the base vector of `N`
  have L0 := L 0 (by omega)
  have V0 := V 0 (by omega)
  simp only [Nat.add_zero] at L0 V0
  have t0 : VTyped R.program (R.exprLegs K n) (nodeValue K R n) := by
    rw [L0, V0]; exact vtyped_fixed K _ _ _ _ _ _ (by simp) (by simp; exact lt_of_lt_of_le hpA hext.programLength_le)
  have l0 : R.exprLegs K n = some ([], [Item.node pA false]) := by rw [L0]; rfl
  -- node n + 1: the gathering map of `N` alone
  have t1 : VTyped R.program (R.exprLegs K (n + 1)) (nodeValue K R (n + 1)) := by
    rw [L 1 (by omega), V 1 (by omega)]
    exact vtyped_fixedMap K _ _ _ _ _ _ (by simp; exact lt_of_lt_of_le hpA hext.programLength_le)
      (by simp; exact lt_of_lt_of_le hpA hext.programLength_le)
  have l1 : R.exprLegs K (n + 1) = some ([Item.node pA false], [Item.node pA false]) := by rw [L 1 (by omega)]; rfl
  have v1 : (nodeValue K R (n + 1)).src = [K.wire N] := by
    rw [V 1 (by omega)]; simp [vacJuxtNodes, ENode.value, legWord, wA]
  -- node n + 2: the gathering map
  have t2 : VTyped R.program (R.exprLegs K (n + 2)) (nodeValue K R (n + 2)) := by
    rw [L 2 (by omega), V 2 (by omega)]; exact vtyped_fixedMap K _ _ _ _ _ _ hsrc htgt
  have l2 : R.exprLegs K (n + 2) = some ((wireAddrs b [gR, gL]).map (Item.node · false),
      (wireAddrs (b + (wireAddrs b [gR, gL]).length) [f.right, f.left] ++ [pA]).map (Item.node · false)) := by
    rw [L 2 (by omega)]; rfl
  have v2 : (nodeValue K R (n + 2)).tgt = K.baseWordOf f.right f.left ++ [K.wire N] := by
    rw [V 2 (by omega)]
    show legWord R.program (wireAddrs (b + (wireAddrs b [gR, gL]).length) [f.right, f.left] ++ [pA]) = _
    rw [legWord_append_left, wT]; simp [legWord, wA]
  -- node n + 3: the map ⊗ id
  have r3 := vtyped_mtensor K R.program (fun j => if j < n + 3 then R.exprLegs K j else none)
    (fun j => if j < n + 3 then nodeValue K R j else NVal.unit) f.map (n + 1) (xa := (S, T))
    (xb := ([Item.node pA false], [Item.node pA false])) (by rw [if_pos (by omega)]; exact eM)
    (by rw [if_pos (by omega)]; exact l1) (by rw [if_pos (by omega), if_pos (by omega)]; exact oM)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t1)
  have t3 : VTyped R.program (R.exprLegs K (n + 3)) (nodeValue K R (n + 3)) := by
    rw [L 3 (by omega), V 3 (by omega)]; exact r3.1
  have l3 : R.exprLegs K (n + 3) = some (S ++ [Item.node pA false], T ++ [Item.node pA false]) := by
    rw [L 3 (by omega)]; exact r3.2
  have v3 : (nodeValue K R (n + 3)).src = K.baseWordOf f.right f.left ++ [K.wire N] := by
    have hlt3 : rf.2.map < n + 3 := Nat.lt_of_lt_of_le (show f.map < n from hmlt) (by omega)
    rw [V 3 (by omega)]
    simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero, ENode.value, NVal.tensor, if_pos hlt3, if_pos (show n + 1 < n + 3 by omega), v1]
    simp only [hfd] at vM hMs
    simp only [vM, hMs]
    rfl
  -- node n + 4: the composite
  have r4 := vtyped_mcomp K R.program (fun j => if j < n + 4 then R.exprLegs K j else none)
    (fun j => if j < n + 4 then nodeValue K R j else NVal.unit) (n + 2) (n + 3)
    (by rw [if_pos (by omega)]; exact l2) (by rw [if_pos (by omega)]; exact l3)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t2)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t3)
    (by rw [if_pos (by omega), if_pos (by omega), v2, v3])
  have t4 : VTyped R.program (R.exprLegs K (n + 4)) (nodeValue K R (n + 4)) := by
    rw [L 4 (by omega), V 4 (by omega)]; exact r4.1
  have l4 : R.exprLegs K (n + 4) = some ((wireAddrs b [gR, gL]).map (Item.node · false), T ++ [Item.node pA false]) := by
    rw [L 4 (by omega)]; exact r4.2
  -- node n + 5: the scalar
  have r5 := vtyped_scalar K R.program (fun j => if j < n + 5 then R.exprLegs K j else none)
    (fun j => if j < n + 5 then nodeValue K R j else NVal.unit) (ops.gatherConst f.right f.left none (some N)) (n + 4)
    (by rw [if_pos (by omega)]; exact l4) (by rw [if_pos (by omega), if_pos (by omega)]; exact t4)
  have t5 : VTyped R.program (R.exprLegs K (n + 5)) (nodeValue K R (n + 5)) := by
    rw [L 5 (by omega), V 5 (by omega)]; exact r5.1
  have l5 : R.exprLegs K (n + 5) = some ((wireAddrs b [gR, gL]).map (Item.node · false), T ++ [Item.node pA false]) := by
    rw [L 5 (by omega)]; exact r5.2
  -- node n + 6: the juxtaposition
  have r6 := vtyped_juxt K R.program (fun j => if j < n + 6 then R.exprLegs K j else none)
    (fun j => if j < n + 6 then nodeValue K R j else NVal.unit) f.node n
    (by rw [if_pos (by omega)]; exact eN) (by rw [if_pos (by omega)]; exact l0)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact oN)
    (by rw [if_pos (by omega), if_pos (by omega)]; exact t0)
  have t6 : VTyped R.program (R.exprLegs K (n + 6)) (nodeValue K R (n + 6)) := by
    rw [L 6 (by omega), V 6 (by omega)]; exact r6.1
  have l6 : R.exprLegs K (n + 6) = some ([], T ++ [Item.node pA false]) := by
    rw [L 6 (by omega)]; exact r6.2
  refine ⟨fun k hk => ?_, fun i hi hle => ?_, l6, ⟨_, l5⟩⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
    · exact t5
    · exact t6
  · have hi' : i - n < 7 := by rw [he, List.length_append] at hi; simp [vacJuxtNodes, juxtNodes] at hi; omega
    have e : R.exprs[i] = (vacJuxtNodes ops N pA n b f)[i - n]'(by simp [vacJuxtNodes, juxtNodes]; omega) := by
      rw [List.getElem_of_eq he, List.getElem_append_right (by omega)]
      simp only [hn]; rfl
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
    simp only [show n + k - n = k by omega] at hi' ⊢
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [vacJuxtNodes]
    · simp [vacJuxtNodes]
    · simp [vacJuxtNodes]
    · simp [vacJuxtNodes, juxtNodes]
    · simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getElem_cons_zero]
      rw [v2, v3]
    · simp [vacJuxtNodes, juxtNodes]
    · simp [vacJuxtNodes, juxtNodes]

end SymPlGH.Paper.Section14Record
