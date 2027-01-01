module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKOps

/-! The cost of a rotation or a map of rotated forms. Each wrap contributes one new key,
which pays for its four steps in the common prefix of the child keys. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP_run appP_run)

private abbrev rotRow (ks : KeyList) : KK := (ks, prefK [Step.tens_l] ks)

private theorem rotCost (ks : KeyList) (p : List Step) (u : ℕ) (c : KK)
    (hp : p.length ≤ 4 * ks.length + 9) (l : KeyList)
    (h : kCost l ≤ kCost (prefK p (shiftK u c.1)) + kCost ks) :
    kkCost (rotRow l) ≤ 10 * kkCost (rotRow ks) + kkCost c + NB.size u + 20 := by
  have h₁ := kCost_pref p (shiftK u c.1)
  have h₂ := kCost_shift u c.1
  have h₃ := kkCost_fst c
  have h₄ := kCost_length ks
  have h₅ : kCost ks ≤ kkCost (rotRow ks) := kkCost_fst (rotRow ks)
  apply (kkCost_disc l).trans
  omega

private theorem rot_wrap_length (n : ℕ) : (p36WrapSteps n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [p36WrapSteps, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem rot_empty_child (a : ℕ) : ([] : List KK).getD a ([], []) = ([], []) := by
  simp

private theorem rot_shift_empty (p : List Step) (u : ℕ) : prefK p (shiftK u []) = [] := rfl

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotMapP : Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
    (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))))

private theorem rot_keys_run (tab : List KK) (i : ℕ) (x : I) (a k : ℕ) :
    (rotateKKP Cat CP recP offP rotItemsP).run (tab, ((true, (i, .rotate a k)), x)) =
      if (rotItemsP.run (x, i)).isSome then
        rotRow (prefK ([Step.compL] ++ p36WrapSteps ((rotItemsP.run (x, i)).getD []).length)
                (shiftK (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l]))
                  (tab.getD a ([], [])).1) ++
          geomKeys (rotateE Cat (recP.run x).program ((rotItemsP.run (x, i)).getD []) 0))
      else ([], []) := by
  simp only [rotateKKP, ifProgram_run, kDiscP, Program.fanout_run, appP_run, rotateKeysP_run,
    prefKeysP_run, p36WrapStepsP_run, shiftWrapKeysP_run, optionIsSome_run, optionGetD_run,
    kOffP, kChildP, kArgP, kWsP, programP_run, kFst, getDP_run, natProgram_run, enodeFieldsP_run, ENode.fields,
    Program.comp_run, projectFirst_run, projectSecond_run, constant_run, List.getD_cons_zero,
    kXP, kIP, kNodeEP, kTabP]
  rfl

theorem rotateKKP_cost (tab : List KK) (i : ℕ) (x : I) (a k : ℕ) :
    kkCost ((rotateKKP Cat CP recP offP rotItemsP).run (tab, ((true, (i, .rotate a k)), x))) ≤
      10 * kkCost ((rotateKKP Cat CP recP offP rotItemsP).run ([], ((true, (i, .rotate a k)), x))) +
        kkCost (tab.getD a ([], [])) +
        NB.size (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l])) + 20 := by
  rw [rot_keys_run, rot_keys_run, rot_empty_child]
  simp only [rot_shift_empty, List.nil_append]
  split
  · apply rotCost _ _ _ _ ?_ _ (kCost_append _ _)
    simp only [geomKeys, rotateE, List.length_map, List.length_range, List.length_append,
      List.length_cons, List.length_nil, rot_wrap_length]
    omega
  · simp

private def rotFlag (b : Bool) : List Step := if b then [Step.compR, Step.tens_l] else []

private theorem rotFlag_length (b : Bool) : (rotFlag b).length ≤ 2 := by
  cases b <;> decide

private def rotMapList (ws : WordProgram) (d : List Item × Bool × Bool × ℕ) (inner : KeyList) : KeyList :=
  let ps := rotPorts Cat ws d.1
  let r := rotFlag d.2.1
  let l := rotFlag d.2.2.1
  let pre := [Step.compL] ++ r ++ l
  let p := pre ++ p36WrapSteps ps.length ++ l ++ r
  ((List.range ps.length).map fun j =>
    (pre ++ p36WrapSteps j, ownKey (ps.getD j (0, false)) (d.2.2.2 + 2 * j))) ++ prefK p inner

private theorem rotMapList_cost (ws : WordProgram) (d : List Item × Bool × Bool × ℕ) (u : ℕ) (c : KK) :
    kkCost (rotRow (rotMapList Cat ws d (shiftK u c.1))) ≤
      10 * kkCost (rotRow (rotMapList Cat ws d (shiftK u []))) + kkCost c + NB.size u + 20 := by
  simp only [rotMapList, rot_shift_empty, List.append_nil]
  apply rotCost _ _ _ _ ?_ _ ((kCost_append _ _).trans (Nat.add_comm _ _).le)
  have hr := rotFlag_length d.2.1
  have hl := rotFlag_length d.2.2.1
  simp only [List.length_map, List.length_range, List.length_append,
    List.length_cons, List.length_nil, rot_wrap_length]
  omega

private theorem rot_map_keys_run (tab : List KK) (i : ℕ) (x : I) (tR tL j k : ℕ) :
    (rotMapKKP Cat CP recP offP rotMapP).run (tab, ((true, (i, .rotMap tR tL j k)), x)) =
      if (rotMapP.run (x, i)).isSome then
        rotRow (rotMapList Cat (recP.run x).program ((rotMapP.run (x, i)).getD ([], false, false, 0))
          (shiftK (offP.run (x, i, [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]))
            (tab.getD j ([], [])).1))
      else ([], []) := by
  simp only [rotMapKKP, kRmP, rotMapKeysP, rotationBandsP_run, geomRotPortsP_run, geomInclPreP,
    ifProgram_run, kDiscP, Program.fanout_run, appP_run, prefKeysP_run, p36WrapStepsP_run,
    shiftWrapKeysP_run, optionIsSome_run, optionGetD_run,
    kOffP, kChildP, kArgP, kWsP, programP_run, kFst, getDP_run, natProgram_run, enodeFieldsP_run, ENode.fields,
    Program.comp_run, projectFirst_run, projectSecond_run, constant_run, List.getD_cons_zero, List.getD_cons_succ,
    kXP, kIP, kNodeEP, kTabP]
  rfl

theorem rotMapKKP_cost (tab : List KK) (i : ℕ) (x : I) (tR tL j k : ℕ) :
    kkCost ((rotMapKKP Cat CP recP offP rotMapP).run (tab, ((true, (i, .rotMap tR tL j k)), x))) ≤
      10 * kkCost ((rotMapKKP Cat CP recP offP rotMapP).run ([], ((true, (i, .rotMap tR tL j k)), x))) +
        kkCost (tab.getD j ([], [])) +
        NB.size (offP.run (x, i, [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])) + 20 := by
  rw [rot_map_keys_run, rot_map_keys_run, rot_empty_child]
  split
  · exact rotMapList_cost Cat _ _ _ (tab.getD j ([], []))
  · simp


end SymPlGH.Paper.Section14Composite
