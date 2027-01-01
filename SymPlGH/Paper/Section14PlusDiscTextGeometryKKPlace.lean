module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKOps

/-! The keys of a placed cup retain the old keys and move each old position
by at most two steps per inserted block. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram_run entProgram_run inProgram_run natProgram_run
  idxsProgram_run takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP_run appP_run addP_run singleProgram_run)

private theorem kk_trace_length (t : List Step × ℕ) (q : List Step) :
    (traceApply t q).length ≤ q.length + 2 := by
  unfold traceApply
  split
  next h =>
    obtain ⟨r, rfl⟩ := h
    rw [List.drop_left, actPos_eq]
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  exact Nat.le_add_right _ _

private theorem kk_applyTs_length (ts : List (List Step × ℕ)) (q : List Step) :
    (applyTs ts q).length ≤ q.length + 2 * ts.length := by
  unfold applyTs
  induction ts generalizing q with
  | nil => simp
  | cons t ts ih =>
    have h := ih (traceApply t q)
    have hq := kk_trace_length t q
    rw [List.foldl_cons, List.length_cons]
    omega

private theorem kk_applyTs_cost (ts : List (List Step × ℕ)) (ks : KeyList) :
    kCost (ks.map fun y => (applyTs ts y.1, y.2)) ≤ kCost ks + 2 * ts.length := by
  apply kCost_le.mpr
  constructor
  · rw [List.length_map]
    exact (kCost_length ks).trans (Nat.le_add_right _ _)
  · intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    have hc := kCost_mem hy
    have hp := kk_applyTs_length ts y.1
    simp only [kCell] at hc ⊢
    omega

theorem kCost_insCupsC (ts : List (List Step × ℕ)) (kl : List OccKey) (ks : KeyList) :
    kCost (insCupsC ts kl ks) ≤ kCost (insCupsC ts kl []) + kCost ks + 2 * ts.length := by
  have he : insCupsC ts kl ks = insCupsC ts kl [] ++ ks.map (fun y => (applyTs ts y.1, y.2)) := by
    simp only [insCupsC, List.map_nil, List.append_nil]
  rw [he, Nat.add_assoc]
  exact (kCost_append _ _).trans (Nat.add_le_add_left (kk_applyTs_cost ts ks) _)

private theorem kk_place_cost (ts : List (List Step × ℕ)) (kl kl' : List OccKey) (d : KK) (u : ℕ)
    (he : kl = kl') :
    let a := insCupsC ts kl (shiftK u d.1)
    let b := insCupsC ts kl' []
    kkCost (a, prefK [Step.tens_l] a) ≤ kkCost (b, prefK [Step.tens_l] b) + kkCost d +
      NB.size u + 2 * ts.length + 5 := by
  subst kl'
  have hi := kCost_insCupsC ts kl (shiftK u d.1)
  have hs := kCost_shift u d.1
  have hd := kkCost_fst d
  have hb := kkCost_fst (insCupsC ts kl [], prefK [Step.tens_l] (insCupsC ts kl []))
  dsimp only at hb ⊢
  apply (kkCost_disc _).trans
  omega

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs)
    {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
    (lensI : Program I (List ℕ) eI LNB)
    (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
    (gapP : Program I (List ℕ) eI LNB)
    (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
      (optionBitEncoding (listBitEncoding traceBits)))

/-- The inserted block keys are independent of the table. The child contributes its
old keys, their shift and the possible extension of each position by the traces. -/
theorem placeKKP_cost (tab : List KK) (i : ℕ) (x : I) (p a n : ℕ) :
    kkCost ((placeKKP Cat CP recP lensI offP gapP tracesP).run (tab, ((true, (i, .placeCup p a n)), x))) ≤
      kkCost ((placeKKP Cat CP recP lensI offP gapP tracesP).run ([], ((true, (i, .placeCup p a n)), x))) +
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      2 * ((tracesP.run (x, i)).getD []).length + 5 := by
  cases ht : tracesP.run (x, i) with
  | none =>
    simp only [placeKKP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, optionIsSome_run, ht, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, constant_run]
    omega
  | some ts =>
    simp only [placeKKP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, optionIsSome_run, ht, Option.isSome_some, ↓reduceIte, kPref_run, Option.getD_some]
    simp only [placeInsP, shiftWrapKeysP_run, List.getD_nil, List.map_nil, kOffP, kFst, kChildP, kArgP, kNodeEP, kXP, kIP,
      kTabP, getDP_run, natProgram_run, enodeFieldsP_run, ENode.fields, List.getD_cons_succ,
      List.getD_cons_zero, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, optionGetD_run, insCupsCP_run, ht, Option.getD_some]
    refine kk_place_cost ts _ _ (tab.getD a ([], [])) (offP.run (x, i, [Step.compL])) ?_
    simp only [wrapBlockKeyP, wrapBandKeyP_run, wrapRefsP, refsAtP, mapWithProgram_run, takeP_run,
      addP_run, natProgram_run, entProgram_run, inProgram_run, singleProgram_run, kFlatLenP,
      kWsP, kLensP, kXP, enodeFieldsP_run, programP_run, wrapCutsP_run, appP_run, getDP_run, Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]


end SymPlGH.Paper.Section14Composite
