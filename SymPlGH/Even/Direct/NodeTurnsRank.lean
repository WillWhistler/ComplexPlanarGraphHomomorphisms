module

public import SymPlGH.Even.Direct.NodeTurnsState
public import SymPlGH.Even.Direct.Replay.ReplayOracleAssemble

/-!
# The ranks of the runs of the nodes of a terminal state

See Lemma 14.34. An entering run of a node is its own frame, numbered over the runs of the node
in order, or the unit at a read run; every other run keeps the member the node gives it (`enterFrames_getD`). So a node
is ranked in the sense of the instrumented elimination (`NodeRankAbsR`) as soon as the frames of its leaving members
are entering runs of smaller rank: at a coupon node there is none (its leaving members are the unit), at an owner it is
the rank condition of the members threaded through its recipe (`nodes_rank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Frames

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool)

/-- The member with entered frames at a port and segment, in closed form. -/
theorem enterFrames_getD : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (k : ℕ) (q : ℕ × Bool)
    (i : ℕ) (s : ℕ × Bool × Bool × ℕ), List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss →
    row[k]? = some q → (segsQ q)[i]? = some s →
      ((enterFrames segsQ rd base row mss).getD k []).getD i .one =
        if s.2.2.1 then (mss.getD k []).getD i .one else if (rd q).getD i false then .one
        else .frame (base + ((row.take k).map fun q => (segsQ q).length).sum + i)
  | _, [], _, _, _, _, _, _, h, _ => by simp at h
  | base, q0 :: row, ms :: mss, 0, q, i, s, .cons hl _, hq, hs => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      have hi : i < (segsQ q0).length := (List.getElem?_eq_some_iff.mp hs).1
      have hi' : i < ((segsQ q0).zip ms).length := by simp [hl, hi]
      have hzs : ((segsQ q0).zip ms)[i]'hi' = ((segsQ q0)[i], ms[i]'(by omega)) := by simp
      have hsi : (segsQ q0)[i] = s := (List.getElem?_eq_some_iff.mp hs).2
      simp only [enterFrames, List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi']
      simp only [Option.map_some, Option.getD_some, hzs, hsi]
      split_ifs
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ms.length by omega)]
      · rfl
      · rfl
  | base, q0 :: row, ms :: mss, k + 1, q, i, s, .cons _ t, hq, hs => by
      simp only [List.getElem?_cons_succ] at hq
      have ih := enterFrames_getD (base + (segsQ q0).length) row mss k q i s t hq hs
      simp only [enterFrames, List.getD_cons_succ, ih, List.take_succ_cons, List.map_cons, List.sum_cons]
      split_ifs
      · rfl
      · rfl
      · congr 1
        omega

end Frames

section Rank

variable (entOf : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (segs : ℕ → List (ℕ × Bool))
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool)

/-- **A node whose entering runs are their frames, or the unit at its read runs, is ranked** when the frames of its
leaving members are entering runs of smaller rank (Lemma 14.34). -/
theorem nodeRank_enterFrames (row : List (ℕ × Bool)) (orig : List (List AccTerm))
    (hent : ∀ q, entOf q = (segsQ q).map fun s => !s.2.2.1)
    (hlen : ∀ q, (segs q.1).length = (segsQ q).length)
    (horig : List.Forall₂ (fun q m => m.length = (segsQ q).length) row orig)
    (hleave : ∀ k q, row[k]? = some q → ∀ i < (segs q.1).length, (entOf q).getD i false = false →
      ∀ j ∈ AccTerm.frames ((orig.getD k []).getD i .one), ∃ k' q' i', row[k']? = some q' ∧
        i' < (segs q'.1).length ∧ j = runIndex segs row k' i' ∧ (entOf q').getD i' false = true ∧ rr q' i' < rr q i) :
    NodeRankAbsR entOf rr segs rd row (enterFrames segsQ rd 0 row orig) := by
  intro k q hq i hi
  have hi' : i < (segsQ q).length := by rw [← hlen]; exact hi
  obtain ⟨s, hs⟩ : ∃ s, (segsQ q)[i]? = some s := ⟨_, List.getElem?_eq_getElem hi'⟩
  have hsi : (segsQ q)[i] = s := (List.getElem?_eq_some_iff.mp hs).2
  have hentq : (entOf q).getD i false = !s.2.2.1 := by
    rw [hent, List.getD_eq_getElem?_getD, List.getElem?_map, hs]
    rfl
  have hget := enterFrames_getD segsQ rd 0 row orig k q i s horig hq hs
  have hrun : runIndex segs row k i = 0 + ((row.take k).map fun q => (segsQ q).length).sum + i := by
    simp only [runIndex, Nat.zero_add]
    congr 2
    exact List.map_congr_left fun q _ => hlen q
  refine ⟨fun he hr => ?_, fun he hr => ?_, fun hl j hj => ?_⟩
  · rw [hentq] at he
    have hs2 : s.2.2.1 = false := by simpa using he
    rw [hget, hs2, hrun, ite_eq_right Bool.false_ne_true, hr, ite_eq_right Bool.false_ne_true]
  · rw [hentq] at he
    have hs2 : s.2.2.1 = false := by simpa using he
    rw [hget, hs2, ite_eq_right Bool.false_ne_true, hr, ite_eq_left rfl]
    rfl
  · rw [hentq] at hl
    have hs2 : s.2.2.1 = true := by simpa using hl
    rw [hget, hs2] at hj
    simp only [ite_true] at hj
    exact hleave k q hq i hi (by rw [hentq, hs2]; rfl) j hj

end Rank

/-! ## The ranks of the nodes of a state -/

section StateRank

variable {K : Type} [Field K] [StarRing K]
  (NT : NodeTables R.signature) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)

/-- The entries of replicated unit members are the unit. -/
theorem getD_replicate_one (row : List (ℕ × Bool)) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (k i : ℕ) :
    ((row.map fun q => List.replicate (segsQ q).length AccTerm.one).getD k []).getD i .one = .one := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases row[k]? with
  | none => simp
  | some q =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_replicate]
      split_ifs <;> rfl

end StateRank

end SymPlGH.Record.Direct
