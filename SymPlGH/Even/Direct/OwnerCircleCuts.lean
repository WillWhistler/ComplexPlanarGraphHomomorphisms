module

public import SymPlGH.Even.Direct.TerminalCuts
public import SymPlGH.Even.Direct.TerminalPassages

/-!
# The two ends of the cut of a circle

Lemmas 14.34 and 14.36 (the circle returns to its cut).

A circle inside an owner recipe is cut at its first read cap letter, the only cut on its strand when the strand meets no
rail letter. The walk from one end of the cut letter, leaving through its partner across a join, visits every end at
most once and stays among the ends of the letters of the recipe; so it stops, at an end without a partner of the kind
it leaves through. Every letter of the circle has partners across joins at both ends, and the only cut letter on the
strand is the cut itself; so the walk stops at the other end of the cut letter, and the two ends of the cut lie on one
cut strand (`Expr.cutLinked_circleCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The states of a walk along the cut strands lie on the cut strand of its first end.** -/
theorem cutLinked_of_pairSeq {Cut : ℕ × ℕ → Prop} {r : SymPlGH.Record.Direct.Expr} {s : ((ℕ × ℕ) × Bool) × Bool} :
    ∀ (k : ℕ) {t : ((ℕ × ℕ) × Bool) × Bool}, pairSeq (cutPartner ws listOne tsrc Cut r) k s = some t →
      CutLinked ws listOne tsrc Cut r s.1 t.1
  | 0, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      subst h
      exact Relation.EqvGen.refl _
  | k + 1, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred _ h
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      exact Relation.EqvGen.trans _ _ _ (cutLinked_of_pairSeq k ht') (Relation.EqvGen.rel _ _ ⟨t'.2, hy⟩)

/-- **The states of a walk along the cut strands are ends of letters of the recipe** when its first end is. -/
theorem pairSeq_mem_positions {Cut : ℕ × ℕ → Prop} {r : SymPlGH.Record.Direct.Expr}
    {s : ((ℕ × ℕ) × Bool) × Bool} (hs : s.1.1 ∈ positions ws r) :
    ∀ (k : ℕ) {t : ((ℕ × ℕ) × Bool) × Bool}, pairSeq (cutPartner ws listOne tsrc Cut r) k s = some t →
      t.1.1 ∈ positions ws r
  | 0, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      subst h
      exact hs
  | k + 1, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred _ h
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      have ih := pairSeq_mem_positions hs k ht'
      cases hu : t'.2
      · rw [hu] at hy
        simp only [cutPartner, Bool.false_eq_true, ↓reduceIte] at hy
        exact (joinPartner_mem ws listOne tsrc r hy).2
      · rw [hu] at hy
        simp only [cutPartner, ↓reduceIte] at hy
        split_ifs at hy
        simp only [Option.some.injEq] at hy
        rw [← hy]
        exact ih

/-- **Both ends of the cut of a circle lie on one cut strand** (Section 12) of an owner recipe reading each
address once, whose tables continue their letters once, when the strand of the cut meets no rail letter: the walk from
one end of the cut stops at the other. -/
theorem cutLinked_circleCut {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r) {x : ℕ × ℕ}
    (hx : x ∈ circleCutsOf ws listOne tsrc rail r)
    (hrail : ∀ y, Linked ws listOne tsrc r x y → rail (letterOf ws y) = false) (b : Bool) :
    CutLinked ws listOne tsrc (ownerCut ws listOne tsrc rail r) r (x, b) (x, !b) := by
  classical
  set Cut := ownerCut ws listOne tsrc rail r with hCut
  obtain ⟨hxc, hin, -⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hx
  obtain ⟨hxa, hxl, -⟩ := (mem_capLetters ws rail).mp hxc
  have hcx : Cut x := ⟨hxa, Or.inl hx⟩
  have hxp : x ∈ positions ws r :=
    List.mem_flatMap.mpr ⟨x.1, capAddrs_sub r x.1 hxa, (mem_posWord ws).mpr ⟨rfl, hxl⟩⟩
  have hinv := cutPartner_inv (ws := ws) (listOne := listOne) (tsrc := tsrc) (Cut := Cut) hnd hT
  have hfix := cutPartner_ne_self ws listOne tsrc (Cut := Cut) hnd hC
  set s : ((ℕ × ℕ) × Bool) × Bool := ((x, b), false) with hsdef
  have hstart : cutPartner ws listOne tsrc Cut r (!s.2) s.1 = none := by
    simp [hsdef, cutPartner, hcx]
  -- the walk stays in a finite set of states, so it stops
  set F : Finset (((ℕ × ℕ) × Bool) × Bool) := ((positions ws r).toFinset ×ˢ Finset.univ) ×ˢ Finset.univ with hF
  have hmemF : ∀ j t, pairSeq (cutPartner ws listOne tsrc Cut r) j s = some t → t ∈ F := by
    intro j t ht
    have := pairSeq_mem_positions ws listOne tsrc (s := s) hxp j ht
    simp only [hF, Finset.mem_product, List.mem_toFinset, Finset.mem_univ, and_true]
    exact this
  have hend : ∃ k, pairSeq (cutPartner ws listOne tsrc Cut r) (k + 1) s = none := by
    refine ⟨F.card, ?_⟩
    cases h : pairSeq (cutPartner ws listOne tsrc Cut r) (F.card + 1) s with
    | none => rfl
    | some t =>
        have := pairSeq_lt_card hinv hstart F hmemF h
        omega
  obtain ⟨K, hKnone, hKmin⟩ : ∃ K, pairSeq (cutPartner ws listOne tsrc Cut r) (K + 1) s = none ∧
      ∀ j < K, pairSeq (cutPartner ws listOne tsrc Cut r) (j + 1) s ≠ none :=
    ⟨Nat.find hend, Nat.find_spec hend, fun j hj => Nat.find_min hend hj⟩
  obtain ⟨t, htK⟩ : ∃ t, pairSeq (cutPartner ws listOne tsrc Cut r) K s = some t := by
    cases K with
    | zero => exact ⟨s, rfl⟩
    | succ K' =>
        cases h : pairSeq (cutPartner ws listOne tsrc Cut r) (K' + 1) s with
        | none => exact absurd h (hKmin K' (by omega))
        | some t => exact ⟨t, rfl⟩
  have hstep : pairStep (cutPartner ws listOne tsrc Cut r) t = none := by
    rw [pairSeq_succ', htK] at hKnone
    exact hKnone
  have hlinkT := cutLinked_of_pairSeq ws listOne tsrc K htK
  have hlinkX : Linked ws listOne tsrc r x t.1.1 := linked_of_cutLinked hlinkT
  -- the last end has no partner of the kind it leaves through: it is an end of the cut letter
  have hP : cutPartner ws listOne tsrc Cut r t.2 t.1 = none := by
    simpa [pairStep] using hstep
  have hx1 : t.1.1 = x := by
    cases hu : t.2
    · rw [hu] at hP
      simp only [cutPartner, Bool.false_eq_true, ↓reduceIte] at hP
      exact absurd hP (hin t.1.1 hlinkX t.1.2)
    · rw [hu] at hP
      simp only [cutPartner, ↓reduceIte] at hP
      split_ifs at hP with hcut
      obtain ⟨-, hcut⟩ := hcut
      rcases hcut with hcut | hcut
      · exact (eq_of_circleCuts_linked ws listOne tsrc rail hx hcut hlinkX).symm
      · rw [hrail _ hlinkX] at hcut
        exact absurd hcut (by simp)
  -- and not the end the walk left from
  have hne : t.1 ≠ (x, b) := by
    intro heq
    have hK0 := pairSeq_elem_unique hinv hfix hstart K (i := 0) (e := (x, b)) (w := false) (w' := t.2) rfl
      (by rw [Nat.zero_add, htK, ← heq])
    rw [hK0] at htK
    simp only [pairSeq, Option.some.injEq] at htK
    subst htK
    simp only [hsdef, pairStep, cutPartner, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hstep
    exact hin x (Relation.EqvGen.refl _) b hstep
  have ht1 : t.1 = (x, !b) := by
    obtain ⟨⟨y, c⟩, u⟩ := t
    simp only at hx1 hne ⊢
    subst hx1
    cases b <;> cases c <;> simp_all
  rw [← ht1]
  exact hlinkT

end Expr

end SymPlGH.Record.Direct
