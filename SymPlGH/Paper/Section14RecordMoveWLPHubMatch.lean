module

public import SymPlGH.Paper.Section14RecordMoveWLPHubMerged

/-!
# The tree of the hub after the move at an unshaded doubled leaf (Lemma 14.11)

Before the move the tree of the hub in the stripped state is a COPY vertex whose first child is the stack on the leaf
of `P_i`, and the cleared tree of the hub in the record is an equality tensor whose first leg is the leg of `P_z`,
crossed by `U` or by no string (`hubSplit`). When they match, the leaf of `P_i` is the corner leaf of `P_z`, the stack
is the crossing by `U`, and after the move the tree of the hub (the decoder of the term first, then the further legs)
matches the record's tree of the hub (the readout leaf of (B2) first, then the further legs): `wlp_hub_match`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The cleaned stack on a leaf is no empty COPY vertex. -/
theorem ostack_leaf_clean_not_empty (k : ℕ) (ps : StripStack) :
    (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k)).clean.isEmptyCopy = false := by
  rw [CTree.clean_ostack_leaf]
  rcases cleanStack ps with _ | ⟨⟨W, a, b⟩, qs⟩ <;> rfl

/-- The shapes of a cleared tree of the hub. -/
theorem hubSplit_shape {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) :
    t = .equality (.cons (hubFirst U cz) th) ∨ (th = .nil ∧ t = hubFirst U cz) :=
  match t, h with
  | .equality (.cons (.crossing k p inv (.corner cz')) th'), h => by
    cases h; exact .inl rfl
  | .equality (.cons (.corner cz') th'), h => by
    cases h; exact .inl rfl
  | .crossing k p inv (.corner cz'), h => by
    cases h; exact .inr ⟨rfl, rfl⟩
  | .corner cz', h => by
    cases h; exact .inr ⟨rfl, rfl⟩

/-- A stack on a leaf or a leaf is merged with no COPY vertex. -/
theorem hubFirst_not_merged_copy {ws : WordProgram} {nm : Naming} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ}
    {CS : CForest} (h : CTree.Merged ((hubFirst U cz).toCTree ws nm) (.copy CS)) : False := by
  cases U with
  | none => exact absurd (merged_leaf_inv (show CTree.Merged (.leaf cz) _ from h)) (by simp)
  | some u =>
    obtain ⟨k, p, inv⟩ := u
    obtain ⟨P, C, e, -, -, -, hne, -, -⟩ := merged_strip_inv (show CTree.Merged
      (.strip (crossWord ws p inv) (names nm k nearSide 0 (crossWord ws p inv).length)
        (names nm k farSide 0 (crossWord ws p inv).length) (.leaf cz)) _ from h)
    rcases P with _ | ⟨⟨W, a, b⟩, P⟩
    · exact hne rfl
    · simp [stackOn] at e

/-- **The hub before and after the move.** -/
theorem wlp_hub_match {Kt : OpenKit} {s : Bool} {ps : StripStack} {Pi : ℕ} {Th : List CTree}
    (hPi : Pi ≠ markOne ∧ Pi ≠ markTwo) {ws ws' : WordProgram} {nm nm' : Naming} {U : Option (ℕ × ℕ × Bool)}
    {cz : ℕ} {th : RForest} {t : RTree} (hs : hubSplit t = some (U, cz, th))
    (hold : CTree.Merged (t.toCTree ws nm)
      (CTree.stripMarks (.copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf Pi) :: Th)))).clean)
    (hth : th.toCForest ws' nm' = th.toCForest ws nm) (Tdec : List CTree) (ro : Option (ℕ × ℕ × ℕ))
    (hdec : (Tdec = [] ∧ ro = none ∧ ∀ t ∈ (th.toCForest ws nm).toList, ¬ CTree.IsCopy t) ∨
      ∃ key k p n, Tdec = [.decoder k n] ∧ ro = some (key, k, p) ∧
        (RTree.readout key k p 0).toCTree ws' nm' = .decoder k n) :
    Pi = cz ∧ StackIsCrossing ws nm ps U ∧
      CTree.Matches Kt s (CTree.stripMarks (.copy (CForest.ofList (Tdec ++ Th))))
        ((hubAfter ro th).toCTree ws' nm') := by
  set A := SymPlGH.Decision.Even.Open.stackOn ps (.leaf Pi)
  set G := CForest.stripMarks (CForest.ofList Th)
  have hA : CTree.stripMarks A = A := stripMarks_stackOn_leaf hPi ps
  have eA : CTree.stripMarks (.copy (CForest.ofList (A :: Th))) = .copy (.cons A G) := by
    show CTree.stripMarks (.copy (.cons A (CForest.ofList Th))) = _
    rw [stripMarks_copy_cons, hA]
  rw [eA] at hold
  have hAc : ¬ CTree.IsCopy A.clean := by
    rw [CTree.clean_ostack_leaf]; exact ostack_leaf_not_copy Pi _
  have hAe := ostack_leaf_clean_not_empty Pi ps
  rcases hubSplit_shape hs with rfl | ⟨rfl, rfl⟩
  · obtain ⟨hne, hA', hMF⟩ := hub_merged_split hAc hAe hold
    rw [CTree.clean_ostack_leaf] at hA'
    obtain ⟨hcz, hst⟩ := hub_first_cross hA'
    refine ⟨hcz, hst.of_clean, ?_⟩
    rcases hdec with ⟨rfl, rfl, hnot⟩ | ⟨key, k, p, n, rfl, rfl, hro⟩
    · refine CTree.Merged.matches Kt s ?_
      show CTree.Merged ((hubAfter none th).toCTree ws' nm') (CTree.stripMarks (.copy (CForest.ofList Th))).clean
      have e : CTree.stripMarks (.copy (CForest.ofList Th)) = .copy G := rfl
      rw [e]
      rw [← hth] at hMF hnot
      exact hub_merged_bare th ws' nm' hne hnot hMF
    · refine CTree.Merged.matches Kt s ?_
      have hthne : th ≠ .nil := by
        rintro rfl
        simp only [RForest.toCForest] at hMF
        exact hne (mergedF_nil_left hMF)
      have e₁ : (hubAfter (some (key, k, p)) th).toCTree ws' nm' =
          .copy (.cons (.decoder k n) (th.toCForest ws nm)) := by
        cases th with
        | nil => exact absurd rfl hthne
        | cons t₀ rest =>
          show CTree.copy (.cons ((RTree.readout key k p 0).toCTree ws' nm') ((RForest.cons t₀ rest).toCForest ws' nm')) = _
          rw [hro, hth]
      have e₂ : CTree.stripMarks (.copy (CForest.ofList ([CTree.decoder k n] ++ Th))) =
          .copy (.cons (.decoder k n) G) := rfl
      rw [e₁, e₂]
      exact hub_merged_readout k n hne hMF
  · -- the hub has no further legs: the record tree is the leg of `P_z`
    rw [CTree.clean_copy, CForest.clean_cons_of_not_empty G hAe] at hold
    have hG : G.clean = .nil := by
      cases hGc : G.clean with
      | nil => rfl
      | cons T rest =>
        rw [hGc] at hold
        exact (hubFirst_not_merged_copy hold).elim
    rw [hG] at hold
    simp only [CForest.collapse] at hold
    rw [CTree.clean_ostack_leaf] at hold
    obtain ⟨hcz, hst⟩ := hub_first_cross hold
    refine ⟨hcz, hst.of_clean, ?_⟩
    refine CTree.Merged.matches Kt s ?_
    rcases hdec with ⟨rfl, rfl, -⟩ | ⟨key, k, p, n, rfl, rfl, hro⟩
    · show CTree.Merged (CTree.copy .nil) (CTree.copy G).clean
      rw [CTree.clean_copy, hG]
      exact .copy _ _ .nil
    · show CTree.Merged ((RTree.readout key k p 0).toCTree ws' nm') (CTree.copy (.cons (.decoder k n) G)).clean
      rw [hro, CTree.clean_copy, CForest.clean_cons_of_not_empty G rfl, hG]
      exact .decoder k n

end SymPlGH.Paper.Section14Record
