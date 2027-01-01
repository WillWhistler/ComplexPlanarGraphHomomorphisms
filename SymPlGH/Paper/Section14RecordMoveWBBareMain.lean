module

public import SymPlGH.Paper.Section14RecordMoveWBBareMerged

/-!
# The clearing of a record tree matches the normal form of the state's tree (Theorem 14.10, clearing)

`RTree.bareM_spec`: for a tree of a record with the structure of a tree `T` of the state (`CTree.Merged`), below a
stack whose string is the node `acc`, every chain of the cleared record tree matches the chain of the normal form of
`T` below the stack, and every chain obtained from it by replacing its outer strips (`RobustMatch`); the program only
grows, backwards, and the fresh keys only increase.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem forall₂_robust_transfer {Kt : OpenKit} {s : Bool} {ws : WordProgram} {nm : Naming} {b n : ℕ} {w : Word}
    {rs : List RTree} {ch₀ : List CTree} (h : List.Forall₂ (RobustMatch Kt s ws nm b n w) rs ch₀) :
    ∀ {ch : List CTree}, List.Forall₂ (SimilarAt n w) ch ch₀ → List.Forall₂ (RobustMatch Kt s ws nm b n w) rs ch := by
  induction h with
  | nil => intro ch hs; cases hs; exact .nil
  | cons h₁ _ ih =>
    intro ch hs
    cases hs with
    | cons s₁ s₂ => exact .cons (fun c' hc' => h₁ c' (s₁.symm.trans hc')) (ih s₂)

theorem RTree.bare_crossing (acc : Option ℕ) (key p : ℕ) (inv : Bool) (c : RTree) (st : BState) :
    RTree.bare acc (.crossing key p inv c) st =
      RTree.bare (some (pushNode st.1 acc p inv).1) c ((pushNode st.1 acc p inv).2, st.2) := by
  cases acc <;> rfl

theorem RTree.bare_equality_cons (acc : Option ℕ) (t : RTree) (rest : RForest) (st : BState) :
    RTree.bare acc (.equality (.cons t rest)) st = RForest.bare acc (.cons t rest) st := by
  cases acc <;> rfl

theorem forall₂_robust_extend {Kt : OpenKit} {s : Bool} {ws : WordProgram} {nm : Naming} {b n m : ℕ} {w w' : Word}
    (hnm : n ≤ m) : ∀ {rs : List RTree} {ch : List CTree}, List.Forall₂ (RobustMatch Kt s ws nm b m w') rs ch →
      (∀ c ∈ ch, SimilarAt m w' c c) → List.Forall₂ (RobustMatch Kt s ws nm b n w) rs ch
  | [], [], .nil, _ => .nil
  | _ :: _, c :: _, .cons h₁ h₂, hsh =>
    .cons (fun c' hc' => h₁ c' (similarAt_extend hc' (hsh c List.mem_cons_self) hnm))
      (forall₂_robust_extend hnm h₂ fun c'' hc'' => hsh c'' (List.mem_cons_of_mem _ hc''))

mutual
/-- **The cleared tree of a record matches the normal form of the state's tree**, chain by chain. -/
theorem RTree.bareM_spec (Kt : OpenKit) (s : Bool) (nm : Naming) (b : ℕ) :
    ∀ (t : RTree) (acc : Option ℕ) (st : BState) (ps : StripStack) (T : CTree) (chains : List CTree)
      (cups : List (Word × List ℕ × List ℕ)),
      Backward st.1 → t.NodesBelow st.1.length → t.ReadoutsFit st.1 → (∀ κ ∈ t.keys, κ < b) → b ≤ st.2 →
      AccOK st.1 acc ps → SidesOK ps → CTree.Merged (t.toCTree st.1 nm) T → Pushes ps T chains cups →
      List.Forall₂ (RobustMatch Kt s (t.bare acc st).2.1 nm b ps.length (stackWord ps)) (t.bare acc st).1 chains ∧
        Backward (t.bare acc st).2.1 ∧ (∃ more, (t.bare acc st).2.1 = st.1 ++ more) ∧ st.2 ≤ (t.bare acc st).2.2
  | .equality .nil, none, st, ps, T, chains, cups, hB, _, _, _, _, ha, _, hm, hp => by
    cases ha
    have hT := merged_nil_inv hm
    subst hT
    cases hp
    simp only [RTree.bare]
    refine ⟨.cons (fun c' hc' => ?_) .nil, hB, ⟨[], by simp⟩, le_refl _⟩
    rw [similarAt_zero hc']
    have hm' : CTree.Merged ((RTree.equality .nil).toCTree st.1 nm) (Decision.Even.Open.stackOn [] (.copy .nil)) :=
      .copy _ _ .nil
    exact ⟨nm, fun _ _ => rfl, trivial, hm'.agrees Kt s, hm'⟩
  | .equality .nil, some P, st, ps, T, chains, cups, hB, _, _, _, hb, ha, hs, hm, hp => by
    obtain ⟨hne, hP, hw⟩ := ha
    have hT := merged_nil_inv hm
    subst hT
    cases hp
    simp only [RTree.bare]
    refine ⟨.cons ?_ .nil, hB, ⟨[], by simp⟩, Nat.le_succ _⟩
    rw [libStackOn_eq]
    exact match_crossing Kt s st.1 nm b st.2 P (.equality .nil) ps hne hP hw hb (by simp [RTree.keys, RForest.keys])
      trivial (.copy .nil) (.copy _ _ .nil)
  | .equality (.cons t rest), acc, st, ps, T, chains, cups, hB, hn, hf, hk, hb, ha, hs, hm, hp => by
    obtain ⟨CS, rfl, hmF⟩ := merged_copy_inv hm
    obtain ⟨CS₀, ch₀, cu₀, hmP, hp₀, hsim⟩ := mergedF_flatten hmF hs hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := RForest.bareM_spec Kt s nm b (.cons t rest) acc st ps CS₀ ch₀ cu₀ (by simp) hB hn hf
      (by simpa [RTree.keys] using hk) hb ha hs hmP hp₀
    rw [RTree.bare_equality_cons]
    exact ⟨forall₂_robust_transfer h₁ hsim, h₂, h₃, h₄⟩
  | .crossing key p inv c, acc, st, ps, T, chains, cups, hB, hn, hf, hk, hb, ha, hs, hm, hp => by
    obtain ⟨P, C, rfl, hW, hA, hBs, hPne, hPs, hmc⟩ := merged_strip_inv hm
    have hp' := pushes_stackOn_inv P hp
    have hacc : ∀ Q, acc = some Q → Q < st.1.length := by
      intro Q hQ
      subst hQ
      exact ha.2.1
    obtain ⟨⟨m, hmore⟩, hB', hP', hw', -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hkc : ∀ κ ∈ c.keys, κ < b := fun κ hκ => hk κ (by simp [RTree.keys, hκ])
    have hnc : c.NodesBelow (pushNode st.1 acc p inv).2.length :=
      RTree.nodesBelow_mono (by rw [hmore]; simp) c hn.2
    have hfc : c.ReadoutsFit (pushNode st.1 acc p inv).2 := by
      rw [hmore]; exact RTree.readoutsFit_append st.1 m hB c hn.2 hf
    have hc' : c.toCTree (pushNode st.1 acc p inv).2 nm = c.toCTree st.1 nm := by
      rw [hmore]; exact RTree.toCTree_append st.1 m hB nm nm c hn.2 fun _ _ _ _ => rfl
    have hsP : SidesOK (ps ++ P) := sidesOK_append hs hPs
    have haP : AccOK (pushNode st.1 acc p inv).2 (some (pushNode st.1 acc p inv).1) (ps ++ P) :=
      ⟨by simp [hPne], hP', by rw [hw', stackWord_append', ← hW, accWord_of_accOK ha]⟩
    obtain ⟨i₁, i₂, ⟨m', hm'⟩, i₄⟩ := RTree.bareM_spec Kt s nm b c (some (pushNode st.1 acc p inv).1)
      ((pushNode st.1 acc p inv).2, st.2) (ps ++ P) C chains cups hB' hnc hfc hkc hb haP hsP (by rw [hc']; exact hmc)
      hp'
    rw [RTree.bare_crossing]
    refine ⟨?_, i₂, ⟨m ++ m', ?_⟩, i₄⟩
    · exact forall₂_robust_extend (by simp) i₁ (pushes_shape hp' hsP)
    · rw [hm', hmore, List.append_assoc]
  | .readout key k z d, none, st, ps, T, chains, cups, hB, hn, _, _, _, ha, _, hm, hp => by
    cases ha
    obtain ⟨qs, hq⟩ := readoutC_eq_stackOn nm key k (peel st.1 z d).1 0 (st.1.word z).length
    have hm' := hm
    simp only [RTree.toCTree, hq] at hm'
    obtain ⟨qsT, rfl⟩ := merged_stack_decoder_inv qs hm'
    obtain ⟨rfl, rfl⟩ := pushes_stackOn_decoder qsT [] hp
    simp only [RTree.bare]
    refine ⟨.cons (fun c' hc' => ?_) .nil, hB, ⟨[], by simp⟩, le_refl _⟩
    rw [similarAt_zero hc']
    simp only [List.nil_append]
    exact ⟨nm, fun _ _ => rfl, hn, hm.agrees Kt s, hm⟩
  | .readout key k z d, some P, st, ps, T, chains, cups, hB, hn, hf, hk, hb, ha, hs, hm, hp => by
    obtain ⟨hne, hP, hw⟩ := ha
    have hz : z < st.1.length := hn
    have hkey : key < b := hk key (by simp [RTree.keys])
    obtain ⟨qs, hq⟩ := readoutC_eq_stackOn nm key k (peel st.1 z d).1 0 (st.1.word z).length
    have hm' := hm
    simp only [RTree.toCTree, hq] at hm'
    obtain ⟨qsT, rfl⟩ := merged_stack_decoder_inv qs hm'
    obtain ⟨rfl, rfl⟩ := pushes_stackOn_decoder qsT ps hp
    simp only [RTree.bare]
    refine ⟨.cons (fun c' hc' => ?_) .nil, backward_absorbNodes hB hP hz false, ⟨_, rfl⟩, Nat.le_succ _⟩
    rw [stackOn_append] at hc'
    obtain ⟨Q', rfl, hl', hw', hs'⟩ := similarAt_split hc' rfl
    have hne' : Q' ≠ [] := by
      rintro rfl
      exact hne (List.length_eq_zero_iff.mp (by simp at hl'; omega))
    have habs := absorb_toCTree st.1 hB (sideNaming nm st.2 (stackA Q') (stackB Q')) st.2 st.2 key k P z d false
      hP hz hf
    have hside := toCTree_sideNaming st.1 nm st.2 P Q' hs' (hw.trans hw'.symm) (.readout key k z d) fun κ hκ => by
      simp only [RTree.keys, List.mem_singleton] at hκ
      omega
    have hmerged : CTree.Merged ((RTree.readout st.2 k (st.1.length + 2) (d + 1)).toCTree
        (st.1 ++ absorbNodes st.1 P z false) (absorbNaming (sideNaming nm st.2 (stackA Q') (stackB Q')) st.2 st.2 key
          (crossWord st.1 P false).length (st.1.word z).length)) (stackOn Q' (stackOn qsT (.decoder k
          (names nm key readSide (0 + ((peel st.1 z d).1.map List.length).sum)
            ((st.1.word z).length - 2 * ((peel st.1 z d).1.map List.length).sum))))) := by
      rw [habs, hside]
      exact .strip Q' _ _ hne' hs' hm
    refine ⟨absorbNaming (sideNaming nm st.2 (stackA Q') (stackB Q')) st.2 st.2 key (crossWord st.1 P false).length
      (st.1.word z).length, fun κ hκ => ?_, ?_, hmerged.agrees Kt s, hmerged⟩
    · have hne'' : κ ≠ st.2 := by
        rcases hκ with hκ | hκ
        · simpa [RTree.keys] using hκ
        · omega
      funext sd i
      simp [absorbNaming, sideNaming, hne'']
    · simp [RTree.NodesBelow, absorbNodes]
  | .corner c, none, st, ps, T, chains, cups, hB, _, _, _, _, ha, _, hm, hp => by
    cases ha
    have hT := merged_leaf_inv hm
    subst hT
    cases hp
    simp only [RTree.bare]
    refine ⟨.cons (fun c' hc' => ?_) .nil, hB, ⟨[], by simp⟩, le_refl _⟩
    rw [similarAt_zero hc']
    have hm' : CTree.Merged ((RTree.corner c).toCTree st.1 nm) (Decision.Even.Open.stackOn [] (.leaf c)) := .leaf c
    exact ⟨nm, fun _ _ => rfl, trivial, hm'.agrees Kt s, hm'⟩
  | .corner c, some P, st, ps, T, chains, cups, hB, _, _, _, hb, ha, hs, hm, hp => by
    obtain ⟨hne, hP, hw⟩ := ha
    have hT := merged_leaf_inv hm
    subst hT
    cases hp
    simp only [RTree.bare]
    refine ⟨.cons ?_ .nil, hB, ⟨[], by simp⟩, Nat.le_succ _⟩
    rw [libStackOn_eq]
    exact match_crossing Kt s st.1 nm b st.2 P (.corner c) ps hne hP hw hb (by simp [RTree.keys]) trivial (.leaf c)
      (.leaf c)

/-- **The cleared forest of a record matches the normal form of the state's COPY vertex**, chain by chain. -/
theorem RForest.bareM_spec (Kt : OpenKit) (s : Bool) (nm : Naming) (b : ℕ) :
    ∀ (rs : RForest) (acc : Option ℕ) (st : BState) (ps : StripStack) (CS : CForest) (chains : List CTree)
      (cups : List (Word × List ℕ × List ℕ)), rs ≠ .nil →
      Backward st.1 → rs.NodesBelow st.1.length → RTree.ReadoutsFit st.1 (.equality rs) → (∀ κ ∈ rs.keys, κ < b) →
      b ≤ st.2 → AccOK st.1 acc ps → SidesOK ps → MergedP (rs.toCForest st.1 nm) CS → Pushes ps (.copy CS) chains cups →
      List.Forall₂ (RobustMatch Kt s (rs.bare acc st).2.1 nm b ps.length (stackWord ps)) (rs.bare acc st).1 chains ∧
        Backward (rs.bare acc st).2.1 ∧ (∃ more, (rs.bare acc st).2.1 = st.1 ++ more) ∧ st.2 ≤ (rs.bare acc st).2.2
  | .nil, _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | .cons t .nil, acc, st, ps, CS, chains, cups, _, hB, hn, hf, hk, hb, ha, hs, hmP, hp => by
    obtain ⟨T, TS, rfl, hT, hTS⟩ := mergedP_cons_inv hmP
    have hTS' : TS = .nil := by
      cases TS with
      | nil => rfl
      | cons _ _ => simp [MergedP, RForest.toCForest, CForest.toList] at hTS
    subst hTS'
    cases hp with
    | one _ _ _ _ h' =>
      have := RTree.bareM_spec Kt s nm b t acc st ps T chains cups hB hn.1 hf.1
        (fun κ hκ => hk κ (by simp [RForest.keys, hκ])) hb ha hs hT h'
      rw [RForest.bare_cons]
      simpa [RForest.bare] using this
  | .cons t (.cons t₂ rest), acc, st, ps, CS, chains, cups, _, hB, hn, hf, hk, hb, ha, hs, hmP, hp => by
    obtain ⟨T, TS, rfl, hT, hTS⟩ := mergedP_cons_inv hmP
    obtain ⟨T₂, TS₂, rfl, hT₂, hTS₂⟩ := mergedP_cons_inv hTS
    cases hp with
    | cons _ _ _ _ block chains₁ chains₂ cups₁ cups₂ hbl h₁ h₂ =>
      have hl : ps.length = block.length := hbl.length_eq
      have hkt : ∀ κ ∈ t.keys, κ < b := fun κ hκ => hk κ (by simp [RForest.keys, hκ])
      have hkr : ∀ κ ∈ (RForest.cons t₂ rest).keys, κ < b := fun κ hκ => hk κ (by
        simp only [RForest.keys, List.mem_append] at hκ ⊢; exact .inr hκ)
      obtain ⟨A₁, A₂, ⟨m₁, A₃⟩, A₄⟩ := RTree.bareM_spec Kt s nm b t acc st (stackLeft ps block) T chains₁ cups₁ hB
        hn.1 hf.1 hkt hb (accOK_left hl ha) (sidesOK_left hbl hs) hT h₁
      rw [length_stackLeft _ _ hl, stackWord_left _ _ hl] at A₁
      have hn' : (RForest.cons t₂ rest).NodesBelow (t.bare acc st).2.1.length :=
        RForest.nodesBelow_mono (by rw [A₃]; simp) _ hn.2
      have hf' : RTree.ReadoutsFit (t.bare acc st).2.1 (.equality (.cons t₂ rest)) := by
        rw [A₃]; exact RForest.readoutsFit_append st.1 m₁ hB _ hn.2 hf.2
      have ha' : AccOK (t.bare acc st).2.1 acc (stackRight ps block) := by
        rw [A₃]; exact accOK_append (accOK_right hl ha) m₁
      have hmP' : MergedP ((RForest.cons t₂ rest).toCForest (t.bare acc st).2.1 nm) (.cons T₂ TS₂) := by
        rw [A₃, RForest.toCForest_append st.1 m₁ hB nm nm _ hn.2 fun _ _ _ _ => rfl]
        exact .cons hT₂ hTS₂
      obtain ⟨B₁, B₂, ⟨m₂, B₃⟩, B₄⟩ := RForest.bareM_spec Kt s nm b (.cons t₂ rest) acc (t.bare acc st).2
        (stackRight ps block) (.cons T₂ TS₂) chains₂ cups₂ (by simp) A₂ hn' hf' hkr (by omega) ha'
        (sidesOK_right hbl hs) hmP' h₂
      rw [length_stackRight _ _ hl, stackWord_right _ _ hl] at B₁
      refine ⟨?_, ?_, ⟨m₁ ++ m₂, ?_⟩, ?_⟩
      · rw [RForest.bare_cons]
        dsimp only
        rw [B₃]
        exact forall₂_append' (A₁.imp fun _ _ h => RobustMatch.append A₂ h m₂) (by rw [← B₃]; exact B₁)
      · rw [RForest.bare_cons]; exact B₂
      · rw [RForest.bare_cons]; dsimp only; rw [B₃, A₃, List.append_assoc]
      · rw [RForest.bare_cons]; dsimp only; omega
end

end SymPlGH.Paper.Section14Record
