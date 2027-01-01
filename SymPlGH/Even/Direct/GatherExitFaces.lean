module

public import SymPlGH.Even.Direct.GatherExitWritten
public import SymPlGH.Even.Direct.Typed.TypedSteps
public import SymPlGH.Even.Direct.OppositeSteps
public import SymPlGH.Even.Direct.StepReplay
public import SymPlGH.Even.Direct.Tag3.Tag3ClearRuns

/-!
# The faces and the typing after the exit of a vacuum

Theorem 14.10 and Lemma 14.23. After the exit
of the vacuum through the last strip of the stem of `i`, the new wire `r''` lies on the face before `i`, as the outer
ribbons of the strips of that stem, and the wire `r` on the face after `i`, as their inner ribbons (`exitVac_faces`). The
exit keeps the typing of the route: its two strips are physical coupons of list `1`, and the moved vacuum reads the word of
the vacuum before the step (`typedStep_exitVac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The faces after the exit** (Section 14): the new wire `r''` on the face before `i`; the wire `r` lies on
the face after `i`. -/
theorem exitVac_faces (M : LiveMap) (m m' : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {i : ℕ} (hi : i ∈ M.blackDarts) (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : stem i = pre ++ [(y₁,y₂,legName (M.name i),false)]) {ω r : ℕ}
    (rIn : r ∈ m.2.1.map Prod.fst) (rFace : M.SameFace (M.pair i) (rf r)) (x r'' : ℕ)
    (names' : ∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ [x,r''])
    (kw : ∀ e ∈ m.2.1.map Prod.fst, macroWord m' e = macroWord m e)
    (wx : macroWord m' x = [(T.L.strand (M.shore i),false)]) (r''New : r'' ∉ m.2.1.map Prod.fst) :
    StemFaces T M m' (old.erase (.inl ω,[(r,false)]) ++ [(.inl ω,[(r'',false)])])
      (Function.update stem i (exitStem pre y₁ y₂ x r r'' (legName (M.name i)))) fringe
      (fun e => if e = r'' then M.rotBefore i else rf e) := by
  have col := W.coloured
  set rf' : ℕ → ℕ := fun e => if e = r'' then M.rotBefore i else rf e with hrf'
  have off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e := by
    intro e he
    have e1 : e ≠ r'' := fun h => r''New (h ▸ he)
    simp [hrf', e1]
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have oldIn : ∀ v ∈ old, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp =>
    W.wf.ports v (W.nodes.symm.subset (List.mem_append_right _ hv)) p hp
  obtain ⟨blt, bw⟩ := col.rotBefore_white hi
  refine ⟨fun hc e he hold => ?_, fun v hv p hp p' hp' => ?_, fun k hk f hf => ?_, fun k hk link hl => ?_⟩
  · rcases names' e he with h | h
    · rw [off e h]
      rw [kw e h] at hold
      exact F.darts hc e h hold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · obtain ⟨a, ha, hao⟩ := hold
        rw [wx, List.mem_singleton] at ha
        rw [ha] at hao
        exact absurd hao (T.strand_notOld _)
      · simp only [hrf', ↓reduceIte]
        exact ⟨List.mem_range.mpr blt, bw⟩
  · rcases List.mem_append.mp hv with hv | hv
    · have hv' := List.mem_of_mem_erase hv
      rw [off _ (oldIn v hv' p hp), off _ (oldIn v hv' p' hp')]
      exact F.olds v hv' p hp p' hp'
    · rw [List.mem_singleton] at hv
      subst hv
      simp only [List.mem_singleton] at hp hp'
      rw [hp, hp']
      exact ⟨0, rfl⟩
  · obtain ⟨a, b⟩ := F.leaves k hk f hf
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have linkIn : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := by
      intro l hl
      have h₁ : l.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have h₂ : l.2.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      simp only [leafRibbons, List.mem_cons, List.mem_append]
      exact ⟨Or.inr (Or.inr (Or.inr h₁)), Or.inr (Or.inr (Or.inr h₂))⟩
    refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a, fun l hl => ?_⟩
    rw [off _ (leafIn k hk f hf _ (linkIn l hl).1), off _ (leafIn k hk f hf _ (linkIn l hl).2)]
    exact b l hl
  · have viaOld : ∀ l ∈ stem k, ∃ w ∈ M.darts, M.rot w = k ∧
        M.SameFace (M.pair k) (rf' (if l.2.2.2 then l.2.1 else l.1)) ∧
        M.SameFace w (rf' (if l.2.2.2 then l.1 else l.2.1)) := by
      intro l hl
      obtain ⟨w, wD, rw', a, b⟩ := F.stems k hk l hl
      have h₁ : l.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have h₂ : l.2.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have o₁ := off _ (stem_in k hk _ (List.mem_append_right _ h₁))
      have o₂ := off _ (stem_in k hk _ (List.mem_append_right _ h₂))
      refine ⟨w, wD, rw', ?_, ?_⟩
      · split_ifs with h
        · rw [o₂]; simpa [h] using a
        · rw [o₁]; simpa [h] using a
      · split_ifs with h
        · rw [o₁]; simpa [h] using b
        · rw [o₂]; simpa [h] using b
    by_cases ki : k = i
    · subst ki
      rw [Function.update_self] at hl
      simp only [exitStem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | rfl | rfl
      · exact viaOld link (by rw [hstem]; exact List.mem_append_left _ hl)
      · obtain ⟨w, wD, rw', a, b⟩ := viaOld (y₁,y₂,legName (M.name k),false) (by rw [hstem]; simp)
        exact ⟨w, wD, rw', a, b⟩
      · obtain ⟨lt, rr⟩ := col.rot_rotBefore k ((M.mem_blackDarts k).mp hk).1
        refine ⟨M.rotBefore k, List.mem_range.mpr lt, rr, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [off r rIn]
          exact rFace
        · simp only [Bool.false_eq_true, ↓reduceIte, hrf']
          exact ⟨0, rfl⟩
    · rw [Function.update_of_ne ki] at hl
      exact viaOld link hl

/-- **The exit of a vacuum is a typed step** (Lemma 14.34): the two strips are physical coupons of list `1`, the
moved vacuum is carried from the vacuum before the step with its port word, and the other nodes keep theirs. -/
theorem typedStep_exitVac (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ℓ prev y₁ y₂ ω r x r'' : ℕ) (X : List MacroVertex) (hn : m.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ X))
    (hω : ω ∈ T.vacua (!s)) (oldR : ∀ a ∈ macroWord m r, a.1 ∈ T.oldLetters)
    (wℓ : macroWord m ℓ = [(T.L.strand s,false)]) (wprev : macroWord m prev = [(T.L.strand s,false)])
    (wy : macroWord m y₂ = macroWord m y₁) (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    TypedStep T R m (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') := by
  obtain ⟨-, -, n', keep, -, -, wr'', prog⟩ :=
    T.exitVac_spec m wf s ℓ prev y₁ y₂ ω r x r'' X hn hω oldR wℓ wprev wy new xr''
  refine ⟨⟨[], by rw [prog]; simp⟩, fun v' hv' => ?_⟩
  rcases List.mem_append.mp (n'.subset hv') with hx | hN
  · have hm : v' ∈ m.2.2 := hn.symm.subset (List.mem_append_right _ hx)
    exact Or.inl ⟨v', hm, rfl, portWords_congr v' fun p hp => (keep p.1 (wf.ports v' hm p hp)).2⟩
  · rcases T.mem_exitNew hN with ⟨a, b, c, d, rfl⟩ | rfl
    · exact Or.inr (P.strip _ _ _ _ _ _)
    · have hm : ((.inl ω,[(r,false)]) : MacroVertex) ∈ m.2.2 :=
        hn.symm.subset (List.mem_append_left _ (by simp [exitOld]))
      refine Or.inl ⟨_, hm, rfl, ?_⟩
      simp [portWords, portWord, wr'']

/-- **The exit keeps the record clauses of the ribbons** (Section 14): every ribbon of old letters keeps a port of
each flag, its word based at the source one, and its replayed word, when the label of the new wire `r''` replays the word
of `r`; the new strand ribbon `x` carries a letter that is not old. -/
theorem exitVac_records (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ X)) (hω : ω ∈ T.vacua (!s))
    (oldR : ∀ a ∈ macroWord m r, a.1 ∈ T.oldLetters) (wℓ : macroWord m ℓ = [(T.L.strand s,false)])
    (wprev : macroWord m prev = [(T.L.strand s,false)]) (wy : macroWord m y₂ = macroWord m y₁)
    (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    (OldOpposite T.oldLetters m → OldOpposite T.oldLetters (T.exitVac m s ℓ prev y₁ y₂ ω r x r'')) ∧
      (T.OldBased m → T.OldBased (T.exitVac m s ℓ prev y₁ y₂ ω r x r'')) ∧
      ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters m L → (L r'').map Prod.fst = macroWord m r →
        ReplaysOn T.oldLetters (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') L := by
  obtain ⟨-, -, -, keep, names, wx, wr'', -⟩ :=
    T.exitVac_spec m wf s ℓ prev y₁ y₂ ω r x r'' X hn hω oldR wℓ wprev wy new xr''
  have sub : (T.exitOld s ℓ prev y₁ y₂ ω r).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have rIn : r ∈ m.2.1.map Prod.fst :=
    wf.ports (.inl ω,[(r,false)]) (hn.symm.subset (List.mem_append_left _ (by simp [exitOld]))) (r,false) (by simp)
  have xNotOld : ∃ a ∈ macroWord (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') x, a.1 ∉ T.oldLetters :=
    ⟨_, by rw [wx]; exact List.mem_singleton_self _, T.strand_notOld s⟩
  refine ⟨fun opp => ?_, fun based e he hold => ?_, fun L rep hL e he hold => ?_⟩
  · refine opp.replaceRegion _ _ [] _ sub (fun q hq _ _ => ?_) (fun e he => ?_)
    · simp only [exitOld, exitNew, stripNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr xNotOld
      · left
        simp [exitNew, stripNode]
  · rcases names e he with h | h
    · have hw := (keep e h).2
      rw [hw] at hold ⊢
      exact based e h hold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · obtain ⟨a, ha, hna⟩ := xNotOld
        exact absurd (hold a ha) hna
      · rw [wr''] at hold ⊢
        exact based r rIn hold
  · rcases names e he with h | h
    · have hw := (keep e h).2
      rw [hw] at hold ⊢
      exact rep e h hold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · obtain ⟨a, ha, hna⟩ := xNotOld
        exact absurd (hold a ha) hna
      · rw [wr'']
        exact hL

end ReplayTable

end SymPlGH.Record.Direct
