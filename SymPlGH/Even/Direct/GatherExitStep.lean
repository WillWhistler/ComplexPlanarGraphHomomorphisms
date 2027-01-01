module

public import SymPlGH.Even.Direct.GatherRuns
public import SymPlGH.Even.Direct.GatherExitFaces

/-!
# The exit of a vacuum on the data of a written drawing

Theorem 14.10 and Lemma 14.23. On the data of a written drawing
during the gather of a white bigon, the exit moves the vacuum `ω` on the wire `r` out through the last strip of the stem
of the black dart `i` (`ReplayTable.exitD`): the stem gets the strip of the wire, the vacuum reads the new wire `r''` on
the face before `i`. The step keeps the written drawing and the value; the moved vacuum is a node the gather writes; the
new strand ribbon and the new wire are the slots `0` and `1` of the step, and its event continues the labelled word of
`r` through the strip onto `r''` (`exitEvents`, `ReplayTable.exitD_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The event of an exit** (Section 14): the continuation of the labelled word of the wire `r` of the vacuum,
`n` letters, through the inserted strip onto the new wire `r''`. -/
def exitEvents (r n r'' : ℕ) : List WiringEvent := contEvents r n [r'']

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The exit of a vacuum on the data** (Section 14): the strip of the wire `r → r''` appended to the stem of
`i` at the corner end, the vacuum `ω` moved to `r''`, which lies on the face before `i`. -/
def exitD (M : LiveMap) (D : ClearData) (i : ℕ) (pre : List StripLink) (y₁ y₂ ω r x r'' : ℕ) : ClearData :=
  { D with
    m := T.exitVac D.m (M.shore i) (legName (M.name i)) (linkEnd (D.root i) pre) y₁ y₂ ω r x r''
    stem := Function.update D.stem i (exitStem pre y₁ y₂ x r r'' (legName (M.name i)))
    old := D.old.erase (.inl ω,[(r,false)]) ++ [(.inl ω,[(r'',false)])]
    rf := fun e => if e = r'' then M.rotBefore i else D.rf e }

/-- **The exit of a vacuum on the data keeps the written drawing** (Section 14): the value,
the face assignment, the slots and the empty word are kept, the new strand ribbon and the new wire being the slots `0`
and `1` of the step `kk`; the moved vacuum is a node the gather writes and the record clauses of a step of the gather
hold, its event continuing the labelled word of the wire `r` onto the new wire, which bears no word of its own; the step
is typed. -/
theorem exitD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : D.stem i = pre ++ [(y₁,y₂,legName (M.name i),false)]) {ω r : ℕ} (hω : ω ∈ T.vacua (!M.shore i))
    (vac : (.inl ω,[(r,false)]) ∈ D.old) (oldR : ∀ a ∈ macroWord D.m r, a.1 ∈ T.oldLetters)
    (basedR : PathChain T.letterPath 1 (macroWord D.m r)) (rStem : ∀ k ∈ M.blackDarts, r ∉ chainYs (D.stem k))
    (rLeaf : ∀ k ∈ M.blackDarts, ∀ f ∈ D.fringe k, r ∉ leafOld f) (rFace : M.SameFace (M.pair i) (D.rf r))
    (ws : WordProgram) (pre' : ∃ more, D.m.1 = ws ++ more) (e₀ b kk : ℕ) (B : ℕ → LabelledWord)
    (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (unbornR'' : B (sweepName b kk 1) = []) :
    let D' := T.exitD M D i pre y₁ y₂ ω r (sweepName b kk 0) (sweepName b kk 1)
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      SlotsBelow b (kk + 1) D'.m ∧ D'.m.1.word e₀ = [] ∧ e₀ < D'.m.1.length ∧ (∃ more, D'.m.1 = ws ++ more) ∧
      D'.m.1 = D.m.1 ∧ macroWord D'.m (sweepName b kk 1) = macroWord D.m r ∧
      T.GatherRecord ws e₀ b kk (kk + 1) B D D' (exitEvents r (macroWord D.m r).length (sweepName b kk 1)) ∧
      (∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m) := by
  intro D'
  set x := sweepName b kk 0 with hx
  set r'' := sweepName b kk 1 with hr''
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have F : StemFaces T M D.m D.old D.stem D.fringe D.rf := hF
  have new : ∀ e ∈ [x,r''], e ∉ D.m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact slots.fresh 0
    · exact slots.fresh 1
  have xr'' : x ≠ r'' := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨hn, wℓ, wprev, wy, rIn⟩ := T.exitVac_layout M D.m D.hostIn D.legs _ D.old D.root D.stem D.fringe W hi pre
    y₁ y₂ hstem vac
  obtain ⟨val, W', keep, names', wx, wr'', prog⟩ := T.exitVac_written M D.m D.hostIn D.legs _ D.old D.root D.stem
    D.fringe W hi pre y₁ y₂ hstem hω vac oldR basedR rStem rLeaf x r'' new xr''
  have F' : D'.Faces T M := T.exitVac_faces M D.m _ D.hostIn D.legs _ D.old D.root D.stem D.fringe D.rf W F hi pre y₁ y₂
    hstem rIn rFace x r'' names' (fun e he => (keep e he).2) wx (new r'' (by simp))
  obtain ⟨opp, based, replay⟩ := T.exitVac_records D.m W.wf (M.shore i) (legName (M.name i)) (linkEnd (D.root i) pre)
    y₁ y₂ ω r x r'' _ hn hω oldR wℓ wprev wy new xr''
  have prog' : D'.m.1 = D.m.1 := prog
  have wr₂ : macroWord D'.m r'' = macroWord D.m r := wr''
  have rIn : r ∈ D.m.2.1.map Prod.fst :=
    W.wf.ports (.inl ω,[(r,false)]) (W.nodes.symm.subset (List.mem_append_right _ vac)) (r,false) (by simp)
  have rr'' : r ≠ r'' := fun e => new r'' (by simp) (e ▸ rIn)
  have record : T.GatherRecord ws e₀ b kk (kk + 1) B D D' (exitEvents r (macroWord D.m r).length r'') := by
    refine ⟨fun e he => ?_, fun u hu => ?_, ⟨[], by rw [prog', List.append_nil], fun _ h => absurd h List.not_mem_nil⟩,
      opp, based, wiringWellFormed_contEvents r _ [r''] (by simpa using rr'') (List.nodup_singleton _),
      fun ev hev iv hiv => ?_, fun ev hev out hout => ?_, fun L rep fresh => ?_⟩
    · rcases names' e he with h | h
      · exact Or.inl ⟨h, (keep e h).2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact Or.inr ⟨kk, 0, le_rfl, by omega, rfl⟩
        · exact Or.inr ⟨kk, 1, le_rfl, by omega, rfl⟩
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl (List.mem_of_mem_erase hu)
      · rw [List.mem_singleton] at hu
        subst hu
        exact Or.inr (GatherNode.vacuum hω fun a ha => by rw [wr₂] at ha; exact oldR a ha)
    · simp only [exitEvents, contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
      subst hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact (slots r rIn).imp_right fun ⟨k, j, hk, e⟩ => ⟨k, j, by omega, e⟩
      · exact Or.inr ⟨kk, 1, by omega, rfl⟩
    · simp only [exitEvents, contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hout
      subst hout
      exact ⟨kk, 1, le_rfl, rfl⟩
    · have hLr : (L r).map Prod.fst = macroWord D.m r := rep r rIn oldR
      have hlen : (L r).length ≤ (macroWord D.m r).length := by rw [← hLr, List.length_map]
      have h0 : L r'' = [] := by rw [fresh kk 1 le_rfl]; exact unbornR''
      obtain ⟨hout, hoff⟩ := replay_contEvents r (macroWord D.m r).length [r''] L hlen (by simpa using rr'')
        (List.nodup_singleton _) (fun w hw => by rw [List.mem_singleton.mp hw]; exact h0)
      have hr'' : replayRecord L (exitEvents r (macroWord D.m r).length r'') r'' = L r := hout r'' (by simp)
      have hoff' : ∀ x, x ≠ r'' → replayRecord L (exitEvents r (macroWord D.m r).length r'') x = L x :=
        fun x hx => hoff x (by simpa using hx)
      refine ⟨replay _ (fun e he hold => ?_) (by rw [hr'']; exact hLr), fun k j hk => ?_⟩
      · rw [hoff' e (fun h => new r'' (by simp) (h ▸ he))]
        exact rep e he hold
      · have hne : sweepName b k j ≠ r'' := fun h => by have := (sweepName_injective b h).1; omega
        rw [hoff' _ hne]
        exact fresh k j (by omega)
  refine ⟨val, W', F', fun e he => ?_, ?_, ?_, ?_, prog', wr₂, record, fun R P =>
    T.typedStep_exitVac R P D.m W.wf (M.shore i) (legName (M.name i)) (linkEnd (D.root i) pre) y₁ y₂ ω r x r'' _ hn hω
      oldR wℓ wprev wy new xr''⟩
  · rcases names' e he with h | h
    · exact (slots e h).imp_right fun ⟨k, j', hk, e'⟩ => ⟨k, j', by omega, e'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr ⟨kk, 0, by omega, rfl⟩
      · exact Or.inr ⟨kk, 1, by omega, rfl⟩
  · rw [prog']; exact empty
  · rw [prog']; exact helen
  · rw [prog']; exact pre'

end ReplayTable

end SymPlGH.Record.Direct
