module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearRuns
public import SymPlGH.Even.Direct.Bigon.BigonOldShape
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.White.WhiteBigonChordPrepared
public import SymPlGH.Even.Direct.Replay.ReplayAgree
public import SymPlGH.Even.Direct.FreshReplay

/-!
# The record clauses of a run of steps of the gather

Theorem 14.10 and Lemma 14.23. The gather of a
white bigon fuses old nodes, unglues a vacuum onto a born wire and moves it out through a strip, so a run of its steps
(`GatherRecord`) keeps the clauses of a run of the clearing (`StepsRecord`) with two changes. The old nodes after the run
are the old nodes before it or nodes the gather writes (`GatherNode`: a node of the record, natural or a vacuum when it
is a coupon, in the owner form when it is an owner, its ports reading old letters); a node it writes and later steps
keep stays one (`GatherNode.keep`), and so do the grouping junctions of a bundling (`GatherNode.junction`). And the
replay starts from labelled words that are those of the born wires `B` on the slots of the run and after: a born wire
carries the current of its vacuum, written by no event. A run of the clearing is a run of the gather when no wire is
born on its slots (`GatherRecord.ofSteps`); runs compose (`GatherRecord.trans`). A step that keeps the physical
material and the words of its ribbons keeps the written drawing (`WrittenData.oldStep`); the internal ribbons of a disk
of old nodes are ribbons of no physical node (`WrittenData.internal_apart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A node the gather writes**: a node of the record, natural or a vacuum when it is a coupon, in the owner form when
it is an owner, its ports reading old letters. -/
def GatherNode (m : Macro) (v : MacroVertex) : Prop :=
  T.RecordNode m v ∧ ((∃ l, v.1 = .inl l) → T.NaturalNode m v ∨ T.VacuumNode v) ∧
    (∀ recipe, v.1 = .inr recipe → T.OwnerForm m.1 recipe) ∧ ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters

variable {T}

/-- A node the gather writes stays one when the program is extended and its ports keep their words. -/
theorem GatherNode.keep {m m' : Macro} {v : MacroVertex} (h : T.GatherNode m v)
    (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more)
    (within : ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (pw : ∀ p ∈ v.2, macroWord m' p.1 = macroWord m p.1) : T.GatherNode m' v := by
  obtain ⟨rec, nat, own, ports⟩ := h
  obtain ⟨more, hm⟩ := ext
  have pwf : v.2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m)) :=
    List.flatMap_congr fun p hp => by simp only [portWord, pw p hp]
  refine ⟨T.recordNode_of_extends ⟨more, hm⟩ within rec, fun hl => ?_, fun recipe hr => ?_, fun p hp a ha => ?_⟩
  · obtain ⟨l, el⟩ := hl
    exact (nat ⟨l, el⟩).imp (T.naturalNode_of_portWords el pwf) id
  · rw [hm]; exact ownerForm_append T _ _ recipe (within recipe hr) (own recipe hr)
  · rw [pw p hp] at ha; exact ports p hp a ha

/-- **A grouping junction on old words is a node the gather writes.** -/
theorem GatherNode.junction {e₀ : ℕ} {m : Macro} {v : MacroVertex} (h : T.OldJunction e₀ m v)
    (empty : m.1.word e₀ = []) (ports : ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    T.GatherNode m v := by
  obtain ⟨w, hrec, -, wold⟩ := h
  refine ⟨Or.inr ⟨junctionRecipe e₀ w, hrec, (by simp [junctionRecipe, Expr.labels]), fun w' hw' a ha => Or.inl ?_⟩,
    (fun ⟨l, el⟩ => by rw [hrec] at el; cases el), fun recipe hr => ?_, ports⟩
  · simp [junctionRecipe, Expr.addresses] at hw'
    rcases hw' with rfl | rfl
    · rw [empty] at ha; exact absurd ha List.not_mem_nil
    · exact wold a ha
  · rw [hrec] at hr
    cases hr
    exact (T.junctionRecipe_normalForm m.1 _ _ empty wold).ownerForm

/-- **A vacuum on its wire is a node the gather writes.** -/
theorem GatherNode.vacuum {m : Macro} {s : Bool} {ω r : ℕ} (hω : ω ∈ T.vacua s)
    (old : ∀ a ∈ macroWord m r, a.1 ∈ T.oldLetters) : T.GatherNode m (.inl ω,[(r,false)]) := by
  refine ⟨Or.inl ⟨ω, T.vacuaOld s ω hω, rfl⟩, fun _ => Or.inr ⟨s, ω, hω, rfl⟩, (fun recipe hr => by cases hr),
    fun p hp a ha => ?_⟩
  rw [List.mem_singleton] at hp
  subst hp
  exact old a ha

/-- **The record clauses of a run of steps of the gather** from the step `k₁` to the step `k₂`, with events `E` and the
labelled words `B` of the born wires, over the word program `ws` of the state before the move and the empty word `e₀`.
-/
structure GatherRecord (ws : WordProgram) (e₀ b k₁ k₂ : ℕ) (B : ℕ → LabelledWord) (D D' : ClearData)
    (E : List WiringEvent) : Prop where
  kept : ∀ e ∈ D'.m.2.1.map Prod.fst, (e ∈ D.m.2.1.map Prod.fst ∧ macroWord D'.m e = macroWord D.m e) ∨
    ∃ k j, k₁ ≤ k ∧ k < k₂ ∧ e = sweepName b k j
  olds : ∀ v ∈ D'.old, v ∈ D.old ∨ T.GatherNode D'.m v
  prog : ∃ more : WordProgram, D'.m.1 = D.m.1 ++ more ∧ ∀ n ∈ more, NodeLetters ws T.LetterOK n
  opposite : OldOpposite T.oldLetters D.m → OldOpposite T.oldLetters D'.m
  based : T.OldBased D.m → T.OldBased D'.m
  wf : WiringWellFormed E
  names : NamesBefore b k₂ E
  outputs : OutputsFrom b k₁ E
  replay : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters D.m L →
    (∀ k j, k₁ ≤ k → L (sweepName b k j) = B (sweepName b k j)) →
    ReplaysOn T.oldLetters D'.m (replayRecord L E) ∧
      ∀ k j, k₂ ≤ k → replayRecord L E (sweepName b k j) = B (sweepName b k j)

/-- The empty run. -/
theorem GatherRecord.refl (ws : WordProgram) (e₀ b k : ℕ) (B : ℕ → LabelledWord) (D : ClearData) :
    T.GatherRecord ws e₀ b k k B D D [] where
  kept := fun _ he => Or.inl ⟨he, rfl⟩
  olds := fun v hv => Or.inl hv
  prog := ⟨[], by simp, fun _ hn => absurd hn List.not_mem_nil⟩
  opposite := id
  based := id
  wf := wiringWellFormed_nil
  names := fun _ hev => absurd hev List.not_mem_nil
  outputs := fun _ hev => absurd hev List.not_mem_nil
  replay := fun _ rep fresh => ⟨rep, fresh⟩

/-- A run between two steps is a run between any earlier and any later step. -/
theorem GatherRecord.widen {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {B : ℕ → LabelledWord} {D D' : ClearData}
    {E : List WiringEvent} (h : T.GatherRecord ws e₀ b k₁ k₂ B D D' E) {k₀ k₃ : ℕ} (h₀ : k₀ ≤ k₁) (h₃ : k₂ ≤ k₃) :
    T.GatherRecord ws e₀ b k₀ k₃ B D D' E where
  kept := fun e he => (h.kept e he).imp_right fun ⟨k, j, a, c, e'⟩ => ⟨k, j, by omega, by omega, e'⟩
  olds := h.olds
  prog := h.prog
  opposite := h.opposite
  based := h.based
  wf := h.wf
  names := fun ev hev iv hiv => (h.names ev hev iv hiv).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩
  outputs := fun ev hev out hout => by
    obtain ⟨k, j, a, e'⟩ := h.outputs ev hev out hout
    exact ⟨k, j, by omega, e'⟩
  replay := fun L rep fresh => by
    obtain ⟨r, f⟩ := h.replay L rep fun k j hk => fresh k j (by omega)
    exact ⟨r, fun k j hk => f k j (by omega)⟩

/-- **A run of the clearing is a run of the gather** when no wire is born on its slots: its junctions are nodes the
gather writes, and its events read and write names before its last slot, so the labelled words of later slots pass
through it. -/
theorem GatherRecord.ofSteps {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {B : ℕ → LabelledWord} {D D' : ClearData}
    {E : List WiringEvent} (h : T.StepsRecord ws e₀ b k₁ k₂ D D' E) (hk : k₁ ≤ k₂) (empty : D'.m.1.word e₀ = [])
    (slots : SlotsBelow b k₁ D.m) (slots' : SlotsBelow b k₂ D'.m)
    (born : ∀ k j, k₁ ≤ k → k < k₂ → B (sweepName b k j) = []) : T.GatherRecord ws e₀ b k₁ k₂ B D D' E where
  kept := h.kept
  olds := by
    obtain ⟨J, e, hJ⟩ := h.olds
    intro v hv
    rw [e] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (GatherNode.junction (hJ v hv).1 empty (hJ v hv).2)
  prog := h.prog
  opposite := h.opposite
  based := h.based
  wf := h.wf
  names := h.names
  outputs := h.outputs
  replay := fun L rep fresh => by
    classical
    let P : ℕ → Prop := fun x => ∃ k j, k₂ ≤ k ∧ x = sweepName b k j
    have offP : ∀ x, (x < b ∨ ∃ k j, k < k₂ ∧ x = sweepName b k j) → ¬ P x := by
      rintro x hx ⟨k, j, hk', rfl⟩
      exact ne_sweepName_of_before (hx.imp_right fun ⟨k', j', a, e'⟩ => ⟨k', j', by omega, e'⟩) j rfl
    let L' : ℕ → LabelledWord := fun x => if P x then [] else L x
    have rep' : ReplaysOn T.oldLetters D.m L' := by
      intro e he hold
      have hP := offP e ((slots e he).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩)
      simp only [L', hP, ↓reduceIte]
      exact rep e he hold
    have fresh' : ∀ k j, k₁ ≤ k → L' (sweepName b k j) = [] := by
      intro k j hk₁
      by_cases hP : P (sweepName b k j)
      · simp only [L', hP, ↓reduceIte]
      · simp only [L', hP, ↓reduceIte]
        have lt : k < k₂ := by
          by_contra hge
          exact hP ⟨k, j, by omega, rfl⟩
        rw [fresh k j hk₁]
        exact born k j hk₁ lt
    obtain ⟨r', -⟩ := h.replay L' rep' fresh'
    have in_names : ∀ e ∈ recordNames E, ¬ P e := by
      intro e he
      obtain ⟨ev, hev, hm⟩ := List.mem_flatMap.mp he
      obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hm
      exact offP _ (h.names ev hev iv hiv)
    have agree : ∀ x, ¬ P x → replayRecord L E x = replayRecord L' E x :=
      replayRecord_agree P E (fun x hx => by simp only [L', hx, ↓reduceIte]) in_names
    refine ⟨fun e he hold => ?_, fun k j hk => ?_⟩
    · have hP := offP e (slots' e he)
      rw [agree e hP]
      exact r' e he hold
    · rw [replayRecord_off _ L E fun hm => in_names _ hm ⟨k, j, hk, rfl⟩]
      exact fresh k j (by omega)

/-- **Runs compose** (Section 14): the second run keeps the words at the ports of the nodes the first wrote, which are
ribbons named before its slots. -/
theorem GatherRecord.trans {M : LiveMap} {ws : WordProgram} {e₀ b k₁ k₂ k₃ : ℕ} {B : ℕ → LabelledWord}
    {D D' D'' : ClearData} {E E' : List WiringEvent} (h₁ : T.GatherRecord ws e₀ b k₁ k₂ B D D' E)
    (h₂ : T.GatherRecord ws e₀ b k₂ k₃ B D' D'' E') (hk : k₁ ≤ k₂) (hk' : k₂ ≤ k₃) (W' : D'.Written T M)
    (W'' : D''.Written T M) (sl : SlotsBelow b k₂ D'.m) :
    T.GatherRecord ws e₀ b k₁ k₃ B D D'' (E ++ E') where
  kept := fun e he => by
    rcases h₂.kept e he with ⟨he', hw⟩ | ⟨k, j, a, c, e'⟩
    · rcases h₁.kept e he' with ⟨he'', hw'⟩ | ⟨k, j, a, c, e'⟩
      · exact Or.inl ⟨he'', hw.trans hw'⟩
      · exact Or.inr ⟨k, j, a, by omega, e'⟩
    · exact Or.inr ⟨k, j, by omega, c, e'⟩
  olds := by
    intro v hv
    rcases h₂.olds v hv with hv' | g
    · rcases h₁.olds v hv' with hv'' | g
      · exact Or.inl hv''
      · right
        obtain ⟨more, hmore, -⟩ := h₂.prog
        have vD' : v ∈ D'.m.2.2 := W'.nodes.symm.subset (List.mem_append_right _ hv')
        have vD'' : v ∈ D''.m.2.2 := W''.nodes.symm.subset (List.mem_append_right _ hv)
        refine g.keep ⟨more, hmore⟩ (fun recipe hr => W'.wf.recipes v vD' recipe hr) fun p hp => ?_
        have in' : p.1 ∈ D'.m.2.1.map Prod.fst := W'.wf.ports v vD' p hp
        have in'' : p.1 ∈ D''.m.2.1.map Prod.fst := W''.wf.ports v vD'' p hp
        rcases h₂.kept p.1 in'' with ⟨-, hw⟩ | ⟨k, j, a, -, e'⟩
        · exact hw
        · exact absurd e' (ne_sweepName_of_before ((sl _ in').imp_right fun ⟨k', j', hk'', e''⟩ =>
            ⟨k', j', by omega, e''⟩) j)
    · exact Or.inr g
  prog := by
    obtain ⟨more₁, e₁, ok₁⟩ := h₁.prog
    obtain ⟨more₂, e₂, ok₂⟩ := h₂.prog
    refine ⟨more₁ ++ more₂, by rw [e₂, e₁, List.append_assoc], fun n hn => ?_⟩
    rcases List.mem_append.mp hn with hn | hn
    · exact ok₁ n hn
    · exact ok₂ n hn
  opposite := fun opp => h₂.opposite (h₁.opposite opp)
  based := fun hb => h₂.based (h₁.based hb)
  wf := wiringWellFormed_append_steps b k₂ E E' h₁.wf h₂.wf h₁.names h₂.outputs
  names := fun ev hev iv hiv => by
    rcases List.mem_append.mp hev with h | h
    · exact (h₁.names ev h iv hiv).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩
    · exact h₂.names ev h iv hiv
  outputs := fun ev hev out hout => by
    rcases List.mem_append.mp hev with h | h
    · exact h₁.outputs ev h out hout
    · obtain ⟨k, j, a, e'⟩ := h₂.outputs ev h out hout
      exact ⟨k, j, by omega, e'⟩
  replay := fun L rep fresh => by
    obtain ⟨r₁, f₁⟩ := h₁.replay L rep fresh
    obtain ⟨r₂, f₂⟩ := h₂.replay _ r₁ f₁
    rw [replayRecord_append]
    exact ⟨r₂, f₂⟩

end ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- The ribbons of the physical skeleton of a black dart: its legs, host ribbons and fringe legs (the slot ribbons), and
the `Y` ribbons of its stem and fringe leaves (the old ribbons). -/
def PhysName (M : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (e : ℕ) : Prop :=
  e ∈ (shapeSlots M).flatMap (shapePiece M root stem fringe) ∨ e ∈ M.blackDarts.flatMap (shapeOld stem fringe)

/-- The legs and `y`-names of the stem of a black dart are physical names. -/
theorem physName_link {k : ℕ} (hk : k ∈ M.blackDarts) {e : ℕ}
    (he : e ∈ linkLegs (root k) (stem k) ++ chainYs (stem k)) : PhysName M root stem fringe e := by
  rcases List.mem_append.mp he with he | he
  · left
    exact List.mem_flatMap.mpr ⟨(0,k), mem_shapeSlots M 0 k (by omega) hk, he⟩
  · right
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ he⟩

/-- The ribbons of a fringe leaf of a black dart are physical names. -/
theorem physName_leaf {k : ℕ} (hk : k ∈ M.blackDarts) {f : FringeLeaf} (hf : f ∈ fringe k) {e : ℕ}
    (he : e ∈ leafRibbons f) : PhysName M root stem fringe e := by
  simp only [leafRibbons, List.mem_cons, List.mem_append] at he
  rcases he with rfl | rfl | he | he
  · left
    exact List.mem_flatMap.mpr ⟨(1,k), mem_shapeSlots M 1 k (by omega) hk,
      List.mem_cons_of_mem _ (List.mem_map_of_mem hf)⟩
  · right
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩)⟩
  · left
    exact List.mem_flatMap.mpr ⟨(2,k), mem_shapeSlots M 2 k (by omega) hk, List.mem_flatMap.mpr ⟨f, hf, he⟩⟩
  · right
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ he⟩)⟩

/-- The host ribbon of a black dart is a physical name. -/
theorem physName_host {k : ℕ} (hk : k ∈ M.blackDarts) : PhysName M root stem fringe (hostName (M.name k)) :=
  Or.inl (List.mem_flatMap.mpr ⟨(1,k), mem_shapeSlots M 1 k (by omega) hk, List.mem_cons_self⟩)

variable (T) in
/-- **A step on old nodes keeps the written drawing** (Section 14): the physical material is the
same, the old nodes change,
and every ribbon of the physical skeleton keeps its word. -/
theorem WrittenData.oldStep (W : WrittenData T M m hostIn legs physical old root stem fringe) {m' : Macro}
    {old' : List MacroVertex} (wf' : m'.WellFormed)
    (nodes' : m'.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old'))
    (keep : ∀ e ∈ m.2.1.map Prod.fst, PhysName M root stem fringe e → macroWord m' e = macroWord m e) :
    WrittenData T M m' hostIn legs physical old' root stem fringe := by
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  refine {
    wf := wf'
    coloured := W.coloured
    shored := W.shored
    nodes := nodes'
    phys := W.phys
    ends := W.ends
    copyLegs := W.copyLegs
    copy_rot := W.copy_rot
    paths := W.paths
    chains := fun k hk => ?_
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => by rw [keep _ (namesB k hk).2 (physName_host hk)]; exact W.hostWord k hk
    hostOutWord := fun k hk f hf => ?_
    stemOld := W.stemOld
    stemYs := W.stemYs
    stemsApart := W.stemsApart
    leafOlds := W.leafOlds }
  · exact chainWords_congr _ _ _ _ _ _ _ (fun e he => keep e (stem_in k hk e he) (physName_link hk he)) (W.chains k hk)
  · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves k hk f hf
    have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
      intro e he
      simp only [leafRibbons,List.mem_cons,List.mem_append]
      rcases List.mem_append.mp he with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have kw : ∀ e ∈ leafRibbons f, macroWord m' e = macroWord m e := fun e he =>
      keep e (leafIn k hk f hf e he) (physName_leaf hk hf he)
    refine ⟨d₁,d₂,chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (inL e he)) d₃,?_,?_⟩
    · rw [kw _ inputIn]; exact d₄
    · rw [kw _ inputIn]; exact d₅
  · rw [keep _ (leafIn k hk f hf _ List.mem_cons_self) (physName_leaf hk hf List.mem_cons_self)]
    exact W.hostOutWord k hk f hf

variable (T) in
/-- **The internal ribbons of a disk of old nodes are ribbons of no physical node**: a ribbon whose two ends are ports
of old nodes is neither a ribbon of the physical skeleton nor an old ribbon of the physical material (`shape_ports`). -/
theorem WrittenData.internal_apart (W : WrittenData T M m hostIn legs physical old root stem fringe)
    {O : List MacroVertex} (sub : O.Subperm old) {e : ℕ} (two : (portList O).count e = 2) :
    ¬ PhysName M root stem fringe e := by
  intro hs
  have hn := W.nodes
  simp only [List.map_nil,List.append_nil] at hn
  have sk := shape_ports T M hostIn legs physical root stem fringe W.coloured W.phys W.ends W.copyLegs W.paths e
  have inO : e ∈ portList O := List.count_pos_iff.mp (by omega)
  obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp inO
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
  have vOld : v ∈ old := sub.subset hv
  have named : p.1 ∈ m.2.1.map Prod.fst := W.wf.ports v (hn.symm.subset (List.mem_append_right _ vOld)) p hp'
  have twice := W.wf.twice p.1 named
  have total : (m.2.2.flatMap fun v => v.2.map Prod.fst).count p.1 =
      (portList (M.corners T.L hostIn ++ M.copies T.L legs ++ physical)).count p.1 + (portList old).count p.1 := by
    have e := (hn.flatMap_right (fun v => v.2.map Prod.fst)).count_eq p.1
    simp only [List.flatMap_append,List.count_append] at e
    rw [e]
    simp only [portList,List.flatMap_append,List.count_append]
  have le : (portList O).count p.1 ≤ (portList old).count p.1 := by
    obtain ⟨l, hl, hs⟩ := sub
    have c₁ : (portList l).count p.1 = (portList O).count p.1 :=
      (hl.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq p.1
    have c₂ : (portList l).count p.1 ≤ (portList old).count p.1 :=
      (hs.flatMap fun v : MacroVertex => v.2.map Prod.fst).count_le p.1
    omega
  rcases hs with hs | hs
  · have := List.count_pos_iff.mpr hs
    omega
  · have := List.count_pos_iff.mpr hs
    omega

end SymPlGH.Record.Direct
