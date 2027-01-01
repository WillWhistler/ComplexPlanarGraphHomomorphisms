module

public import SymPlGH.Even.Direct.NodeClauses
public import SymPlGH.Even.Direct.GatherFuseStep
public import SymPlGH.Even.Direct.GatherUnglueStep
public import SymPlGH.Even.Direct.GatherExitStep
public import SymPlGH.Even.Direct.Tag3.Tag3ClearRuns

/-!
# The anchor clauses of the old nodes along the clearing and the gather

Theorem 14.10 and Lemmas 14.20, 14.22 and 14.23. The old nodes
of a state satisfy the node clauses (`ReplayTable.NodeClauses`: the owners avoid every label read by no writer of an
owner, every vacuum reads one wire unflagged, every cup factor of an owner reads a word of old letters), none is a host
passage, and every recipe reads the word program (`ReplayTable.OldAnchor`). Extending the program, renaming ports,
junctions, the owners of the gather and the vacua keep these clauses, so the steps of the clearing and the bundling
(`ReplayTable.StepsRecord.oldAnchor`), the fusion of a disk (`ReplayTable.FoldedExtraction.oldAnchor_fuseD`), the
ungluing of a vacuum (`ReplayTable.oldAnchor_unglueD`) and its exit (`ReplayTable.oldAnchor_exitD`) keep them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Anchor

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The anchor clauses of a list of old nodes** (for Lemma 14.13): the node clauses over
the word program `ws`, no node a host passage, and every recipe reading the program. -/
structure ReplayTable.OldAnchor (ws : WordProgram) (vs : List MacroVertex) : Prop where
  clauses : T.NodeClauses ws vs
  noHostPass : ∀ v ∈ vs, v.1 ≠ .inl T.hostPass
  within : ∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length

variable {T}

namespace ReplayTable.OldAnchor

variable {ws : WordProgram}

/-- The empty node list satisfies the anchor clauses. -/
theorem nil : T.OldAnchor ws [] :=
  ⟨ReplayTable.NodeClauses.nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- The anchor clauses pass to sublists. -/
theorem of_subset {a b : List MacroVertex} (h : ∀ v ∈ a, v ∈ b) (hb : T.OldAnchor ws b) : T.OldAnchor ws a :=
  ⟨hb.clauses.of_subset h, fun v hv => hb.noHostPass v (h v hv), fun v hv => hb.within v (h v hv)⟩

/-- The anchor clauses are invariant under permutations. -/
theorem perm {a b : List MacroVertex} (p : a.Perm b) (hb : T.OldAnchor ws b) : T.OldAnchor ws a :=
  of_subset (fun _ hv => p.subset hv) hb

/-- The anchor clauses are preserved by concatenation. -/
theorem append {a b : List MacroVertex} (ha : T.OldAnchor ws a) (hb : T.OldAnchor ws b) :
    T.OldAnchor ws (a ++ b) :=
  ⟨ha.clauses.append hb.clauses, fun v hv => (List.mem_append.mp hv).elim (ha.noHostPass v) (hb.noHostPass v),
    fun v hv => (List.mem_append.mp hv).elim (ha.within v) (hb.within v)⟩

/-- **Extending the word program keeps the clauses.** -/
theorem extend (more : WordProgram) {a : List MacroVertex} (ha : T.OldAnchor ws a) : T.OldAnchor (ws ++ more) a :=
  ⟨ha.clauses.extend more ha.within, ha.noHostPass, fun v hv recipe hr =>
    (ha.within v hv recipe hr).mono (by rw [List.length_append]; exact Nat.le_add_right _ _)⟩

/-- **Renaming the ports keeps the clauses.** -/
theorem rename (σ : ℕ → ℕ) {a : List MacroVertex} (ha : T.OldAnchor ws a) : T.OldAnchor ws (a.map (renameNode σ)) := by
  refine ⟨ha.clauses.rename σ, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ha.noHostPass u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ha.within u hu

/-- **Junctions reading the program satisfy the clauses.** -/
theorem of_junctions {e₀ : ℕ} {J : List MacroVertex} (hJ : ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe e₀ w))
    (within : ∀ v ∈ J, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) : T.OldAnchor ws J := by
  refine ⟨ReplayTable.NodeClauses.of_junctions hJ, fun v hv e => ?_, within⟩
  obtain ⟨w, hw⟩ := hJ v hv
  rw [hw] at e
  cases e

/-- **An owner reading the program, avoiding the labels read by no owner writer, with no cup factor**, satisfies the
clauses. -/
theorem owner {recipe : Expr} {ports : List (ℕ × Bool)} (avoid : ∀ l₀, T.OwnerFree l₀ → l₀ ∉ recipe.labels)
    (cups : ∀ vb va J₀, recipe = .comp (.tensor vb va) J₀ →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w))
    (within : recipe.Within ws.length) : T.OldAnchor ws [(.inr recipe, ports)] := by
  refine ⟨ReplayTable.NodeClauses.owner_of_cups avoid cups, fun v hv e => ?_, fun v hv r hr => ?_⟩
  · rw [List.mem_singleton] at hv
    subst hv
    cases e
  · rw [List.mem_singleton] at hv
    subst hv
    simp only [Sum.inr.injEq] at hr
    subst hr
    exact within

/-- **A vacuum on one unflagged wire satisfies the clauses**: a vacuum is an old coupon, and the host passage is not. -/
theorem vacuum {s : Bool} {ω r : ℕ} (hω : ω ∈ T.vacua s) : T.OldAnchor ws [(.inl ω, [(r, false)])] := by
  refine ⟨⟨fun l₀ _ => NodesAvoid.of_inl fun v hv => ⟨ω, by rw [List.mem_singleton.mp hv]⟩,
    fun v hv _ => ⟨ω, r, List.mem_singleton.mp hv⟩, fun v hv vb va J₀ hr => ?_⟩, fun v hv e => ?_,
    fun v hv recipe hr => ?_⟩
  · rw [List.mem_singleton.mp hv] at hr
    cases hr
  · rw [List.mem_singleton.mp hv] at e
    have e' : ω = T.hostPass := Sum.inl.inj e
    exact T.hostPassApart.1 (e' ▸ T.vacuaOld s ω hω)
  · rw [List.mem_singleton.mp hv] at hr
    cases hr

end ReplayTable.OldAnchor

/-! ## The steps of the clearing and the gather -/

/-- **A run of steps of the clearing keeps the clauses** (Section 14): its old nodes are those before, on the
extended program, and grouping junctions, which read the program after the run. -/
theorem ReplayTable.StepsRecord.oldAnchor {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {D D' : ClearData}
    {E : List WiringEvent} (R : T.StepsRecord ws e₀ b k₁ k₂ D D' E) (wf' : D'.m.WellFormed)
    (old' : ∀ v ∈ D'.old, v ∈ D'.m.2.2) (h : T.OldAnchor D.m.1 D.old) : T.OldAnchor D'.m.1 D'.old := by
  obtain ⟨J, hJ, junc⟩ := R.olds
  obtain ⟨more, hm, -⟩ := R.prog
  have inJ : ∀ v ∈ J, v ∈ D'.m.2.2 := fun v hv => old' v (by rw [hJ]; exact List.mem_append_right _ hv)
  have hJ' : ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe e₀ w) := fun v hv => by
    obtain ⟨⟨w, hw, -, -⟩, -⟩ := junc v hv
    exact ⟨w, hw⟩
  have within : ∀ v ∈ J, ∀ recipe, v.1 = .inr recipe → recipe.Within (D.m.1 ++ more).length := by
    intro v hv recipe hr
    rw [← hm]
    exact wf'.recipes v (inJ v hv) recipe hr
  rw [hJ, hm]
  exact (h.extend more).append (OldAnchor.of_junctions hJ' within)

end Anchor

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The ungluing of the last factor of an owner keeps the clauses** (Section 14): the owner with its last factor
unglued reads the labels of the owner and the current cup, an old coupon, and its new cup reads the current of the
vacuum; the vacuum stands alone on the born wire. -/
theorem oldAnchor_unglueD {M : LiveMap} (D : ClearData) (v : MacroVertex)
    (rest : List MacroVertex) (hold : D.old.Perm (v :: rest)) {vb J : Expr} {κ ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hω : ω ∈ T.vacua false) (hκ : κ ∈ T.oldLabels)
    (y_old : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters) (r f : ℕ)
    (hW' : (unglueD D v rest vb J κ ω x y r f).Written T M) (h : T.OldAnchor D.m.1 D.old) :
    T.OldAnchor (unglueD D v rest vb J κ ω x y r f).m.1 (unglueD D v rest vb J κ ω x y r f).old := by
  have W' : WrittenData T M (unglueD D v rest vb J κ ω x y r f).m (unglueD D v rest vb J κ ω x y r f).hostIn
      (unglueD D v rest vb J κ ω x y r f).legs
      (T.stemPhysical M (unglueD D v rest vb J κ ω x y r f).root (unglueD D v rest vb J κ ω x y r f).stem
        (unglueD D v rest vb J κ ω x y r f).fringe)
      (unglueD D v rest vb J κ ω x y r f).old (unglueD D v rest vb J κ ω x y r f).root
      (unglueD D v rest vb J κ ω x y r f).stem (unglueD D v rest vb J κ ω x y r f).fringe := hW'
  have hvD : v ∈ D.old := hold.symm.subset List.mem_cons_self
  have restD : ∀ u ∈ rest, u ∈ D.old := fun u hu => hold.symm.subset (List.mem_cons_of_mem _ hu)
  have prog : (unglueD D v rest vb J κ ω x y r f).m.1 = D.m.1 ++ unglueWords D.m y := rfl
  have within₀ := h.within v hvD _ hv
  set owner : MacroVertex := (.inr (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r, true)])
    with hown
  have ownIn : owner ∈ (unglueD D v rest vb J κ ω x y r f).m.2.2 :=
    W'.nodes.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  have ownerA : T.OldAnchor (unglueD D v rest vb J κ ω x y r f).m.1 [owner] := by
    refine OldAnchor.owner (fun l₀ hl₀ hl => ?_) (fun vb' va J₀ e => ?_)
      (W'.wf.recipes owner ownIn _ rfl)
    · rcases unglueLast_labels (ω := ω) (x := x) hl with hl | rfl
      · exact h.clauses.avoid l₀ hl₀ v hvD _ hv hl
      · exact hl₀.old hκ
    · exact unglueD_cupsOld D v rest r f within₀ y_old
        (h.clauses.cupsOld v hvD vb (.coupon ω x y) J hv).1 vb' va J₀ e
  have restA : T.OldAnchor (unglueD D v rest vb J κ ω x y r f).m.1 rest := by
    rw [prog]
    exact (h.of_subset restD).extend _
  show T.OldAnchor (unglueD D v rest vb J κ ω x y r f).m.1 (rest ++ ([owner] ++ [(.inl ω, [(r, false)])]))
  exact restA.append (ownerA.append (OldAnchor.vacuum hω))

/-- **The exit of a vacuum keeps the clauses** (Section 14): the program is the same, and the vacuum moves
to the new wire. -/
theorem oldAnchor_exitD (M : LiveMap) (D : ClearData) (i : ℕ) (pre : List StripLink) (y₁ y₂ ω r x r'' : ℕ)
    {s : Bool} (hω : ω ∈ T.vacua s) (prog : (T.exitD M D i pre y₁ y₂ ω r x r'').m.1 = D.m.1)
    (h : T.OldAnchor D.m.1 D.old) :
    T.OldAnchor (T.exitD M D i pre y₁ y₂ ω r x r'').m.1 (T.exitD M D i pre y₁ y₂ ω r x r'').old := by
  rw [prog]
  show T.OldAnchor D.m.1 (D.old.erase (.inl ω, [(r, false)]) ++ [(.inl ω, [(r'', false)])])
  exact (h.of_subset fun u hu => List.mem_of_mem_erase hu).append (OldAnchor.vacuum hω)

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The fusion of a disk keeps the clauses** (Section 14): the fused owner reads the coupons of the disk, which
avoid the labels read by no owner writer, and the atoms of the fusion; it is in the normal form, with no cup factor. -/
theorem oldAnchor_fuseD {M : LiveMap} (D : ClearData) (hW : D.Written T M) (O rest : List MacroVertex)
    (hold : D.old.Perm (O ++ rest)) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (kinds : ∀ v ∈ O, X.FuseNode D.m.1 (macroWord D.m) v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord D.m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord D.m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (recNodes : ∀ v ∈ O, T.RecordNode D.m v) (h : T.OldAnchor D.m.1 D.old) :
    T.OldAnchor (X.fuseD D O rest IO Bd).m.1 (X.fuseD D O rest IO Bd).old := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨-, -, wf', hw, -, normal, -, triples, prog, -, -, -⟩ := X.fuseWrite_spec D.m O IO Bd W.wf
    (fuseD_nodes M D hW hold) kinds ports nd bd_out bdNd (fuseD_inNames M D hW hold ports) oldBased plane joined
  have inO : ∀ v ∈ O, v ∈ D.old := fun v hv => hold.symm.subset (List.mem_append_left _ hv)
  have inRest : ∀ v ∈ rest, v ∈ D.old := fun v hv => hold.symm.subset (List.mem_append_right _ hv)
  have hinl : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels := by
    intro v hv l hl
    rcases recNodes v hv with ⟨l', hl', e⟩ | ⟨recipe, e, -, -⟩
    · rw [hl, Sum.inl.injEq] at e
      rw [e]
      exact hl'
    · rw [hl] at e
      cases e
  have ownIn : X.fusedOwner D.m O IO Bd ∈ (X.fuseWrite D.m O IO Bd).2.2 :=
    hw.symm.subset (List.mem_append_right _ List.mem_cons_self)
  have ownerA : T.OldAnchor (X.fuseWrite D.m O IO Bd).1 [X.fusedOwner D.m O IO Bd] := by
    refine OldAnchor.owner (fun l₀ hl₀ hl => ?_) (fun vb va J₀ hr => ?_) (wf'.recipes _ ownIn _ rfl)
    · exact X.nodesAvoid_fusedOwner T hl₀ D.m O IO Bd triples
        (NodesAvoid.of_subset inO (h.clauses.avoid l₀ hl₀)) hinl _ List.mem_cons_self _ rfl hl
    · have nocup := noCupFactors_of_normal normal vb va J₀ hr
      exact ⟨fun w hw' => absurd hw' (nocup.1 w), fun w hw' => absurd hw' (nocup.2 w)⟩
  have restA : T.OldAnchor (X.fuseWrite D.m O IO Bd).1 rest := by
    rw [prog]
    exact (h.of_subset inRest).extend _
  show T.OldAnchor (X.fuseWrite D.m O IO Bd).1 (rest ++ [X.fusedOwner D.m O IO Bd])
  exact restA.append ownerA

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
