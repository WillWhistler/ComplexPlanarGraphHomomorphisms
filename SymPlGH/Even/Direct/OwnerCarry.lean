module

public import SymPlGH.Even.Direct.LabelCarry
public import SymPlGH.Even.Direct.StepOwners

/-!
# Carrying the owner labels along a chain of moves

Lemmas 14.23 and 14.34 (every owner recipe is typed by the labels
of its ports). A move carries the owner labels (`ReplayTable.CarriesOwners`) when, on a state whose strips carry equal
replays, the owner recipes after it are typed by the labels of their ports whenever they are before it. Carrying
composes along a chain that carries the label invariants, which keeps the strip labels between the moves
(`ReplayTable.CarriesOwners.trans`). A move that keeps the word program, the starts and the record and renames only
ports that no owner reads keeps the owner labels (`ownerLabels_of_rename`); so does a region step with coupons for new
nodes followed by the exchange of a new ribbon and a ribbon that only coupons read (`RegionStep.ownerLabels_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A move that renames ports no owner reads keeps the owner labels**: with the word program, the strand starts and
the record kept, every node of the new drawing a renamed node of the old one, and the ports of every owner fixed, each
owner keeps its recipe, its words and the labels of its ports. -/
theorem ownerLabels_of_rename {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {s s' : MacroState}
    (σ : ℕ → ℕ) (hs : OwnerLabels listOne tsrc s) (hprog : s'.1.1 = s.1.1) (hst : s'.strands = s.strands)
    (hw : s'.wiring = s.wiring) (hnodes : ∀ v ∈ s'.1.2.2, ∃ u ∈ s.1.2.2, v = renameNode σ u)
    (fixed : ∀ u ∈ s.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2, σ q.1 = q.1) :
    OwnerLabels listOne tsrc s' := by
  intro v hv recipe hrec
  obtain ⟨u, hu, rfl⟩ := hnodes v hv
  have hu1 : u.1 = .inr recipe := hrec
  have hports : (renameNode σ u).2 = u.2 := by
    show u.2.map (fun p => (σ p.1, p.2)) = u.2
    conv_rhs => rw [← List.map_id u.2]
    exact List.map_congr_left fun q hq => by rw [fixed u hu recipe hu1 q hq]; rfl
  have hpl : portLabels s' = portLabels s := funext (portLabels_congr hst hw)
  rw [hports, hprog, hpl]
  exact hs u hu recipe hu1

/-- **A region step with coupons for new nodes, then the exchange of two ribbons, keeps the owner labels** when the
first ribbon is no ribbon of the state and only coupons of the state read the second: no owner after the step reads
either of them. -/
theorem RegionStep.ownerLabels_swap {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {s s' s'' : MacroState} {E : List WiringEvent} {more : WordProgram} {R R' : List MacroVertex} {I : List ℕ}
    {fresh : List (ℕ × ℕ)} (h : RegionStep s s' E more R R' I fresh) (hR' : ∀ v ∈ R', ∃ l, v.1 = .inl l)
    (a b : ℕ) (hd : s''.1 = s'.1.rename (Equiv.swap a b)) (hst : s''.strands = s'.strands)
    (hw : s''.wiring = s'.wiring) (aNew : a ∉ s.1.ribbonNames)
    (bCoupons : ∀ v ∈ s.1.2.2, ∀ q ∈ v.2, q.1 = b → ∃ l, v.1 = .inl l) (hs : OwnerLabels listOne tsrc s) :
    OwnerLabels listOne tsrc s'' := by
  refine ownerLabels_of_rename (Equiv.swap a b) (h.ownerLabels_of_inl hs hR') (by rw [hd]; rfl) hst hw
    (fun v hv => ?_) fun u hu recipe hr q hq => ?_
  · rw [hd] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ⟨u, hu, rfl⟩
  · rw [h.nodes_eq, List.mem_append] at hu
    rcases hu with hk | hn
    · have huS : u ∈ s.1.2.2 := (eraseAll_sublist' _ _).subset hk
      refine Equiv.swap_apply_of_ne_of_ne (fun e => aNew (e ▸ h.wf.ports u huS q hq)) fun e => ?_
      obtain ⟨l, hl⟩ := bCoupons u huS q hq e
      rw [hr] at hl
      cases hl
    · obtain ⟨l, hl⟩ := hR' u hn
      rw [hr] at hl
      cases hl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A move carries the owner labels**: on a state whose strips carry equal replays, the owner recipes after the
move are typed by the labels of their ports whenever they are before it. -/
def CarriesOwners (s s' : MacroState) : Prop :=
  StripLabels T s → OwnerLabels listOne tsrc s → OwnerLabels listOne tsrc s'

variable {T listOne tsrc}

/-- **Carrying the owner labels composes along a chain that carries the label invariants**, which keeps the strip
labels at the middle state. -/
theorem CarriesOwners.trans {s₁ s₂ s₃ : MacroState} (c : CarriesLabels T listOne tsrc s₁ s₂)
    (h₁ : CarriesOwners T listOne tsrc s₁ s₂) (h₂ : CarriesOwners T listOne tsrc s₂ s₃) :
    CarriesOwners T listOne tsrc s₁ s₃ :=
  fun I3 hs => h₂ (c.2 I3) (h₁ I3 hs)

/-- Carrying the owner labels passes to an equal target. -/
theorem CarriesOwners.of_eq {s s' s'' : MacroState} (h : CarriesOwners T listOne tsrc s s') (e : s' = s'') :
    CarriesOwners T listOne tsrc s s'' :=
  e ▸ h

end ReplayTable

end SymPlGH.Record.Direct
