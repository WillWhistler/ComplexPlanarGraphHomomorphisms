module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReadSplit
public import SymPlGH.Paper.Section14RecordMoveWLPDenotesLegs

/-!
# The unshaded doubled leaf keeps the readout leaves split (Lemma 14.11, Lemma 14.23)

The move for one term (`wlpStep`, then `wlpDead`) keeps the readout leaves of the trees split: the trees after it are
trees of the cleared record, the tree of the leaf, and the new tree of the hub, whose readout leaves are those of the
further legs of the old one and the readout leaf of (B2) without absorbed crossings (`readoutsSplit_wlpDeadStep`).
With the clearing (`Record.readoutsSplit_clearVertex`) and the normal form (`Record.readoutsSplit_normRec`), the
unshaded doubled leaf keeps the readout leaves split outside the residual configuration; in the residual
configuration it does when the subdivision, the move and the contraction do (`WLPResidualReadouts`):
`wlpOp_moveSpecReadouts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Step

variable {K : RecordKit} {letters : List ℕ} {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

theorem wlpDead_trees_sub {t : RTree} (ht : t ∈ (wlpDead r d r').trees) : t ∈ r'.trees ∨ t ∈ r.trees := by
  unfold wlpDead at ht
  split at ht
  · rw [Record.trees_eq] at ht
    simp only at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact .inl (List.mem_append_left _ ht)
    · rw [leafStretchesDead_trees] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
      split at hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact .inr (r.mem_trees_of_stretch hu)
        · rcases List.mem_append.mp hu with hu | hu
          · exact .inr (r.mem_trees_of_stretch hu)
          · exact .inr (r.mem_trees_of_stretch hu)
      · exact .inr (r.mem_trees_of_stretch hu)
  · exact .inl ht

theorem hubSplit_readoutLeaves {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) : ∀ o ∈ th.readoutLeaves, o ∈ t.readoutLeaves := by
  intro o ho
  rcases leafHub_cases h with ⟨k, p, inv, -, rfl | ⟨rfl, rfl⟩⟩ | ⟨-, rfl | ⟨rfl, rfl⟩⟩
  · simp [RTree.readoutLeaves, RForest.readoutLeaves, ho]
  · simp [RForest.readoutLeaves] at ho
  · simp [RTree.readoutLeaves, RForest.readoutLeaves, ho]
  · simp [RForest.readoutLeaves] at ho

/-- **The move for one term keeps the readout leaves split**, when the trees after it refer to the program. -/
theorem readoutsSplit_wlpDeadStep (h₁ : r.ReadoutsSplit) (hstep : wlpStep ops lk r d = some r')
    (hb : ∀ t ∈ (wlpDead r d r').trees, t.NodesBelow (wlpDead r d r').program.length) :
    (wlpDead r d r').ReadoutsSplit := by
  obtain ⟨U, cz, th, hs, -, -, -, ⟨more, hm⟩, -⟩ := wlpStep_parts hstep
  have hprog : (wlpDead r d r').program = r.program ++ more := by rw [wlpDead_fields.2.2.1, hm]
  intro t ht
  rw [hprog]
  have hb' := hb t ht
  rw [hprog] at hb'
  rcases wlpDead_trees_sub ht with ht' | ht'
  · rcases wlpStep_trees_cases hstep hs t ht' with rfl | ht'' | rfl
    · intro o ho
      rw [hubAfter_readoutLeaves] at ho
      rcases List.mem_append.mp ho with ho | ho
      · cases hro : r.leafReadout lk d with
        | none => rw [hro] at ho; simp [wlpRoLeaves] at ho
        | some v =>
          obtain ⟨key, k, p⟩ := v
          rw [hro] at ho hb'
          simp only [wlpRoLeaves, List.mem_singleton] at ho
          subst ho
          refine ⟨?_, trivial⟩
          rcases th with _ | ⟨t₀, _ | ⟨u, rest⟩⟩ <;>
            simp only [hubAfter, RTree.NodesBelow, RForest.NodesBelow] at hb' <;>
            first | exact hb' | exact hb'.1 | exact hb'.1.1
      · have hmem := r.mem_trees_of_vertex (hub_mem_trees hs)
        exact RTree.readoutsSplit_append more (h₁ _ hmem) o (hubSplit_readoutLeaves hs o ho)
    · exact RTree.readoutsSplit_append more (h₁ t ht'')
    · rcases r.vertexTreeAt_cases d with hl | hl
      · exact RTree.readoutsSplit_append more (h₁ _ (r.mem_trees_of_vertex hl))
      · rw [hl]; exact readoutsSplit_of_nil rfl
  · exact RTree.readoutsSplit_append more (h₁ t ht')

end Step

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf in the residual configuration keeps the readout leaves split.** -/
def WLPResidualReadouts {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true → PlusInv Cat K r → FaceCover Cat K r → r.ReadoutsSplit →
    ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' → r'.ReadoutsSplit

/-- **The unshaded doubled leaf keeps the readout leaves split** (Lemma 14.11 with Lemma 14.23). -/
theorem wlpOp_moveSpecReadouts {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (hresR : WLPResidualReadouts D Cat K Kt letters decs PM ops lk) :
    MoveSpecReadouts Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH hA hP hC hR r' hop
  by_cases hres : (wlpClear r d).wlpResidual d = true
  · simp only [wlpOp, hres, ite_true] at hop
    exact hresR x r d hH hA hres hP hC hR r' hop
  refine wlpOp_stages D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws
    (fun r r₁ => r.ReadoutsSplit → r₁.ReadoutsSplit) (fun r₁ r₂ => r₁.ReadoutsSplit → r₂.ReadoutsSplit)
    (fun r₂ => r₂.ReadoutsSplit → (normRec r₂).ReadoutsSplit) (fun r r' => r.ReadoutsSplit → r'.ReadoutsSplit)
    ?_ ?_ ?_ ?_ x r d hH hA (by simpa using hres) r' hop hR
  · intro _ _ _ _ Dt _ _ st r nm e ds c d _ _ _ hrun hon _ _ _ _ _ _ _ _ _ _ _ _ _ hr
    exact Record.readoutsSplit_clearVertex _ (hrun.stageInv hon) hr
  · intro _ _ _ _ Dt _ _ st r₁ nm e ds c d _ _ _ _ _ _ _ _ _ _ _ _ r₂ hstep E _ _ Z _ _ _ _ _ hs₂ _ hr
    obtain ⟨r'', h'', rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact readoutsSplit_wlpDeadStep hr h'' fun t ht => hs₂.treesBelow t ht
  · intro Dt _ _ st r nm e _ _ _ hs _ hr
    exact Record.readoutsSplit_normRec hs.treesBelow hr
  · intro r r₁ r₂ q₁ q₂ q₃ hr
    exact q₃ (q₂ (q₁ hr))

end Move

end SymPlGH.Paper.Section14Record
