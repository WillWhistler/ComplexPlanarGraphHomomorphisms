module

public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides

/-!
# The empty leaf tree left out keeps the cover of the faces (Lemma 14.11, proof of Lemma 14.23)

Leaving the empty leaf tree out of the stretches after the move at an unshaded doubled leaf (`wlpDead`) keeps the
faces, the program and the expressions, and the crossings and readout leaves of the trees, since an empty equality
tensor has none. So it keeps the cover of the faces (`faceCover_wlpDead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The empty leaf tree left out keeps the crossings, the readout leaves and the passages of the trees.** -/
theorem wlpDead_lists {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r R : Record} {d : ℕ}
    (h : wlpStep ops lk r d = some R) (hS : LeafShape r d) :
    Record.crossingItems (wlpDead r d R) = Record.crossingItems R ∧
      Record.readoutItems (wlpDead r d R) = Record.readoutItems R ∧
      Record.crossingInvs (wlpDead r d R) = Record.crossingInvs R := by
  have key : ∀ {α : Type} (g : RTree → List α), g (.equality .nil) = [] →
      (wlpDead r d R).rtrees.flatMap g = R.rtrees.flatMap g := by
    intro α g hg
    obtain ⟨l₁, l₂, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := wlpDead_rtrees h hS
    · rw [e₁, e₂]; simp [List.flatMap_append, hg]
    · rw [e₁, e₂]
  exact ⟨key RTree.crossingsKN rfl, key RTree.readoutsKND rfl, key RTree.crossingsKI rfl⟩

/-- **The empty leaf tree left out keeps the agreement of a key.** -/
theorem Record.SideAgree.wlpDead {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission}
    {r R s : Record} {d κ : ℕ} (h : wlpStep ops lk r d = some R) (hS : LeafShape r d)
    (ha : Record.SideAgree s R κ) : Record.SideAgree s (_root_.SymPlGH.Paper.Section14Record.wlpDead r d R) κ := by
  obtain ⟨hX, hR, hI⟩ := wlpDead_lists h hS
  have hD : Record.sideDual (_root_.SymPlGH.Paper.Section14Record.wlpDead r d R) = Record.sideDual R := by
    funext κ c; unfold Record.sideDual; rw [hI]
  exact ⟨ha.program, fun p => by rw [hX]; exact ha.cross p, fun p e => by rw [hR]; exact ha.read p e,
    fun c => by rw [hD]; exact ha.dual c⟩

/-- **The empty leaf tree left out keeps the cover of the faces.** -/
theorem faceCover_wlpDead {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r R : Record} {d : ℕ}
    (h : wlpStep ops lk r d = some R) (hS : LeafShape r d) (hc : FaceCover Cat K R) :
    FaceCover Cat K (wlpDead r d R) := by
  obtain ⟨hX, hR, hI⟩ := wlpDead_lists h hS
  have hD : Record.sideDual (wlpDead r d R) = Record.sideDual R := by
    funext κ c; unfold Record.sideDual; rw [hI]
  refine faceCover_ofFaces (r := R) rfl id (fun f hf => hf) (fun f _ => rfl) (fun f _ => rfl) (fun f _ => rfl)
    (fun q κ c sd hs _ => ?_) hc
  unfold Record.SideOcc at hs ⊢
  rw [hX, hR, hD]
  exact hs

end SymPlGH.Paper.Section14Record
