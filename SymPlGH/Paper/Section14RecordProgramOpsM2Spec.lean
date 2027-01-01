module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Cups
public import SymPlGH.Paper.Section14RecordProgramRunSize
public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordProgramRotFace

/-!
# The fixed scalars written by the contraction (proof of Lemma 14.23)

The contraction (`m2Op`) appends nodes to the expressions: the five nodes of a rotation, among them one fixed scalar
of index `rotConst` (`rotateNodes`), the cups of the pieces (`cupChain`) and two closings. So it writes no fixed scalar
beyond a bound of the indices of the scalars of rotations (`m2Op_scalars`); at the kit of the matrix of the datum
these indices are below `8 |rotPairs| + 4` (`routeRotConst_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- Every fixed scalar of a list of nodes has its index below `m`. -/
def ScalarsBelow (m : ℕ) (l : List ENode) : Prop := ∀ e ∈ l, ∀ c a, e = .scalar c a → c < m

theorem rotateNodes_scalarsBelow (ops : KitFormOps K Kt letters bank Gen) {m : ℕ}
    (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (f : BVForm) (p k : ℕ) :
    ScalarsBelow m (rotateNodes ops r f p k) := by
  intro e he c a hea
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · revert hea; unfold rotSideNode; cases f.right <;> simp
  · revert hea; unfold rotSideNode; cases f.left <;> simp
  · simp at hea
  · simp only [ENode.scalar.injEq] at hea; rw [← hea.1]; exact hm _ _ _
  · simp at hea

/-- **A rotation of a content appends nodes whose fixed scalars are scalars of rotations.** -/
theorem rotFace_exprs_append (ops : KitFormOps K Kt letters bank Gen) {m : ℕ} (hm : ∀ R L Q, ops.rotConst R L Q < m)
    (r : Record) (fi p k : ℕ) : ∃ l, (r.rotFace ops fi p k).exprs = r.exprs ++ l ∧ ScalarsBelow m l := by
  unfold Record.rotFace
  split
  · exact ⟨[], by simp, fun e he => by simp at he⟩
  · next fm _ =>
      refine ⟨rotateNodes ops r fm p k, ?_, rotateNodes_scalarsBelow ops hm _ _ _ _⟩
      simp [Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem m2RotStage_exprs_append (ops : KitFormOps K Kt letters bank Gen) {m : ℕ} (hm : ∀ R L Q, ops.rotConst R L Q < m)
    (r : Record) (d : ℕ) : ∃ l, (m2RotStage ops r d).exprs = r.exprs ++ l ∧ ScalarsBelow m l := by
  unfold m2RotStage
  split_ifs
  · exact rotFace_exprs_append ops hm _ _ _ _
  · exact ⟨[], by simp, fun e he => by simp at he⟩

theorem cupChain_scalarsBelow (m : ℕ) (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ScalarsBelow m (cupChain ws ps a i n) := by
  intro e he c b hea
  rw [cupChain_eq] at he
  simp only [List.mem_map] at he
  obtain ⟨j, -, rfl⟩ := he
  simp at hea

theorem m2Core_exprs_append (r r' : Record) (d m : ℕ) (h : m2Core r d = some r') :
    ∃ l, r'.exprs = r.exprs ++ l ∧ ScalarsBelow m l := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨_, List.append_assoc _ _ _, fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact cupChain_scalarsBelow m _ _ _ _ _ e he
  · exact cupChain_scalarsBelow m _ _ _ _ _ e he

theorem m2CloseStage_exprs_append (dead : Bool) (top pos y m : ℕ) (r : Record) :
    ∃ l, (m2CloseStage dead top pos y r).exprs = r.exprs ++ l ∧ ScalarsBelow m l := by
  unfold m2CloseStage
  cases dead
  · exact ⟨[], by simp, fun e he => by simp at he⟩
  · refine ⟨_, rfl, fun e he c a hea => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp at hea

/-- **The contraction writes no fixed scalar beyond a bound of the scalars of rotations.** -/
theorem m2Op_exprs_append (ops : KitFormOps K Kt letters bank Gen) {m : ℕ} (hm : ∀ R L Q, ops.rotConst R L Q < m)
    (r r' : Record) (d : ℕ) (h : m2Op ops r d = some r') : ∃ l, r'.exprs = r.exprs ++ l ∧ ScalarsBelow m l := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨l₁, e₁, s₁⟩ := m2RotStage_exprs_append ops hm r d
    obtain ⟨l₂, e₂, s₂⟩ := m2Core_exprs_append _ _ d m hc
    obtain ⟨l₃, e₃, s₃⟩ := m2CloseStage_exprs_append ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 m r₂
    refine ⟨l₁ ++ l₂ ++ l₃, by rw [e₃, e₂, e₁]; simp, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact s₁ e he
      · exact s₂ e he
    · exact s₃ e he

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

/-- **The contraction writes no new fixed scalar beyond `m`** when the scalars of rotations lie below `m`. -/
theorem m2Op_scalars (ops : KitFormOps K Kt letters bank Gen) {m : ℕ} (hm : ∀ R L Q, ops.rotConst R L Q < m) :
    MoveSpecScalars D K' Kt' letters' decs PM .contraction (m2Op ops) m := by
  intro x r r' d _ _ hop e he c a hea
  obtain ⟨l, el, sl⟩ := m2Op_exprs_append ops hm r r' d hop
  rw [el] at he
  rcases List.mem_append.1 he with he | he
  · exact Or.inl he
  · exact Or.inr (sl e he c a hea)

end Clauses

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

attribute [local instance] Classical.propDecidable

theorem idxOf_index_lt {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) : 4 * (2 * l.idxOf a) + 3 < 8 * l.length + 4 := by
  have := List.idxOf_le_length (l := l) (a := a)
  omega

/-- **The scalars of the rotations of the route lie below a fixed bound.** -/
theorem routeRotConst_lt (r : ℕ) (R L : Option ℕ) (Q : Word) :
    (routeFormOps X r).rotConst R L Q < 8 * (rotPairs X).length + 4 := by
  show rotConst X R L Q < _
  unfold rotConst rotPairIdx
  exact idxOf_index_lt _ _

end Route

end SymPlGH.Paper.Section14RecordKit
