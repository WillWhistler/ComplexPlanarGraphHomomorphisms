module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewFacts
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch
public import SymPlGH.Paper.Section14RecordMoveM2InvItemsNf
public import SymPlGH.Paper.Section14RecordMoveM2FacesStCases
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFold

/-!
# The contraction with its cups before and after the normal form (Lemma 14.8, Lemma 14.23)

The contraction before the normal form (`m2Subdiv`) and the contraction with its cups (`m2Core`) have the same dart
code, program, expressions, forms, stretches and the same trees but the merged one: the merged tree before its normal
form (`m2Merge`) and its normal form (`m2Nf`). The entries of their faces are the entries before the steps of the
normal form (`Record.m2SubE`) and after them (`Record.m2FaceE`): the steps applied to the entries with both sides of
the crossing `K₀` (`m2FaceE_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace Record

variable (r : Record) (d : ℕ)

/-- **The entries of a face after the contraction, with both sides of the crossing `K₀`**, before the steps. -/
def m2RawE (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  m2Entry (fun j => (faceItems f j).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))
    (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
    (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
    (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 i

/-- **The entries of a face after the contraction, before the steps of the normal form**: without the two sides of
the crossing `K₀` when the interval has no piece. -/
def m2SubE (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  if intervalPieces (r.m2Fz d) = [] then
    m2EntryBare (fun j => (faceItems f j).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))
      (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
      (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
      (intervalItems (r.m2Fz d)) i
  else r.m2RawE d f i

/-- **A face after the contraction, before the steps of the normal form.** -/
def m2SubFace (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))),
    (f.1.filter (r.graph.m2Keep (r.m2z d))).map (r.m2SubE d f),
    if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2)

end Record

variable {r rs r₁ : Record} {d : ℕ}

/-- **The contraction before and after the normal form**: the same fields but the merged tree and the entries. -/
theorem m2Subdiv_fields (hs : m2Subdiv r d = some rs) (h₁ : m2Core r d = some r₁) :
    rs.faces = r.faces.map (r.m2SubFace d) ∧ r₁.faces = r.faces.map (r.m2Face d) ∧
      r₁.program = rs.program ∧ r₁.exprs = rs.exprs ∧ r₁.forms = rs.forms ∧ r₁.graph = rs.graph ∧
      r₁.stretches = rs.stretches ∧ r₁.q = rs.q ∧ ∃ (a : ℕ) (rest : List (ℕ × RTree)),
        rs.vertexTrees = (a, m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d)
          (r.m2Tx' d)) :: rest ∧ r₁.vertexTrees = (a, (r.m2Nf d).1) :: rest := by
  unfold m2Subdiv at hs
  unfold m2Core at h₁
  simp only [Option.some.injEq] at hs h₁
  subst hs h₁
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, _, rfl, rfl⟩

/-- **The entries after the steps of the normal form, with a piece**: the steps applied to the entries before. -/
theorem m2FaceE_eq_of_pieces (hps : intervalPieces (r.m2Fz d) ≠ []) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) :
    r.m2FaceE d f i = fuseSteps (r.m2St d) (r.m2SubE d f i) := by
  unfold Record.m2SubE
  rw [if_neg hps]
  rfl

/-- **The entries after the steps of the normal form**: the steps applied to the entries with both sides of `K₀`. -/
theorem m2FaceE_eq (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) :
    r.m2FaceE d f i = fuseSteps (r.m2St d) (r.m2RawE d f i) := rfl

/-- **The steps without a piece**: the removal of the two sides of `K₀`, then the steps of the normal form. -/
theorem m2St_of_nil (hps : intervalPieces (r.m2Fz d) = []) :
    r.m2St d = .stub (2 * r.keyBound) 0 false :: (r.m2Nf d).2.2 := by
  unfold Record.m2St m2Steps
  rw [if_pos hps]

/-! ## Records that differ in one tree -/

/-- **The trees of two records that differ only in their first vertex tree.** -/
theorem trees_of_head {a : ℕ} {t t' : RTree} {rest : List (ℕ × RTree)} (hrs : rs.vertexTrees = (a, t) :: rest)
    (h₁ : r₁.vertexTrees = (a, t') :: rest) (hst : r₁.stretches = rs.stretches) :
    ∃ X, rs.trees = t :: X ∧ r₁.trees = t' :: X := by
  unfold Record.trees; rw [hrs, h₁, hst]; exact ⟨_, rfl, rfl⟩

/-- **Two records that differ only in a tree with the same crossings and readout leaves**, with the same readings,
have the same items. -/
theorem sameItems_of_head {a : ℕ} {t t' : RTree} {rest : List (ℕ × RTree)} (hrs : rs.vertexTrees = (a, t) :: rest)
    (h₁ : r₁.vertexTrees = (a, t') :: rest) (hst : r₁.stretches = rs.stretches) (hp : r₁.program = rs.program)
    (he : r₁.exprs = rs.exprs) (hf : r₁.faces = rs.faces) (hfm : r₁.forms = rs.forms)
    (hc : t'.crossT = t.crossT) (hr : t'.readoutsKND = t.readoutsKND) : Record.SameItems rs r₁ := by
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs h₁ hst
  have hkn : t'.crossingsKN = t.crossingsKN := by rw [← RTree.crossT_kn, ← RTree.crossT_kn, hc]
  have hki : t'.crossingsKI = t.crossingsKI := by rw [← RTree.crossT_ki, ← RTree.crossT_ki, hc]
  refine ⟨hp, he, hf, hfm, fun x => ?_, fun x => ?_, fun κ => ?_⟩
  · unfold Record.crossingItems; rw [hX, hX₁, List.flatMap_cons, List.flatMap_cons, hkn]
  · unfold Record.readoutItems; rw [hX, hX₁, List.flatMap_cons, List.flatMap_cons, hr]
  · unfold Record.crossingInvs; rw [hX, hX₁, List.flatMap_cons, List.flatMap_cons, hki]

/-- **Two trees in normal form side by side keep their crossings and readout leaves under the normal form.** -/
theorem side_norm_parts {tx tx' : RTree} (h₁ : tx.VertexNormal) (h₂ : tx'.VertexNormal) (s : WordProgram × ℕ) :
    ((RTree.equality (.cons tx (.cons tx' .nil))).norm s).1.crossT = (RTree.equality (.cons tx (.cons tx' .nil))).crossT ∧
    ((RTree.equality (.cons tx (.cons tx' .nil))).norm s).1.readoutsKND =
      (RTree.equality (.cons tx (.cons tx' .nil))).readoutsKND := by
  simp only [RTree.norm, RForest.norm, RTree.norm_of_vertexNormal h₁, RTree.norm_of_vertexNormal h₂, List.append_nil]
  refine ⟨?_, ?_⟩
  · rw [collapse_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat, List.flatMap_append,
      spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat,
      spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat]
    simp [RTree.crossT, RForest.crossT]
  · rw [collapse_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
      List.flatMap_append,
      spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
      spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat]
    simp [RTree.readoutsKND, RForest.readoutsKND]

/-- **The crossing `K₀` over a leg that ends nowhere, beside a tree in normal form**: the normal form drops `K₀`. -/
theorem dead_norm_parts (K₀ Y : ℕ) {tx' : RTree} (h₂ : tx'.VertexNormal) (s : WordProgram × ℕ) :
    ((m2Raw K₀ Y (.equality .nil) tx').norm s).1.crossT = tx'.crossT ∧
    ((m2Raw K₀ Y (.equality .nil) tx').norm s).1.readoutsKND = tx'.readoutsKND ∧
    (m2Raw K₀ Y (.equality .nil) tx').crossT = (K₀, Y, false) :: tx'.crossT ∧
    (m2Raw K₀ Y (.equality .nil) tx').readoutsKND = tx'.readoutsKND := by
  simp only [m2Raw, RTree.norm, RForest.norm, RTree.norm_of_vertexNormal h₂, List.append_nil, RTree.crossOn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [collapse_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat, List.flatMap_append,
      spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat,
      spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat]
    simp [RTree.crossT, RForest.crossT, RTree.collapse]
  · rw [collapse_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
      List.flatMap_append,
      spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
      spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat]
    simp [RTree.readoutsKND, RForest.readoutsKND, RTree.collapse]
  · simp [RTree.crossT, RForest.crossT]
  · simp [RTree.readoutsKND, RForest.readoutsKND]

end SymPlGH.Paper.Section14Record
