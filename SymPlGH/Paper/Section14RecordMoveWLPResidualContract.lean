module

public import SymPlGH.Paper.Section14RecordMoveWLPResidualShape
public import SymPlGH.Paper.Section14RecordMoveM2Bounds
public import SymPlGH.Paper.Section14RecordMoveM2Applies

/-!
# The contraction of the second new vertex after the move (Lemma 14.8, Lemma 14.11, Lemma 14.23)

After the subdivision of the edge of `j` (with the darts `n, …, n + 3` of the two new vertices) and the move at the
unshaded doubled leaf at `i`, the second new vertex has two darts and two distinct neighbours, the first new vertex and
the vertex of `b = R j`: the contraction applies at its dart `q₂` (`applies_wlpSubZ`). The contraction writes at most
two program nodes for each item and three for each node of the trees, with four more, and eighteen expressions for each
node of the trees with thirteen more (`M2Run.m2Op_budget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The budget of the contraction -/

section Budget

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- **The budget of the contraction**: at most two program nodes for each item of the readings and three for each
node of the trees, with four more, and at most eighteen expressions for each node of the trees, with thirteen
more. -/
theorem M2Run.m2Op_budget {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (h : m2Op ops r d = some r') :
    r'.programNodes ≤ r.programNodes + 2 * r.items + 3 * r.treeNodes + 4 ∧
      r'.exprNodes ≤ r.exprNodes + 18 * r.treeNodes + 13 := by
  have hit := m2RotItems_length_le r d
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  have hA := m2RotStage_agree ops r d
  have p₁ := m2RotStage_programNodes_le ops r d
  have x₁ := m2RotStage_exprNodes_le ops r d
  set r₁ := m2RotStage ops r d with hr₁
  have hT₁ : r₁.treeNodes = r.treeNodes := by unfold Record.treeNodes; rw [hA.vertexTrees, hA.stretches]
  obtain ⟨p₃, x₃⟩ := m2CloseStage_programNodes_le (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  have hn₁ := rerootAt_vnormal (B := r.keyBound) (hI.normal.1 _ (SymPlGH.Paper.Section14Record.treeAt_mem hx))
    (R.corner_in_ra hu)
  have hn₂ := rerootAt_vnormal (B := r.keyBound) (hI.normal.1 _ (SymPlGH.Paper.Section14Record.treeAt_mem hx'))
    (R.corner_in_rc hu)
  rw [← hA.rerootAt, ← hA.keyBound, ← hA.m2Ra d] at hn₁
  rw [← hA.rerootAt, ← hA.keyBound, ← hA.m2z d, ← hA.graph] at hn₂
  obtain ⟨more₁, hm₁⟩ := hA.program
  have hps : ∀ x ∈ intervalPieces (r₁.m2Interval (r₁.m2z d)), x.1 < r₁.program.length := by
    intro x hx
    rw [hA.m2Interval, hA.m2z] at hx
    have := m2Pieces_below (d := d) hI.toCore x hx
    rw [hm₁, List.length_append]; omega
  have hbc : r.graph.R (r.m2z d) ≠ r.graph.L (r.m2z d) := by
    have hbl : st.C.faceColour (st.S.left R.x₀) = true := R.black
    obtain ⟨hnd4, -⟩ := m2_darts_distinct st.C R.move hbl
    rw [← R.hx, ← enum_right r.graph R.e R.hR, ← enum_left r.graph R.e R.hL]
    intro e
    have hne : st.S.right R.x₀ ≠ st.S.left R.x₀ := by
      intro e'; rw [e'] at hnd4; simp at hnd4
    exact hne (R.e.injective (Fin.ext e))
  have hN : (intervalPieces (r₁.m2Interval (r₁.m2z d))).length +
      dualCount (intervalPieces (r₁.m2Interval (r₁.m2z d))) ≤ 3 * r.treeNodes := by
    rw [hA.m2Interval, hA.m2z]
    have := intervalPieces_le (r.m2Interval (r.m2z d))
    have := m2Interval_nodes_le r (r.m2z d) hI.stretchesKeyed.1 hbc
    omega
  have p₂ := m2Core_program_le_of h₂ (m2RotStage_backward ops hI) hn₁ hn₂ hps hN
  have x₂ := m2Core_exprs_le h₂
  rw [hT₁] at x₂
  constructor <;> omega

end Budget

/-! ## The contraction applies at the second new vertex -/

section Applies

variable {r : Record} {i j : ℕ} (h : r.SubAway i j) (c : ℕ)
include h

/-- The new darts survive the move at the leaf. -/
theorem Record.SubAway.keep_new (k : ℕ) :
    (r.subdivide j c).graph.leafKeep i (r.graph.count + k) = true := by
  rw [h.leafKeep_eq c]
  have := h.dart
  have := h.fromMap.L_lt _ h.dart
  have := h.fromMap.R_lt _ h.dart
  have := h.fromMap.R_lt _ (h.fromMap.L_lt _ h.dart)
  unfold DartCode.leafKeep DartCode.leafGone
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- The dart `b` paired with `j` survives the move at the leaf. -/
theorem Record.SubAway.keep_b : (r.subdivide j c).graph.leafKeep i (r.graph.R j) = true := by
  rw [h.leafKeep_eq c]
  unfold DartCode.leafKeep DartCode.leafGone
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨fun e => h.i_b e.symm, fun e => h.L_b e.symm⟩, fun e => h.R_b e.symm⟩, fun e => h.RL_b e.symm⟩

theorem Record.SubAway.leafLeft_new (k : ℕ) (hk : k < 4) :
    (r.subdivide j c).graph.leafLeft i (r.graph.count + k) = r.graph.count + [1, 0, 3, 2].getD k 0 := by
  unfold DartCode.leafLeft
  rw [h.L_new c k hk, if_neg]
  rw [h.R_eq c h.dart h.i_j h.i_b]
  have := h.fromMap.R_lt _ h.dart
  omega

theorem Record.SubAway.R_new3 : (r.subdivide j c).graph.R (r.graph.count + 3) = r.graph.R j := by
  show (r.subdivide j c).graph.right.getD _ 0 = _
  rw [sub_right_getD, if_neg (by omega), show r.graph.count + 3 - r.graph.count = 3 by omega]
  rfl

theorem Record.SubAway.R_new2 : (r.subdivide j c).graph.R (r.graph.count + 2) = r.graph.count + 1 := by
  show (r.subdivide j c).graph.right.getD _ 0 = _
  rw [sub_right_getD, if_neg (by omega), show r.graph.count + 2 - r.graph.count = 2 by omega]
  rfl

/-- The rotation after the move at the rank of a new dart. -/
theorem Record.SubAway.leafGraph_L_new (k : ℕ) (hk : k < 4) :
    ((r.subdivide j c).graph.leafGraph i).L ((r.subdivide j c).graph.leafRank i (r.graph.count + k)) =
      (r.subdivide j c).graph.leafRank i (r.graph.count + [1, 0, 3, 2].getD k 0) := by
  have := DartCode.restrict_getD (r.subdivide j c).graph ((r.subdivide j c).graph.leafKeep i)
    ((r.subdivide j c).graph.leafLeft i) (r.subdivide j c).graph.R (i := r.graph.count + k)
    (show r.graph.count + k < r.graph.count + 4 by omega) (h.keep_new c k)
  rw [h.leafLeft_new c k hk] at this
  exact this.1

/-- The pairing after the move at the rank of a surviving dart. -/
theorem Record.SubAway.leafGraph_R {x : ℕ} (hx : x < r.graph.count + 4)
    (hk : (r.subdivide j c).graph.leafKeep i x = true) :
    ((r.subdivide j c).graph.leafGraph i).R ((r.subdivide j c).graph.leafRank i x) =
      (r.subdivide j c).graph.leafRank i ((r.subdivide j c).graph.R x) :=
  (DartCode.restrict_getD (r.subdivide j c).graph ((r.subdivide j c).graph.leafKeep i)
    ((r.subdivide j c).graph.leafLeft i) (r.subdivide j c).graph.R (i := x) hx hk).2.1

theorem Record.SubAway.rank_inj {x y : ℕ} (hx : (r.subdivide j c).graph.leafKeep i x = true)
    (hy : (r.subdivide j c).graph.leafKeep i y = true)
    (e : (r.subdivide j c).graph.leafRank i x = (r.subdivide j c).graph.leafRank i y) : x = y :=
  rankBelow_injective _ hx hy e

/-- **The contraction applies at the second new vertex after the move**: at the dart `q₂`, numbered after the move,
of a record with the dart code after the move that describes a state. -/
theorem Record.SubAway.applies_contraction {Kt : OpenKit} {K : RecordKit} {r₃ : Record} {nm : Naming}
    {E : Type} [Fintype E] [DecidableEq E] {e : E ≃ Fin r₃.graph.count} {Z : OState E}
    (hg : r₃.graph = (r.subdivide j c).graph.leafGraph i) (hD : DenotesE Kt K r₃ nm e Z) :
    Applies r₃ .contraction ((r.subdivide j c).graph.leafRank i (r.graph.count + 3)) := by
  set G := (r.subdivide j c).graph with hG
  set n := r.graph.count
  have hL : ∀ k < 4, r₃.graph.L (G.leafRank i (n + k)) = G.leafRank i (n + [1, 0, 3, 2].getD k 0) := by
    intro k hk; rw [hg]; exact h.leafGraph_L_new c k hk
  have hR3 : r₃.graph.R (G.leafRank i (n + 3)) = G.leafRank i (r.graph.R j) := by
    rw [hg, h.leafGraph_R c (by omega) (h.keep_new c 3), h.R_new3 c]
  have hR2 : r₃.graph.R (G.leafRank i (n + 2)) = G.leafRank i (n + 1) := by
    rw [hg, h.leafGraph_R c (by omega) (h.keep_new c 2), h.R_new2 c]
  have hlt : ∀ x, x < n + 4 → G.leafKeep i x = true → G.leafRank i x < r₃.graph.count := by
    intro x hx hk
    rw [hg]
    exact rankBelow_lt _ (show x < G.count from hx) hk
  have hL0 : r₃.graph.L (G.leafRank i (n + 0)) = G.leafRank i (n + 1) := hL 0 (by omega)
  have hL1 : r₃.graph.L (G.leafRank i (n + 1)) = G.leafRank i (n + 0) := hL 1 (by omega)
  have hL2 : r₃.graph.L (G.leafRank i (n + 2)) = G.leafRank i (n + 3) := hL 2 (by omega)
  have hL3 : r₃.graph.L (G.leafRank i (n + 3)) = G.leafRank i (n + 2) := hL 3 (by omega)
  have hb := h.b_lt
  have kb := h.keep_b c
  have kn := h.keep_new c
  refine ⟨hlt _ (by omega) (kn 3), ?_, ?_, ?_⟩
  · rw [hL3, hL2]
  · rw [hL3]
    intro e'
    have := h.rank_inj c (kn 2) (kn 3) e'
    omega
  · rw [hR3, hL3]
    show ¬ r₃.graph.SameCycle r₃.graph.L _ (r₃.graph.R (G.leafRank i (n + 2)))
    rw [hR2]
    intro hsc
    -- the state reading of the code
    have hx : ∀ y (hy : y < r₃.graph.count), (e (e.symm ⟨y, hy⟩)).val = y := fun y hy => by simp
    have hLe : ∀ z, r₃.graph.L (e z).val = (e (Z.S.left z)).val := fun z => (hD.2.1.1 z).symm
    set x₀ := e.symm ⟨G.leafRank i (n + 0), hlt _ (by omega) (kn 0)⟩
    set x₁ := e.symm ⟨G.leafRank i (n + 1), hlt _ (by omega) (kn 1)⟩
    set xb := e.symm ⟨G.leafRank i (r.graph.R j), hlt _ (by omega) kb⟩
    have ex₀ : (e x₀).val = G.leafRank i (n + 0) := hx _ _
    have ex₁ : (e x₁).val = G.leafRank i (n + 1) := hx _ _
    have exb : (e xb).val = G.leafRank i (r.graph.R j) := hx _ _
    have inj : ∀ a b : E, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
    have l₁ : Z.S.left x₁ = x₀ := inj _ _ (by rw [← hLe, ex₁, hL1, ex₀])
    have l₀ : Z.S.left x₀ = x₁ := inj _ _ (by rw [← hLe, ex₀, hL0, ex₁])
    have hb₀ : xb ≠ x₀ := fun e' => by
      have := h.rank_inj c kb (kn 0) (by rw [← exb, ← ex₀, e'])
      omega
    have hb₁ : xb ≠ x₁ := fun e' => by
      have := h.rank_inj c kb (kn 1) (by rw [← exb, ← ex₁, e'])
      omega
    have stay : ∀ k : ℕ, (Z.S.left ^ k) xb ≠ x₀ ∧ (Z.S.left ^ k) xb ≠ x₁ := by
      intro k
      induction k with
      | zero => exact ⟨hb₀, hb₁⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        refine ⟨fun e' => ih.2 (Z.S.left.injective (e'.trans l₁.symm)),
          fun e' => ih.1 (Z.S.left.injective (e'.trans l₀.symm))⟩
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hsc
    rw [beq_iff_eq, ← exb, iterate_read' e (fun z => hLe z) k xb, ← ex₁] at hk
    exact (stay k).2 (inj _ _ hk)

end Applies

end SymPlGH.Paper.Section14Record
