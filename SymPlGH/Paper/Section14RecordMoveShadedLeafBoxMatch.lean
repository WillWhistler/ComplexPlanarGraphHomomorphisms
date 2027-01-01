module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxTree
public import SymPlGH.Paper.Section14RecordMoveShadedLeafTrees
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends

/-!
# The closed tree of the shaded doubled leaf matches the state (proof of Lemma 14.23)

The closed tree of the leaf, before its normal form, is the equality tensor of the re-rooted tree of the leaf and its
graft (`closedWith`). Under the naming before the normal form it has the structure of the COPY vertex of the
re-rooted cleaned old tree of the state and of a tree that cleans like the library's graft
(`sl_x_closed_merged`, `sl_y_closed_merged`). So its value at every colour below `q` is the product of the values of
the state's root tree of the leaf and of the graft, and its legs are theirs (`closed_pair_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## A COPY vertex of two trees -/

theorem toCTree_closedWith (ws : WordProgram) (nm : Naming) (t g : RTree) :
    (closedWith t g).toCTree ws nm = .copy (.cons (t.toCTree ws nm) (.cons (g.toCTree ws nm) .nil)) := rfl

/-- **A tree with the structure of the COPY vertex of two trees that clean like a root tree without leaves and like a
graft** has, at every colour below `q`, the product of their values, and their legs. -/
theorem closed_pair_value (Kt : OpenKit) (s : Bool) {x A S T G : CTree}
    (h : CTree.Merged x (.copy (.cons A (.cons S .nil)))) (hA : A.clean = T.stripMarks.clean) (hT : T.leaves = [])
    (hS : S.clean = G.clean) :
    (∀ p < Kt.q, ∀ κ ℓ : ℕ → ℕ, x.val (Kt.strand s) p κ ℓ =
      T.val (Kt.strand s) p κ ℓ * G.val (Kt.strand s) p κ ℓ) ∧ x.legs = T.legs ++ G.legs := by
  have hag := h.agrees Kt s
  have hsm : T.stripMarks = T := by
    unfold CTree.stripMarks
    rw [CTree.substAt_of_not_mem _ _ T (by simp [hT]), CTree.substAt_of_not_mem _ _ T (by simp [hT])]
  rw [hsm] at hA
  refine ⟨fun p hp κ ℓ => ?_, ?_⟩
  · rw [← hag.2.2 p hp κ ℓ]
    simp only [CTree.val, CForest.val, mul_one]
    have e₁ : A.val (Kt.strand s) p κ ℓ = T.val (Kt.strand s) p κ ℓ := by
      rw [← CTree.val_clean (Kt.strand s) A p hp, hA, CTree.val_clean (Kt.strand s) T p hp]
    have e₂ : S.val (Kt.strand s) p κ ℓ = G.val (Kt.strand s) p κ ℓ := by
      rw [← CTree.val_clean (Kt.strand s) S p hp, hS, CTree.val_clean (Kt.strand s) G p hp]
    rw [e₁, e₂]
  · rw [CTree.legs_eq_items, ← hag.1]
    have i₁ : A.items = T.items := by rw [← CTree.items_clean A, hA, CTree.items_clean]
    have i₂ : S.items = G.items := by rw [← CTree.items_clean S, hS, CTree.items_clean]
    simp only [CTree.items, CForest.items, i₁, i₂, List.append_nil, List.filterMap_append,
      ← CTree.legs_eq_items]

/-! ## The closed tree of the leaf before its normal form -/

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ}

/-- **The closed tree at `x` has the structure of the COPY vertex of the re-rooted cleaned old tree and a tree that
cleans like the library's graft at `P_x`**, under the naming before the normal forms. -/
theorem sl_x_closed_merged (hI : RunInv K r) (hc : r.graph.slClosedX d = true) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (X₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames) :
    ∃ Sx, Sx.clean = (sbXg Kt FJ FI zpx zLx).clean ∧ CTree.StripsFull Sx ∧
      CTree.Merged ((r.slTx d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy))
        (.copy (.cons (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
          (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))) (.cons Sx .nil))) := by
  obtain ⟨Sx, hSm, hSc, hSs⟩ := H.xg_merged
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hA := sb_pre_merged (d := d) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) H.backward more
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
    (Record.fine_vertex hI _) X₀ hX hdis hroot
  rw [← e₀] at hA
  refine ⟨Sx, hSc, hSs, ?_⟩
  simp only [Record.slTx, hc, if_true, toCTree_closedWith]
  exact .copy _ _ (.cons _ _ _ _ hA (.cons _ _ _ _ hSm .nil))

/-- The closed tree at `y` is fine for the program and the fresh key of the normal form at `x`. -/
theorem sl_pre_y_closed_fine (hI : RunInv K r) :
    (closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg).Fine
      (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  obtain ⟨hextP, hBLL, -, hextL⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hv : (r.sbParts d).vy.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hy : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
    refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
    · intro κ hκ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
      have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
      omega
    · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
        (by omega)
  exact closedWith_fine (hv.mono' hI.backward hextP (by omega)) (hy.mono' hBL hextL (le_refl _))

/-- **The closed tree at `y` has the structure of the COPY vertex of the re-rooted cleaned old tree and a tree that
cleans like the library's graft at `Q_y`**, under the program and the naming of the normal form at `x`. -/
theorem sl_y_closed_merged (hI : RunInv K r) (hc : r.graph.slClosedY d = true) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (Y₀ : CTree)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames) :
    ∃ Sy, Sy.clean = (sbYg Kt FJ FI zpy zLy).clean ∧ CTree.StripsFull Sy ∧
      CTree.Merged ((r.slTy d).toCTree (r.slParts d).nx.2.1.1
          (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)))
        (.copy (.cons (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
          (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))) (.cons Sy .nil))) := by
  obtain ⟨Sy, hSm, hSc, hSs⟩ := H.yg_merged
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hA := sb_pre_merged (d := d) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) H.backward more
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
    (Record.fine_vertex hI _) Y₀ hY hdis hroot
  rw [← e₀] at hA
  refine ⟨Sy, hSc, hSs, ?_⟩
  have hf₀ := sl_pre_y_closed_fine (d := d) hI
  have hokx := Record.sl_norm_x hI d Kt false
  simp only [Record.slTy, hc, if_true]
  rw [hokx.toCTree (Record.sb_sLL_spec hI d).2.1 hf₀.1 hf₀.2.1, toCTree_closedWith]
  exact .copy _ _ (.cons _ _ _ _ hA (.cons _ _ _ _ hSm .nil))

end SymPlGH.Paper.Section14Record
