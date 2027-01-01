module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormFresh

/-!
# The merged tree after one merging or absorption (Lemma 14.8, Lemma 14.23)

When the re-rooted tree of `x` starts with a crossing `k₂` or is a readout leaf `kr`, the normal form of the merged
tree makes one step: the crossing `K₀` by the string of the pieces is merged with `k₂` (`m2Raw_merge_parts`) or
absorbed into `kr` (`m2Raw_absorb_parts`). The crossings, the readout leaves and the program after the step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem collapse_parts (u v : RTree) :
    (RTree.collapse (u.spliceOne ++ v.spliceOne)).crossT = u.crossT ++ v.crossT ∧
      (RTree.collapse (u.spliceOne ++ v.spliceOne)).readoutsKND = u.readoutsKND ++ v.readoutsKND := by
  refine ⟨?_, ?_⟩
  · rw [collapse_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat, List.flatMap_append,
      spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat,
      spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat]
  · rw [collapse_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
      List.flatMap_append,
      spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
      spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat]

/-- **The merging of `K₀` with the crossing at the root of the re-rooted tree of `x`.** -/
theorem m2Raw_merge_parts (K₀ Y : ℕ) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ tx' : RTree}
    (h₁ : (RTree.crossing k₂ p₂ inv₂ c₂).VertexNormal) (h₂ : tx'.VertexNormal) (s : WordProgram × ℕ) :
    ((m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) tx').norm s).1.crossT =
        (s.2, (mergeNodes s.1 Y false p₂ inv₂).1, (mergeNodes s.1 Y false p₂ inv₂).2.1) :: c₂.crossT ++ tx'.crossT ∧
      ((m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) tx').norm s).1.readoutsKND = c₂.readoutsKND ++ tx'.readoutsKND ∧
      ((m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) tx').norm s).2.1 = ((mergeNodes s.1 Y false p₂ inv₂).2.2, s.2 + 1) ∧
      (m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) tx').crossT = (K₀, Y, false) :: (k₂, p₂, inv₂) :: c₂.crossT ++ tx'.crossT ∧
      (m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) tx').readoutsKND = c₂.readoutsKND ++ tx'.readoutsKND := by
  have e : (m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) tx').norm s =
      (RTree.collapse ((RTree.crossOn K₀ Y false (.crossing k₂ p₂ inv₂ c₂) s).1.spliceOne ++ tx'.spliceOne),
        (RTree.crossOn K₀ Y false (.crossing k₂ p₂ inv₂ c₂) s).2.1,
        (RTree.crossOn K₀ Y false (.crossing k₂ p₂ inv₂ c₂) s).2.2) := by
    have hn₁ := RTree.norm_of_vertexNormal h₁ s
    have hc : (RTree.crossing K₀ Y false (.crossing k₂ p₂ inv₂ c₂)).norm s =
        RTree.crossOn K₀ Y false (.crossing k₂ p₂ inv₂ c₂) s := by
      rw [RTree.norm, hn₁]
      simp only [List.nil_append]
    simp only [m2Raw, RTree.norm.eq_1, RForest.norm, hc, RTree.norm_of_vertexNormal h₂, List.append_nil]
  rw [e]
  obtain ⟨hc, hr⟩ := collapse_parts (RTree.crossOn K₀ Y false (.crossing k₂ p₂ inv₂ c₂) s).1 tx'
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [hc]; simp [RTree.crossOn, RTree.crossT]
  · rw [hr]; simp [RTree.crossOn, RTree.readoutsKND]
  · simp [m2Raw, RTree.crossT, RForest.crossT]
  · simp [m2Raw, RTree.readoutsKND, RForest.readoutsKND]

/-- **The absorption of `K₀` into the readout leaf at the root of the re-rooted tree of `x`.** -/
theorem m2Raw_absorb_parts (K₀ Y : ℕ) {kr k z dd : ℕ} {tx' : RTree} (h₂ : tx'.VertexNormal) (s : WordProgram × ℕ) :
    ((m2Raw K₀ Y (.readout kr k z dd) tx').norm s).1.crossT = tx'.crossT ∧
      ((m2Raw K₀ Y (.readout kr k z dd) tx').norm s).1.readoutsKND =
        (s.2, s.1.length + 2, dd + 1) :: tx'.readoutsKND ∧
      ((m2Raw K₀ Y (.readout kr k z dd) tx').norm s).2.1 = (s.1 ++ absorbNodes s.1 Y z false, s.2 + 1) ∧
      (m2Raw K₀ Y (.readout kr k z dd) tx').crossT = (K₀, Y, false) :: tx'.crossT ∧
      (m2Raw K₀ Y (.readout kr k z dd) tx').readoutsKND = (kr, z, dd) :: tx'.readoutsKND := by
  have e : (m2Raw K₀ Y (.readout kr k z dd) tx').norm s =
      (RTree.collapse ((RTree.crossOn K₀ Y false (.readout kr k z dd) s).1.spliceOne ++ tx'.spliceOne),
        (RTree.crossOn K₀ Y false (.readout kr k z dd) s).2.1,
        (RTree.crossOn K₀ Y false (.readout kr k z dd) s).2.2) := by
    simp only [m2Raw, RTree.norm, RForest.norm, RTree.norm_of_vertexNormal h₂, List.append_nil, List.nil_append]
  rw [e]
  obtain ⟨hc, hr⟩ := collapse_parts (RTree.crossOn K₀ Y false (.readout kr k z dd) s).1 tx'
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [hc]; simp [RTree.crossOn, RTree.crossT, RTree.spliceOne]
  · rw [hr]; simp [RTree.crossOn, RTree.readoutsKND]
  · simp [m2Raw, RTree.crossT, RForest.crossT]
  · simp [m2Raw, RTree.readoutsKND, RForest.readoutsKND]

/-- **A crossing kept by the normal form**: over a tree that is no leg ending nowhere, crossing or readout leaf. -/
theorem m2Raw_keep_parts (K₀ Y : ℕ) {tx tx' : RTree} (h₁ : tx.VertexNormal) (h₂ : tx'.VertexNormal)
    (s : WordProgram × ℕ) (hk : RTree.crossOn K₀ Y false tx s = (.crossing K₀ Y false tx, s, [])) :
    ((m2Raw K₀ Y tx tx').norm s).1.crossT = (m2Raw K₀ Y tx tx').crossT ∧
      ((m2Raw K₀ Y tx tx').norm s).1.readoutsKND = (m2Raw K₀ Y tx tx').readoutsKND ∧
      ((m2Raw K₀ Y tx tx').norm s).2.2 = [] := by
  have hn₁ := RTree.norm_of_vertexNormal h₁ s
  have hc : (RTree.crossing K₀ Y false tx).norm s = (.crossing K₀ Y false tx, s, []) := by
    rw [RTree.norm, hn₁]
    simp only [List.nil_append]
    exact hk
  have e : (m2Raw K₀ Y tx tx').norm s =
      (RTree.collapse ((RTree.crossing K₀ Y false tx).spliceOne ++ tx'.spliceOne), s, []) := by
    simp only [m2Raw, RTree.norm.eq_1, RForest.norm, hc, RTree.norm_of_vertexNormal h₂, List.append_nil]
  rw [e]
  obtain ⟨hc', hr'⟩ := collapse_parts (RTree.crossing K₀ Y false tx) tx'
  refine ⟨?_, ?_, rfl⟩
  · rw [hc']; simp [m2Raw, RTree.crossT, RForest.crossT]
  · rw [hr']; simp [m2Raw, RTree.readoutsKND, RForest.readoutsKND]

/-- **A crossing `K₀` kept by the normal form**: the contraction with its cups has the items of the contraction
before the normal form. -/
theorem m2_keep_sameItems {V rs r₁ : Record} {d : ℕ} (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) (hvx : (V.m2Tx d).VertexNormal) (hvx' : (V.m2Tx' d).VertexNormal)
    (hk : RTree.crossOn (2 * V.keyBound) (V.m2Wy d).2 false (V.m2Tx d) ((V.m2Wy d).1, 2 * V.keyBound + 1) =
      (.crossing (2 * V.keyBound) (V.m2Wy d).2 false (V.m2Tx d), ((V.m2Wy d).1, 2 * V.keyBound + 1), [])) :
    Record.SameItems rs r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) (2 * V.keyBound) (V.m2Wy d).2 (V.m2Tx d) (V.m2Tx' d) =
      m2Raw (2 * V.keyBound) (V.m2Wy d).2 (V.m2Tx d) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps]
  have hnf : V.m2Nf d = (m2Raw (2 * V.keyBound) (V.m2Wy d).2 (V.m2Tx d) (V.m2Tx' d)).norm
      ((V.m2Wy d).1, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc, pr, pst⟩ := m2Raw_keep_parts _ _ hvx hvx' _ hk
  have hsteps : V.m2St d = [] := by
    unfold Record.m2St m2Steps; rw [if_neg hps, hnf, pst]
  have hfaces : r₁.faces = rs.faces := by
    rw [hf₁, hfs]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    congr 2
    refine List.map_congr_left fun i _ => ?_
    rw [m2FaceE_eq_of_pieces hps, hsteps]; rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  exact sameItems_of_head hrs hr₁ hst hp he hfaces hfm pc pr

end SymPlGH.Paper.Section14Record
