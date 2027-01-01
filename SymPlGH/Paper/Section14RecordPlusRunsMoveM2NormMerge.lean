module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormBridge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorbRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFields

/-!
# The merging or the absorption of `K₀` keeps the invariant of the expansion (Lemma 14.8, Lemma 14.23)

The contraction before its normal form (`m2Subdiv`) is described by the state of its trees (`Record.m2NormState`): their
crossings and readout leaves, the program before the step and the fresh key `2B + 1`. When the re-rooted tree of `x`
starts with a crossing, the one step of the normal form merges `K₀` with it; when it is a readout leaf, the step
absorbs `K₀` into it. Where the sides stand in groups in every entry and the state keeps what the steps need
(`Record.StepInv`), the step is a merging (`mergeItems_of_step`) or an absorption (`absorbItems_of_step`) on the
records with the crossings of the states, and the record after it has the items of the contraction with its cups
(`m2_merge_plusInv`, `m2_absorb_plusInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The state of the trees of the contraction before its normal form**: their crossings and readout leaves, no
contour, the program with the string of the pieces and the fresh key `2B + 1`. -/
def Record.m2NormState (V rs : Record) (d : ℕ) : NState :=
  ⟨rs.trees.flatMap RTree.crossT, rs.trees.flatMap RTree.readoutsKND, [], (V.m2Wy d).1, 2 * V.keyBound + 1⟩

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

theorem crossingItems_eq (r : Record) :
    Record.crossingItems r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
  unfold Record.crossingItems
  rw [List.map_flatMap]
  simp only [RTree.crossT_kn]

theorem crossingInvs_eq (r : Record) :
    Record.crossingInvs r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
  unfold Record.crossingInvs
  rw [List.map_flatMap]
  simp only [RTree.crossT_ki]

/-- **A record and the record with the crossings and readout leaves of its trees** have the same items. -/
theorem sameItems_withState (rs : Record) (σ : NState) (hc : σ.cross = rs.trees.flatMap RTree.crossT)
    (hr : σ.reads = rs.trees.flatMap RTree.readoutsKND) : Record.SameItems rs (rs.withState σ rs.faces) := by
  refine ⟨rfl, rfl, rfl, rfl, fun x => ?_, fun x => ?_, fun κ => ?_⟩
  · rw [Record.withState_cross, hc, crossingItems_eq]
  · rw [Record.withState_reads, hr]; rfl
  · rw [Record.withState_invs, hc, crossingInvs_eq]

/-- **A record with the crossings and readout leaves of the trees of another**, and its readings, has its items. -/
theorem sameItems_of_state (R r₁ : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ))
    (hp : r₁.program = R.program) (he : r₁.exprs = R.exprs) (hf : r₁.faces = L) (hfm : r₁.forms = R.forms)
    (hc : σ.cross = r₁.trees.flatMap RTree.crossT) (hr : σ.reads = r₁.trees.flatMap RTree.readoutsKND) :
    Record.SameItems (R.withState σ L) r₁ := by
  refine ⟨hp, he, hf, hfm, fun x => ?_, fun x => ?_, fun κ => ?_⟩
  · rw [Record.withState_cross, hc, crossingItems_eq]
  · rw [Record.withState_reads, hr]; rfl
  · rw [Record.withState_invs, hc, crossingInvs_eq]

variable {V rs r₁ : Record} {d : ℕ}

theorem filter_keys_self {l : List (ℕ × ℕ × Bool)} {P : ℕ × ℕ × Bool → Bool} (h : ∀ c ∈ l, P c = true) :
    l.filter P = l := List.filter_eq_self.mpr h

/-! ## The merging -/

/-- **The merging of `K₀` with the crossing at the root of the re-rooted tree of `x` keeps the invariant of the
expansion**, where the state keeps what the steps need and the sides stand in groups. -/
theorem m2_merge_plusInv (hF : Cat.FlatCat) (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree}
    (htx : V.m2Tx d = .crossing k₂ p₂ inv₂ c₂) (hvx : (V.m2Tx d).VertexNormal) (hvx' : (V.m2Tx' d).VertexNormal)
    (hI : Record.StepInv Cat K rs (Record.m2NormState V rs d) rs.faces)
    (hseg : ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, MergeSegs (2 * V.keyBound) k₂ (V.m2Wy d).2 p₂ its)
    (hP : PlusInv Cat K rs) : PlusInv Cat K r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  set ws := (V.m2Wy d).1 with hws
  rw [htx] at hvx
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) =
      m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) (V.m2Tx' d)).norm (ws, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc₁, pr₁, pw, pc₀, pr₀⟩ := m2Raw_merge_parts K₀ Y hvx hvx' (ws, 2 * V.keyBound + 1)
  set x := TStep.merge (2 * V.keyBound + 1) K₀ k₂ Y false p₂ inv₂ ws with hx
  have hsteps : V.m2St d = [x.step] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y hvx hvx' _).2]
    rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  set σ := Record.m2NormState V rs d with hσ
  have hcross : σ.cross = (K₀, Y, false) :: (k₂, p₂, inv₂) :: (c₂.crossT ++ (V.m2Tx' d).crossT ++
      X.flatMap RTree.crossT) := by
    show rs.trees.flatMap RTree.crossT = _
    rw [hX, List.flatMap_cons, pc₀]; simp
  have hnd := hI.crossNd
  rw [hcross] at hnd
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hne, hK₀rest⟩, hk₂rest, -⟩ := hnd
  have hp' : x.Pre σ := ⟨rfl, rfl, hne, by rw [hcross]; exact List.mem_cons_self,
    by rw [hcross]; exact List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], rfl, by simp⟩⟩
  have hpre : ∃ more, rs.program = (mergeNodes ws Y false p₂ inv₂).2.2 ++ more :=
    ⟨[], by rw [m2Subdiv_program hs, hnf, pw, List.append_nil]⟩
  have M := mergeItems_of_step hF hI hp' hpre hseg
  have hV₀ : PlusInv Cat K (rs.withState σ rs.faces) := plusInv_sameItems Cat K (sameItems_withState rs σ rfl rfl) hP
  have hV₁ := plusInv_merge Cat K M hV₀
  refine plusInv_sameItems Cat K (sameItems_of_state rs r₁ _ _ hp he ?_ hfm ?_ ?_) hV₁
  · rw [hf₁, hfs]
    unfold stepFaces
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    simp only [Function.comp, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  · show (_ :: σ.cross.filter _) = _
    rw [hX₁, List.flatMap_cons, pc₁, hcross]
    simp only [List.filter_cons]
    have key : ∀ c ∈ c₂.crossT ++ (V.m2Tx' d).crossT ++ X.flatMap RTree.crossT, c.1 ≠ K₀ ∧ c.1 ≠ k₂ :=
      fun c hc => ⟨fun e => hK₀rest (e ▸ List.mem_map_of_mem hc), fun e => hk₂rest (e ▸ List.mem_map_of_mem hc)⟩
    simp [hne]
    rw [List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2]),
      List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2]),
      List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2])]
  · show σ.reads = _
    show rs.trees.flatMap RTree.readoutsKND = _
    rw [hX, hX₁, List.flatMap_cons, List.flatMap_cons, pr₀, pr₁]

/-! ## The absorption -/

/-- **The absorption of `K₀` into the readout leaf at the root of the re-rooted tree of `x` keeps the invariant of
the expansion**, where the state keeps what the steps need and the sides stand in groups. -/
theorem m2_absorb_plusInv (hF : Cat.FlatCat) (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) {kr k z dd : ℕ}
    (htx : V.m2Tx d = .readout kr k z dd) (hvx' : (V.m2Tx' d).VertexNormal)
    (hI : Record.StepInv Cat K rs (Record.m2NormState V rs d) rs.faces)
    (hseg : ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, AbsorbSegs (2 * V.keyBound) kr (V.m2Wy d).2 z its)
    (hP : PlusInv Cat K rs) : PlusInv Cat K r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  set ws := (V.m2Wy d).1 with hws
  have hvx : (RTree.readout kr k z dd).VertexNormal := Or.inl trivial
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) =
      m2Raw K₀ Y (.readout kr k z dd) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.readout kr k z dd) (V.m2Tx' d)).norm (ws, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc₁, pr₁, pw, pc₀, pr₀⟩ := m2Raw_absorb_parts K₀ Y (k := k) (kr := kr) (z := z) (dd := dd) hvx'
    (ws, 2 * V.keyBound + 1)
  set x := TStep.absorb (2 * V.keyBound + 1) K₀ kr Y false z dd ws with hx
  have hsteps : V.m2St d = [x.step] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y hvx hvx' _).2]
    rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  set σ := Record.m2NormState V rs d with hσ
  have hcross : σ.cross = (K₀, Y, false) :: ((V.m2Tx' d).crossT ++ X.flatMap RTree.crossT) := by
    show rs.trees.flatMap RTree.crossT = _
    rw [hX, List.flatMap_cons, pc₀]; simp
  have hreads : σ.reads = (kr, z, dd) :: ((V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND) := by
    show rs.trees.flatMap RTree.readoutsKND = _
    rw [hX, List.flatMap_cons, pr₀]; simp
  have hK₀c : K₀ ∉ ((V.m2Tx' d).crossT ++ X.flatMap RTree.crossT).map Prod.fst := by
    have h := hI.crossNd
    rw [hcross, List.map_cons, List.nodup_cons] at h
    exact h.1
  have hkr : kr ∉ ((V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND).map Prod.fst := by
    have h := hI.readNd
    rw [hreads, List.map_cons, List.nodup_cons] at h
    exact h.1
  have hp' : x.Pre σ := ⟨rfl, rfl, by rw [hcross]; exact List.mem_cons_self,
    by rw [hreads]; exact List.mem_cons_self, ⟨[], rfl, by simp⟩⟩
  have hpre : ∃ more, rs.program = (ws ++ absorbNodes ws Y z false) ++ more :=
    ⟨[], by rw [m2Subdiv_program hs, hnf, pw, List.append_nil]⟩
  have M := absorbItems_of_step hF hI hp' hpre hseg
  have hV₀ : PlusInv Cat K (rs.withState σ rs.faces) := plusInv_sameItems Cat K (sameItems_withState rs σ rfl rfl) hP
  have hV₁ := plusInv_absorb Cat K M hV₀
  refine plusInv_sameItems Cat K (sameItems_of_state rs r₁ _ _ hp he ?_ hfm ?_ ?_) hV₁
  · rw [hf₁, hfs]
    unfold stepFaces
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    simp only [Function.comp, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  · show σ.cross.filter _ = _
    rw [hX₁, List.flatMap_cons, pc₁, hcross]
    have key : ∀ c ∈ (V.m2Tx' d).crossT ++ X.flatMap RTree.crossT, c.1 ≠ K₀ :=
      fun c hc e => hK₀c (e ▸ List.mem_map_of_mem hc)
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.mpr (fun c hc => by simp [key c hc])
  · show (_ :: σ.reads.filter _) = _
    rw [hX₁, List.flatMap_cons, pr₁, hreads]
    have key : ∀ c ∈ (V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND, c.1 ≠ kr :=
      fun c hc e => hkr (e ▸ List.mem_map_of_mem hc)
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
    rw [List.filter_eq_self.mpr (fun c hc => by simp [key c hc])]

end SymPlGH.Paper.Section14Record
