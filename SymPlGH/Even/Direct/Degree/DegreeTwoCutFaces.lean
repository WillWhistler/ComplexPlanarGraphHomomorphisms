module

public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesB
public import SymPlGH.Even.Direct.Bigon.BigonTag1FaceChains

/-!
# Faces through a degree-two cut, and the clearing chains at a vertex

See Section 14. After the cut at a degree-two vertex `z` every
dart is read at the first surviving dart of its face (`LiveMap.cutRep`); the anchors of the black darts after the cut
are `degreeTwo_cutAnchors` (DegreeTwoFacesB).

On a written state the black darts at the vertex of a black dart `i`, read in the rotation from `i`, list the legs of
its COPY node read from the root of `i` (`WrittenData.rotDarts`), so the clearing of the stem of `i` with the chain of
a step of a sweep is a chain at the vertex (`WrittenData.chainAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **The black darts at the vertex of a black dart, in the rotation** (for Lemma 14.13): from `i` on, the cyclic
successor being `rot ∘ rot`; the COPY node of the vertex read from the root of `i` lists their roots. -/
theorem WrittenData.rotDarts (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∃ ds : List ℕ, (i :: ds).Nodup ∧
      (∀ k ∈ i :: ds, (i :: ds).formPerm k = M.rot (M.rot k)) ∧
      (∀ k, k ∈ i :: ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex i) ∧
      rotateAt (root i) (legs (M.vertex i)) = (i :: ds).map root := by
  have col := W.coloured
  obtain ⟨ilt,-⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨bs,pbs,hl,fol⟩ := W.copy_rot (M.vertex i) (col.vertex_mem_reps i ilt)
  have hbs : ∀ k ∈ bs, k ∈ M.blackDarts := fun k hk => (List.mem_filter.mp (pbs.subset hk)).1
  have ndbs : bs.Nodup := pbs.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have iIn : i ∈ bs := pbs.symm.subset (List.mem_filter.mpr ⟨hi,by simp⟩)
  obtain ⟨ds,hds⟩ := rotateAt_head iIn
  have rm : rotateAt (root i) (legs (M.vertex i)) = (rotateAt i bs).map root := by
    rw [hl]; exact rotateAt_map (fun a ha c hc e => W.root_inj (hbs a ha) (hbs c hc) e) iIn
  refine ⟨ds,?_,?_,fun k => ?_,by rw [rm,hds]⟩
  · rw [← hds]; exact rotateAt_nodup ndbs
  · rw [← hds]
    intro k hk
    unfold rotateAt at hk ⊢
    rw [List.formPerm_rotate _ ndbs]
    exact fol k (List.mem_rotate.mp hk)
  · rw [← hds]
    unfold rotateAt
    rw [List.mem_rotate]
    refine ⟨fun hk => ⟨hbs k hk,?_⟩,fun ⟨kB,kv⟩ => pbs.symm.subset (List.mem_filter.mpr ⟨kB,by simpa using kv⟩)⟩
    simpa using (List.mem_filter.mp (pbs.subset hk)).2

/-- **The clearing of the stem of a black dart as a chain at its vertex** (for Lemma 14.13): the
clearing chain of a step
`K` of a sweep on the other legs of the COPY node, read from the root of `i`, with the incoming wire `sweepName b K 0`,
on the other black darts at the vertex in the rotation from the dart after `i`. -/
theorem WrittenData.chainAt (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) (b K : ℕ) : ∃ ds : List ℕ,
      ChainAt M root i (sweepName b K 0) (clearChain b K ((rotateAt (root i) (legs (M.vertex i))).tail) 0) ds ∧
      (∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex i ∧ k ≠ i) ∧
      (legs (M.vertex i)).length = ds.length + 1 := by
  obtain ⟨ds,nd,fol,mem,hl⟩ := W.rotDarts hi
  have ndc := List.nodup_cons.mp nd
  have inX : ∀ k ∈ ds, k ∈ M.blackDarts := fun k hk => ((mem k).mp (List.mem_cons_of_mem _ hk)).1
  refine ⟨ds,⟨hi,inX,formPerm_adj nd fol,formPerm_last fol,
    fun a ha c hc e => W.root_inj (inX a ha) (inX c hc) e,ndc.2,?_,clearChain_ndOuts b K _⟩,fun k => ?_,?_⟩
  · simp only [clearChain_fst,hl,List.map_cons,List.tail_cons]
  · constructor
    · intro hk
      obtain ⟨kB,kv⟩ := (mem k).mp (List.mem_cons_of_mem _ hk)
      exact ⟨kB,kv,fun e => ndc.1 (e ▸ hk)⟩
    · rintro ⟨kB,kv,ki⟩
      exact (List.mem_cons.mp ((mem k).mpr ⟨kB,kv⟩)).resolve_left ki
  · have := congrArg List.length hl
    simp only [rotateAt,List.length_rotate,List.length_map,List.length_cons] at this
    exact this

end SymPlGH.Record.Direct
