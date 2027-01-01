module

public import SymPlGH.Even.Direct.Leaf.LeafNextLeaves
public import SymPlGH.Even.Direct.Bigon.BigonNextPaths

/-!
# The host paths after the black leaf petal

See Section 14. The leaves slid to the bare corner `ay` form a host path
from the renamed host ribbon after the two-leg COPY node of `ay` to the host ribbon read by `ay` (`sweepSlidU2_path`).
After the merge of that COPY node they continue the host path of `pair (rot e)`, the black dart before `ay`, into
`ay`; every other corner keeps its host path (`tag2_paths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The leaves slid to the hub form a host path** from the renamed host ribbon `U.bin` to `U.bin`. -/
theorem sweepSlidU2_path (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide),
    (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) →
    HostPath (sweepTrackName2 s base n k fs U V U.bin) (sweepSlidU2 s base n k fs U V) U.bin
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, hU => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName2,sweepSlidU2,hf,↓reduceIte,Equiv.swap_apply_right]
        refine ⟨rfl,?_⟩
        exact sweepSlidU2_path s base n (k+1) rest _ V (fun k' h => hU k' (by omega))
      · simp only [sweepTrackName2,sweepSlidU2,hf,↓reduceIte]
        exact sweepSlidU2_path s base n (k+2) _ U _ (fun k' h => hU k' (by omega))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The host paths after the black leaf petal** (Section 14): every corner of the live map after the cut
writes a host path through its fringe leaves to the host ribbon read by the corner of its face successor. -/
theorem tag2_paths (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, HostPath (hostName (M'.name k)) (fringePetal M hostIn legs root stem fringe d b k)
      (hostInPetal M hostIn legs root stem fringe d b (M'.face k)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨ee,elt,eb,fe,-,rlt,-,-,-⟩ := bl.facts col sh
  obtain ⟨-,inB,-,-,-,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨pyB,-,-,fpy⟩ := T.tag2_py M m hostIn legs physical old root stem fringe W d bl hub
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d bl.lt,bl.black]; rfl
  have rdw : M.black (M.rot d) = false := by rw [col.black_rot d bl.lt,bl.black]; rfl
  have ndS : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e' => by
    have := sweepName_ge b k j; omega
  have hinay : hostIn (M.rot (M.rot (M.face d))) < b := by
    have c : M.cornerOf T.L hostIn (M.rot (M.rot (M.face d))) ∈ m.2.2 := W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem ayB)))))
    exact hb _ (W.wf.ports _ c (hostIn (M.rot (M.rot (M.face d))),false) (by simp [LiveMap.cornerOf,cornerNode]))
  -- the face successor is injective on the darts
  have faceInj : ∀ i j, i < M.count → j < M.count → M.face i = M.face j → i = j := fun i j hi hj e => by
    have h := col.rotInj _ (col.pairLt i hi) _ (col.pairLt j hj) e
    calc i = M.pair (M.pair i) := (col.pairPair i hi).symm
      _ = M.pair (M.pair j) := by rw [h]
      _ = j := col.pairPair j hj
  intro k hk
  obtain ⟨klt,oB,od,oe⟩ := tag2_survivor col sh bl step hk
  unfold srcA at oB od oe
  have oS := step.getD_mem k klt
  have olt := ((M.mem_blackDarts _).mp oB).1
  have ob := ((M.mem_blackDarts _).mp oB).2
  rw [step.name k klt]
  -- the face successor after the cut
  have fo : M'.face k = (dartCrosswalk M.count (M.vertexErased d)).idxOf
      (M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) := by
    have := blackLeaf_cut_face col sh bl step oS ob
    rwa [step.idxOf_getD ndS k klt] at this
  have foB : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ∈ M.blackDarts :=
    (M.mem_blackDarts _).mpr ⟨col.face_lt _ olt,by rw [col.blackFace _ olt,ob]⟩
  have foS : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ∈
      dartCrosswalk M.count (M.vertexErased d) := by
    refine mem_dartCrosswalk.mpr ⟨col.face_lt _ olt,fun h => ?_⟩
    rcases (mem_vertexErased M d _).mp h with h | h | h | h
    · exact oe (faceInj _ _ olt elt (h.trans fe.symm))
    · have := (M.mem_blackDarts _).mp foB; rw [h,rdw] at this; exact absurd this.2 (by simp)
    · have := (M.mem_blackDarts _).mp foB; rw [h,pdw] at this; exact absurd this.2 (by simp)
    · exact od (faceInj _ _ olt bl.lt (h.trans ee.symm))
  rw [fo]
  show HostPath (hostName (M.name ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)))
    (tag2Fringe M hostIn legs root stem fringe d b ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))
    (tag2HostIn M hostIn legs root stem fringe d b ((dartCrosswalk M.count (M.vertexErased d)).getD
      ((dartCrosswalk M.count (M.vertexErased d)).idxOf
        (M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))) 0))
  rw [getD_idxOf foS]
  generalize (dartCrosswalk M.count (M.vertexErased d)).getD k 0 = o at oB od oe olt ob
  unfold tag2Fringe
  by_cases hpy : o = M.pair (M.rot (M.face d))
  · -- the dart before `ay`: its leaves, then the slid leaves renamed by the merge
    rw [ite_eq_left_iff.mpr fun h => absurd hpy h]
    have fa : M.face o = M.rot (M.rot (M.face d)) := by rw [hpy,fpy]
    rw [fa]
    have p₁ := W.paths o oB
    rw [fa] at p₁
    refine hostPath_append _ _ _ _ _ p₁ ?_
    set τ := tag2Track M hostIn legs root stem fringe d b with hτ
    have binF : ∀ k', 8 ≤ k' → (tag1SideY M legs root stem d b).bin ≠ sweepName b k' 1 := fun k' hk e => by
      have := (sweepName_injective b e).1; omega
    have p₂ := hostPath_renameAll (tag2Merge M hostIn legs root stem fringe d b) _ _ _
      (sweepSlidU2_path (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        binF)
    have fy : τ (hostIn (M.rot (M.rot (M.face d)))) = hostIn (M.rot (M.rot (M.face d))) :=
      tag2_rename_below M fringe hostIn legs root stem d b _ hinay
    have st : tag2Merge M hostIn legs root stem fringe d b (τ (sweepName b 0 4)) =
        hostIn (M.rot (M.rot (M.face d))) := by
      unfold tag2Merge; rw [mergeRename_one,ite_eq_left rfl]; exact fy
    have hS : tag2SlidU M hostIn legs root stem fringe d b = [] ↔ τ (sweepName b 0 4) = sweepName b 0 4 :=
      (sweepTrackName2_bin _ b _ 8 _ _ _ binF).symm
    have endE : tag2Merge M hostIn legs root stem fringe d b (sweepName b 0 4) =
        tag2HostIn M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) := by
      unfold tag2HostIn
      by_cases hs : tag2SlidU M hostIn legs root stem fringe d b = []
      · rw [ite_eq_right_iff.mpr fun h => absurd hs h.2]
        have e4 := hS.mp hs
        rw [e4] at st
        exact st
      · rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl,hs⟩ h]
        refine tag2Merge_fix M hostIn legs root stem fringe d b _ fun e => hs (hS.mpr e.symm)
    have p₃ : HostPath (tag2Merge M hostIn legs root stem fringe d b (τ (sweepName b 0 4)))
        ((tag2SlidU M hostIn legs root stem fringe d b).map
          (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b)))
        (tag2Merge M hostIn legs root stem fringe d b (sweepName b 0 4)) := p₂
    rw [st,endE] at p₃
    exact p₃
  · rw [ite_eq_right_iff.mpr fun h => absurd h hpy,List.append_nil]
    have fa : M.face o ≠ M.rot (M.rot (M.face d)) := fun h => hpy (faceInj _ _ olt
      (((M.mem_blackDarts _).mp pyB).1) (h.trans fpy.symm))
    have hE : tag2HostIn M hostIn legs root stem fringe d b (M.face o) = hostIn (M.face o) := by
      unfold tag2HostIn; exact ite_eq_right_iff.mpr fun h => absurd h.1 fa
    rw [hE]
    exact W.paths o oB

end ReplayTable

end SymPlGH.Record.Direct
