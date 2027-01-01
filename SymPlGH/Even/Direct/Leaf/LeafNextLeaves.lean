module

public import SymPlGH.Even.Direct.Leaf.LeafNextSlid
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCWritten

/-!
# The fringe leaves and the host ribbons after the black leaf petal

See Section 14. After the black leaf petal every fringe leaf keeps
the structure of a fringe leaf (`tag2_leaves`) and the host word on its outgoing host ribbon (`tag2_hostOutWord`): a
leaf of a dart other than `d` and `e` keeps its words (`tag2_leafWord`), and a leaf slid to `ay` has that structure in
the written drawing (`tag2_slidShape`). Every corner writes a ribbon of host word (`tag2_hostWord`): the corners away
from the move keep theirs (`tag2_hostRestWord`), and the corner `ay`, the bare corner of the sweep, keeps the words of
its leg and of its outgoing host ribbon through the closing and the merge (`tag2_ayWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leg and the outgoing host ribbon of the bare corner `ay` keep their words to the written drawing**
(Lemma 14.9): at the end of the sweep they are named ribbons of the corner of the hub, with the strand letter of the hub
and the host word; the closing and the merge keep them. -/
theorem tag2_ayWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∈
        (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
        (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))) =
          [(T.L.strand (M.shore (M.face d)),false)]) ∧
    (hostName (M.name (M.rot (M.rot (M.face d)))) ∈
        (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) (hostName (M.name (M.rot (M.rot (M.face d))))) =
        [(T.L.host,false)]) := by
  have hry := W.tag2_hry bl hub
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have rLt : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) < b := by
    rw [W.ends _ ayB]; exact hb _ (W.names_of_black T ayB).1
  have bLt : hostName (M.name (M.rot (M.rot (M.face d)))) < b := hb _ (W.names_of_black T ayB).2
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨X',Sf,-⟩ := T.sweep2_end (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have C := Sf.core
  obtain ⟨-,-,ur,-,-,-,-,ubo⟩ := C.wordsU
  have nd := C.nd
  have names := C.namesIn T
  obtain ⟨-,er,-,-,eb,ebo,-,-⟩ := sweepEnd2_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  have hr : E.1.r = linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := er
  have hbo : E.1.bout = hostName (M.name (M.rot (M.rot (M.face d)))) := ebo
  -- the two ribbons are named ribbons of the corner of the hub, apart from the ribbons the closing removes
  have cnt : ∀ x ∈ [E.1.r,E.1.bout], ∀ y ∈ [E.1.n,E.1.ℓ,E.2.1.n,E.2.1.ℓ,E.2.1.y₂,hostIn (M.face d),E.2.2],
      x ≠ y := by
    have nd' := List.nodup_iff_count_le_one.mp nd
    intro x hx y hy e
    have c := nd' x
    simp only [List.flatMap_nil,coreNames,graftNames,List.cons_append,List.nil_append,List.singleton_append,
      List.append_assoc,List.count_cons,List.count_nil,beq_iff_eq] at c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e] at c <;> omega
  have core : ∀ x ∈ [E.1.r,E.1.bout], x ∈ mS.2.1.map Prod.fst ∧
      x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] ∧
      x ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] := by
    intro x hx
    have hx' : x ∈ coreNames E.1 (graftNames E.2.1) (hostIn (M.face d)) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> simp [coreNames]
    refine ⟨names x (List.mem_append_left _ hx'),fun h => ?_,fun h => ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h | h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
      · exact cnt x hx _ (by simp) h
  have notBin : ∀ x, x < b → x ≠ τ (sweepName b 0 4) := fun x hx e => by
    have h := (tag2_rename_below M fringe hostIn legs root stem d b x hx).trans e
    have := sweepTrackName2_injective se b n 8 fs U V h
    have := sweepName_ge b 0 4
    omega
  -- the closing and the merge keep them
  have keep : ∀ x ∈ [E.1.r,E.1.bout], x < b →
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x = macroWord mS x := by
    intro x hx lt
    obtain ⟨xIn,o₁,o₂⟩ := core x hx
    unfold tag2WriteHub
    split_ifs with bare
    · have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
        T.q_nonzero bare
      have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
        T.q_nonzero bare X St
      dsimp only at Dm D
      obtain ⟨cC,wy,w₂,a₂⟩ := Dm
      obtain ⟨-,-,-,-,-,wfC,-,keepC,-⟩ := D
      have kC := keepC x xIn o₂
      obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase cC) wy w₂ a₂
      have k := keep₂ x kC.1 (notBin x lt)
      exact ⟨k.1,k.2.trans kC.2⟩
    · push Not at bare
      have K₀ := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry bare X St
      have val := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry bare
      have Dm := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry bare
      dsimp only at K₀ val Dm
      obtain ⟨-,-,-,-,keepC,-⟩ := K₀
      obtain ⟨-,wfC,-⟩ := val
      obtain ⟨cC,wy,w₂,a₂⟩ := Dm
      have kC := keepC x xIn o₁
      obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase cC) wy w₂ a₂
      have k := keep₂ x kC.1 (notBin x lt)
      exact ⟨k.1,k.2.trans kC.2⟩
  have k₁ := keep _ (List.mem_cons_self) (by rw [hr]; exact rLt)
  have k₂ := keep _ (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [hbo]; exact bLt)
  rw [hr] at k₁ ur
  rw [hbo] at k₂ ubo
  exact ⟨⟨k₁.1,k₁.2.trans ur⟩,⟨k₂.1,k₂.2.trans ubo⟩⟩

/-- **Every corner after the black leaf petal writes a ribbon of host word** (Section 14). -/
theorem tag2_hostWord (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) (hostName (M'.name k)) =
      [(T.L.host,false)] := by
  intro k hk
  obtain ⟨klt,oB,od,oe⟩ := tag2_survivor W.coloured W.shored bl step hk
  rw [step.name k klt]
  show macroWord _ (hostName (M.name (srcA M d k))) = _
  generalize srcA M d k = o at oB od oe
  by_cases ha : o = M.rot (M.rot (M.face d))
  · rw [ha]
    exact (T.tag2_ayWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates).2.2
  · rw [(T.tag2_hostRestWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP o oB od oe
      ha).2]
    exact W.hostWord o oB

/-- **Every fringe leaf after the black leaf petal writes a ribbon of host word** (Section 14). -/
theorem tag2_hostOutWord (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringePetal M hostIn legs root stem fringe d b k,
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) f.hostOut = [(T.L.host,false)] := by
  intro k hk f hf
  obtain ⟨-,oB,od,oe⟩ := tag2_survivor W.coloured W.shored bl step hk
  have hf' : f ∈ tag2Fringe M hostIn legs root stem fringe d b (srcA M d k) := hf
  generalize srcA M d k = o at oB od oe hf'
  unfold tag2Fringe at hf'
  rcases List.mem_append.mp hf' with hf' | hf'
  · rw [(T.tag2_leafWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP o oB od oe f hf'
      f.hostOut List.mem_cons_self).2]
    exact W.hostOutWord o oB f hf'
  · split_ifs at hf' with hp
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      exact (T.tag2_slidShape M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP g hg).2.2
    · exact absurd hf' List.not_mem_nil

/-- **The fringe leaves after the black leaf petal keep their structure** (Section 14). -/
theorem tag2_leaves (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringePetal M hostIn legs root stem fringe d b k,
      f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
        (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) f.input, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) f.input) := by
  intro k hk f hf
  obtain ⟨-,oB,od,oe⟩ := tag2_survivor W.coloured W.shored bl step hk
  have hf' : f ∈ tag2Fringe M hostIn legs root stem fringe d b (srcA M d k) := hf
  generalize srcA M d k = o at oB od oe hf'
  unfold tag2Fringe at hf'
  rcases List.mem_append.mp hf' with hf' | hf'
  · obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := W.leaves o oB f hf'
    have same := T.tag2_leafWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP o oB od oe
      f hf'
    have si : macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) f.input = macroWord m f.input :=
      (same f.input (List.mem_cons_of_mem _ List.mem_cons_self)).2
    refine ⟨l₁,l₂,ChainWords.of_eqOn (fun e he => (same e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))).2)
      l₃,?_,?_⟩
    · rw [si]; exact l₄
    · rw [si]; exact l₅
  · split_ifs at hf' with hp
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      obtain ⟨⟨s₁,s₂,s₃,s₄⟩,s₅,-⟩ :=
        T.tag2_slidShape M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP g hg
      exact ⟨s₁,s₂,s₃,s₄,s₅⟩
    · exact absurd hf' List.not_mem_nil

end ReplayTable

end SymPlGH.Record.Direct
