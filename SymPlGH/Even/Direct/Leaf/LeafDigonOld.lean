module

public import SymPlGH.Even.Direct.Leaf.LeafDigonWritten

/-!
# The old nodes through the digon

See Section 14. The writer of a black leaf petal whose hub
has degree two contracts the chains on the stems of its two endpoints, which merges the second `Y` ribbon of each strip
into the first, carrying the same word. A ribbon of old letters therefore passes the preparation renamed by the two
merges (`digonPrepare_oldWord`), the sweep keeps it (`digonSweep_oldWord`), and so does the closing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The renaming of the old ribbons by the digon: the merge of the chain on the stem of `d`, with the pass strip,
followed by that of the chain on the stem of `face d`. -/
def digonRename (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (x : ℕ) : ℕ :=
  mergeRename (chainPairs (stem (M.face d)))
    (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
      x)

/-- **A ribbon of old letters passes the preparation of the digon renamed by the two merges** (Lemma 14.9): a second `Y`
ribbon of a strip of either stem becomes the first `Y` ribbon of its strip, which carries the same word; every other
ribbon of old letters keeps its name and its word. -/
theorem digonPrepare_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ x ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) →
      digonRename M stem fringe d b x ∈ (T.tag2PrepareT M hostIn root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2PrepareT M hostIn root stem fringe d b m) (digonRename M stem fringe d b x) =
          macroWord m x := by
  intro x hx xOld
  obtain ⟨-,inB,vde,-,-,-,-,-,-,-,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d bl rr
  have dB := inB d List.mem_cons_self
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-,-,keepOld,-⟩ := T.digonPrepare_state_rest M m hostIn legs physical old root stem fringe W d bl rr b hb
    mates
  have strandOld : ∀ s : Bool, T.L.strand s ∉ T.oldLetters := by
    intro s; cases s
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  -- a ribbon of old letters is none of the host ribbons and legs that the preparation changes
  have away : ∀ y ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) →
      y ∉ hostName (M.name d) :: pathInternal (fringe d) ∧ (∀ i ∈ M.blackDarts, y ∉ linkLegs (root i) (stem i)) := by
    intro y hy y_old
    have notPhys : ∀ z l, macroWord m z = [(l,false)] → l ∉ T.oldLetters → y ≠ z := fun z l hz hl e =>
      hl (y_old (l,false) (by rw [e,hz]; exact List.mem_singleton_self _))
    refine ⟨fun h => ?_,fun i hi h => notPhys y _ ((W.chains i hi).1 y h) (strandOld _) rfl⟩
    rcases List.mem_cons.mp h with h | h
    · exact notPhys _ _ (W.hostWord d dB) T.physicalLetters.2.2 h
    · rcases pathInternal_mem (fringe d) h with h | h
      · obtain ⟨f,hf,e⟩ := List.mem_map.mp h
        exact notPhys _ _ (W.hostOutWord d dB f hf) T.physicalLetters.2.2 e.symm
      · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
        obtain ⟨-,-,cw,-,-⟩ := W.leaves d dB f hf
        exact notPhys y _ (cw.1 y h) (strandOld _) rfl
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  have inLa : ∀ k ∈ La, k ∈ stem d ∨ k = (sweepName b 0 1,sweepName b 0 2,sweepName b 0 0,true) := by
    intro k hk
    rw [hLa] at hk
    unfold passLinks at hk
    split_ifs at hk
    · exact Or.inl hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (List.mem_singleton.mp hk)
  have yNames : ∀ i ∈ M.blackDarts, ∀ k ∈ stem i, k.1 ∈ m.2.1.map Prod.fst := fun i hi k hk =>
    W.stemNames hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk,by simp⟩))
  -- the `Y` ribbons of one stem are not merged by the chain of the other
  have apart : ∀ k ∈ stem d, k.1 ∉ (chainPairs (stem (M.face d))).map Prod.snd := by
    intro k hk h
    obtain ⟨q,hq,e⟩ := List.mem_map.mp h
    obtain ⟨k',hk',rfl⟩ := List.mem_map.mp hq
    exact W.stemsApart d dB _ eB vde k.1 (List.mem_flatMap.mpr ⟨k,hk,by simp⟩)
      (List.mem_flatMap.mpr ⟨k',hk',by simp [← e]⟩)
  have apart' : ∀ k ∈ stem (M.face d), k.1 ∉ (chainPairs La).map Prod.snd := by
    intro k hk h
    obtain ⟨q,hq,e⟩ := List.mem_map.mp h
    obtain ⟨k',hk',rfl⟩ := List.mem_map.mp hq
    rcases inLa k' hk' with hk'' | rfl
    · exact W.stemsApart _ eB d dB (Ne.symm vde) k.1 (List.mem_flatMap.mpr ⟨k,hk,by simp⟩)
        (List.mem_flatMap.mpr ⟨k',hk'',by simp [← e]⟩)
    · simp only at e
      have := hb _ (yNames _ eB k hk)
      have := sweepName_ge b 0 2
      omega
  have notLaSnd : ∀ k ∈ stem d, k.1 ∉ (chainPairs La).map Prod.snd := by
    intro k hk h
    obtain ⟨q,hq,e⟩ := List.mem_map.mp h
    obtain ⟨k',hk',rfl⟩ := List.mem_map.mp hq
    simp only at e
    rcases inLa k' hk' with hk'' | rfl
    · exact chainYs_fst_ne_snd (stem d) (W.stemYs d dB) k hk k' hk'' e.symm
    · simp only at e
      have := hb _ (yNames d dB k hk)
      have := sweepName_ge b 0 2
      omega
  have notESnd : ∀ k ∈ stem (M.face d), k.1 ∉ (chainPairs (stem (M.face d))).map Prod.snd := by
    intro k hk h
    obtain ⟨q,hq,e⟩ := List.mem_map.mp h
    obtain ⟨k',hk',rfl⟩ := List.mem_map.mp hq
    exact chainYs_fst_ne_snd (stem (M.face d)) (W.stemYs _ eB) k hk k' hk' e.symm
  have keepY : ∀ y ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) →
      y ∉ (chainPairs La).map Prod.snd → y ∉ (chainPairs (stem (M.face d))).map Prod.snd →
      y ∈ (T.tag2PrepareT M hostIn root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2PrepareT M hostIn root stem fringe d b m) y = macroWord m y := fun y hy y_old h₁ h₂ =>
    keepOld y hy (away y hy y_old).1 ((away y hy y_old).2 d dB) ((away y hy y_old).2 _ eB) h₁ h₂
  unfold digonRename
  rw [← hLa]
  by_cases hs : x ∈ (chainPairs La).map Prod.snd
  · obtain ⟨p,hp,ep,hρ⟩ := mergeRename_of_mem_snd (chainPairs La) x hs
    rw [hρ]
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    dsimp only at ep ⊢
    rcases inLa k hk with hk' | rfl
    · obtain ⟨wy,yOld',-⟩ := (W.chains d dB).2 k hk'
      rw [mergeRename_off_snd _ k.1 (apart k hk')]
      have r := keepY k.1 (yNames d dB k hk') yOld' (notLaSnd k hk') (apart k hk')
      refine ⟨r.1,?_⟩
      rw [r.2,← ep,wy]
    · exfalso
      dsimp only at ep
      have := hb x hx
      have := sweepName_ge b 0 2
      omega
  · rw [mergeRename_off_snd _ x hs]
    by_cases hs' : x ∈ (chainPairs (stem (M.face d))).map Prod.snd
    · obtain ⟨p,hp,ep,hρ⟩ := mergeRename_of_mem_snd (chainPairs (stem (M.face d))) x hs'
      rw [hρ]
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
      dsimp only at ep ⊢
      obtain ⟨wy,yOld',-⟩ := (W.chains _ eB).2 k hk
      have r := keepY k.1 (yNames _ eB k hk) yOld' (apart' k hk) (notESnd k hk)
      refine ⟨r.1,?_⟩
      rw [r.2,← ep,wy]
    · rw [mergeRename_off_snd _ x hs']
      exact keepY x hx xOld hs hs'

/-- The links of the stem of `d` after the pass: those of the stem, and the pass strip. -/
theorem mem_passLinks_or (fs : List FringeLeaf) (L : List StripLink) (g B B' : ℕ) :
    ∀ k ∈ passLinks fs L g B B', k ∈ L ∨ k = (B,B',g,true) := by
  intro k hk
  unfold passLinks at hk
  split_ifs at hk
  · exact Or.inl hk
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inl hk
    · exact Or.inr (List.mem_singleton.mp hk)

/-- **The renaming of the digon keeps the names below the base**: a merged ribbon becomes the first `Y` ribbon of a
strip of one of the two stems. -/
theorem digonRename_lt (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (x : ℕ)
    (hx : x < b) : digonRename M stem fringe d b x < b := by
  obtain ⟨-,inB,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d bl rr
  have yB : ∀ i ∈ M.blackDarts, ∀ k ∈ stem i, k.1 < b := fun i hi k hk =>
    hb _ (W.stemNames hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk,by simp⟩)))
  have h₁ : mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2))) x < b := by
    rcases mergeRename_mem (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2))) x with h | ⟨p,hp,ep,h⟩
    · rw [h]; exact hx
    · rw [h]
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
      rcases mem_passLinks_or _ _ _ _ _ k hk with hk' | rfl
      · exact yB d (inB d List.mem_cons_self) k hk'
      · exfalso
        simp only at ep
        have := sweepName_ge b 0 2
        omega
  unfold digonRename
  rcases mergeRename_mem (chainPairs (stem (M.face d))) (mergeRename (chainPairs (passLinks (fringe d) (stem d)
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))) x) with h | ⟨p,hp,-,h⟩
  · rw [h]; exact h₁
  · rw [h]
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    exact yB _ (inB _ (List.mem_cons_of_mem _ List.mem_cons_self)) k hk

/-- **A ribbon of old letters passes the sweep of the digon** (Lemma 14.9): the ribbons the sweep may rename or rewrite
carry one physical letter. -/
theorem sweepT_oldWord (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ) (X : List MacroVertex)
    (len : fs.length ≤ n) (St : T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X) (x : ℕ)
    (hx : x ∈ m.2.1.map Prod.fst) (xOld : ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) :
    x ∈ (T.sweepT s base e₀ n k fs m U V uIn vIn).2.1.map Prod.fst ∧
      macroWord (T.sweepT s base e₀ n k fs m U V uIn vIn) x = macroWord m x := by
  refine T.sweepT_frame s base e₀ mates n k fs m U V uIn uOut vIn X len St x hx fun h => ?_
  have one : ∀ y l, macroWord m y = [(l,false)] → l ∉ T.oldLetters → x ≠ y := fun y l hy hl e =>
    hl (xOld (l,false) (by rw [e,hy]; exact List.mem_singleton_self _))
  obtain ⟨uℓ,un,-,-,-⟩ := St.wordsU
  obtain ⟨vℓ,vn,-,-,-⟩ := St.wordsV
  have C := St.core
  simp only [digonFrameNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h | h | h | h | h | h) | h
  · exact one _ _ un (T.strand_notOld s) h
  · exact one _ _ uℓ (T.strand_notOld s) h
  · exact one _ _ vn (T.strand_notOld _) h
  · exact one _ _ vℓ (T.strand_notOld _) h
  · exact one _ _ (C.hosts _ (by simp)) T.host_not_old h
  · exact one _ _ (C.hosts _ (by simp)) T.host_not_old h
  · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with h | h
    · exact one _ _ (C.leafHosts f hf) T.host_not_old h
    · exact one x _ ((C.leaves f hf).1.chain.1 x h) (T.strand_notOld _) rfl

/-- The second `Y` ribbon of the endpoint of the hub is kept by the sweep of the digon, and that of the leaf stays at
or above the base. -/
theorem sweepEndT_y₂ (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ),
    base ≤ V.y₂ → (sweepEndT s base n k fs U V uOut vIn).1.y₂ = U.y₂ ∧
      base ≤ (sweepEndT s base n k fs U V uOut vIn).2.1.y₂ := by
  intro n
  induction n with
  | zero => intro k fs U V uOut vIn h; exact ⟨rfl,h⟩
  | succ n ih =>
      intro k fs U V uOut vIn h
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨rfl,h⟩
      simp only [sweepEndT]
      split_ifs with hf
      · exact ih (k+1) rest _ V f.hostOut vIn h
      · exact ih (k+2) _ U _ uOut _ (sweepName_ge base (k+1) 0)

/-- **The closing of the digon keeps every other ribbon** (Lemmas 14.9 and 14.11): a ribbon of the end of the sweep
other than the COPY legs, the corner legs and the second `Y` ribbons of the two endpoints and the two host ribbons keeps
its name and its word. -/
theorem closeDigon_keep (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ x ∈ m.2.1.map Prod.fst, x ∉ [U.n,U.ℓ,U.y₂,V.n,V.ℓ,V.y₂,uIn,w] →
      x ∈ (T.closeDigon m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeDigon m s U V uIn w base k e₀) x = macroWord m x := by
  intro x hx hI
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hI
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hI
  unfold closeDigon
  by_cases hU : U.others = []
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte]
      obtain ⟨-,-,hn₁,keep₁,-,-,-⟩ := T.digonEnds_mergeA m (!s) s V U w uIn X base e₀ k St.ends_vu hV
      set m₁ := m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hm₁
      set Y := [cornerNode (T.L.corner s) U.ℓ w w] ++ X.map (renameNode (mergeRename (stemPairs w uIn
        [(V.y₁,V.y₂,V.ℓ,false)]))) with hY
      have hnD : m₁.2.2.Perm ((copyNode T.L [U.n] :: linkNodes (T.strip s) U.n [(U.y₁,U.y₂,U.ℓ,false)]) ++ Y) := by
        refine hn₁.trans ?_
        simp only [hU,linkNodes,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
        exact List.Perm.refl _
      obtain ⟨-,keepD,-,-⟩ := T.dropChain_spec m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] Y hnD
      have a₁ := keep₁ x hx (by simp [h₄,h₅,h₆,h₇])
      have a₂ := keepD x a₁.1 (by simp [linkLegs,h₁]) (by simp [chainPairs,h₃])
      have a₃ := Macro.keep_replaceRegion (T.dropChain m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)])
        [copyNode T.L [U.ℓ],cornerNode (T.L.corner s) U.ℓ w w] [] [U.ℓ,w] [] x a₂.1 (by simp [h₂,h₈]) (by simp)
      exact ⟨a₃.1,a₃.2.trans (a₂.2.trans a₁.2)⟩
    · simp only [hU,hV,↓reduceIte]
      obtain ⟨-,-,-,keep,-⟩ := T.digonEnds_mergeClose m s (!s) U V uIn w X base e₀ k St.ends_uv hU hV T.q_nonzero
        mates
      exact keep x hx (by simp [h₁,h₂,h₃,h₄,h₅,h₇,h₈])
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte]
      obtain ⟨-,-,-,keep,-⟩ := T.digonEnds_mergeClose m (!s) s V U w uIn X base e₀ k St.ends_vu hV hU T.q_nonzero
        mates
      exact keep x hx (by simp [h₁,h₂,h₄,h₅,h₆,h₇,h₈])
    · simp only [hU,hV,↓reduceIte]
      obtain ⟨-,-,-,keep,-⟩ := T.closeDigonBoth_spec m s U V uIn w base e₀ k X St mates hU hV
      exact keep x hx (by simp [h₁,h₂,h₄,h₅,h₇,h₈])

/-! ## The renaming of the non-physical nodes -/

/-- **The preparation of the digon renames the non-physical nodes by the merges of the chains on the two stems**, and
adds grouping junctions on the empty word. -/
theorem addsJunctions_tag2PrepareT (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (dec : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore) :
    T.AddsJunctions m.1.length (digonRename M stem fringe d b) m (T.tag2PrepareT M hostIn root stem fringe d b m) := by
  show T.AddsJunctions m.1.length (mergeRename (chainPairs (stem (M.face d))) ∘ mergeRename (chainPairs
    (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))) m _
  unfold tag2PrepareT
  exact (((T.addsJunctions_extendWords _ m [.empty]).trans_id T
    (T.addsJunctions_passOpt _ _ _ _ _ _ _ _ _ _ _ _ dec)).trans_idL T
    (T.addsJunctions_leafPrepare _ _ _ _ _ _ _)).trans T (T.addsJunctions_leafPrepare _ _ _ _ _ _ _)

/-- **The sweep of the digon keeps the non-physical nodes** and adds grouping junctions on the empty word. -/
theorem addsJunctions_sweepT (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : GraftSide) (uIn vIn : ℕ), (∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) →
    T.AddsJunctions e₀ (fun x => x) m (T.sweepT s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn vIn _
      exact AddsJunctions.of_eq T [] (List.append_nil _).symm fun _ hv => absurd hv List.not_mem_nil
  | succ n ih =>
      intro k fs m U V uIn vIn dec
      rcases fs with _ | ⟨f,rest⟩
      · exact AddsJunctions.of_eq T [] (List.append_nil _).symm fun _ hv => absurd hv List.not_mem_nil
      have decf : f.decoder ∈ T.decoders f.shore := dec f List.mem_cons_self
      have decr : ∀ g ∈ rest, g.decoder ∈ T.decoders g.shore := fun g hg => dec g (List.mem_cons_of_mem _ hg)
      simp only [sweepT]
      split_ifs with hf
      · exact AddsJunctions.trans_id T (AddsJunctions.of_eq T [] ((T.nonPhys_graftAfter m s f U.ℓ U.n U.y₁ U.y₂
          (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1) U.others decf).trans
          (List.append_nil _).symm) fun _ hv => absurd hv List.not_mem_nil) (ih (k+1) rest _ _ V uIn vIn decr)
      · set σ₀ : ℕ → ℕ := sweepPassName base k rest with hσ₀
        set m₁ := T.passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'
        have decs : ∀ g ∈ shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ₀)), g.decoder ∈ T.decoders g.shore := by
          intro g hg
          obtain ⟨g₀,hg₀,eg⟩ := shift_mem _ _ rest _ g hg
          have := decr g₀ hg₀
          rw [eg]; simpa [renameLeaf] using this
        have decf' : f'.decoder ∈ T.decoders f'.shore := decf
        have h₁ : T.AddsJunctions e₀ (fun x => x) m m₁ :=
          T.addsJunctions_passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
            (sweepName base k 4) (sweepName base k 5) e₀ decr
        have h₂ := AddsJunctions.of_eq T (e₀ := e₀) [] ((T.nonPhys_graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂
          (sweepName base (k+1) 0) f'.hostIn vIn uIn (sweepName base (k+1) 1) V.others decf').trans
          (List.append_nil _).symm) fun _ hv => absurd hv List.not_mem_nil
        exact (h₁.trans_id T h₂).trans_id T (ih (k+2) _ _ U _ uIn f'.hostIn decs)

/-- **The closing of the digon renames the non-physical nodes** by a renaming fixing every name other than the two host
ribbons `uIn` and `w` and the second `Y` ribbons of the two endpoints, and adds grouping junctions on the empty word. -/
theorem addsJunctions_closeDigon (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) :
    ∃ σ : ℕ → ℕ, (∀ y, y ∉ [uIn,w,U.y₂,V.y₂] → σ y = y) ∧
      T.AddsJunctions e₀ σ m (T.closeDigon m s U V uIn w base k e₀) := by
  have physStem : ∀ (t : Bool) (r a a' : ℕ) (links : List StripLink), ∀ v ∈ T.stemRegion t r a a' links,
      T.physNode v = true := by
    intro t r a a' links v hv
    simp only [stemRegion,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_linkNodes _ _ _ v hv
    · exact T.physNode_corner _ _ _ _
  have loopJ : ∀ (m' : Macro) (t : Bool) (B : GraftSide) (a : ℕ),
      T.AddsJunctions e₀ (fun x => x) m' (T.closeLoopSide m' t B a base k e₀) := by
    intro m' t B a
    unfold closeLoopSide
    exact (T.addsJunctions_clearOpt _ _ _ _ _ _ _ _).trans_id T (AddsJunctions.of_eq T []
      ((T.nonPhys_deleteLoop _ _ _ _ _).trans (List.append_nil _).symm) fun _ hv => absurd hv List.not_mem_nil)
  unfold closeDigon
  by_cases hU : U.others = []
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte]
      refine ⟨mergeRename (chainPairs [(U.y₁,U.y₂,U.ℓ,false)]) ∘ mergeRename (stemPairs w uIn
        [(V.y₁,V.y₂,V.ℓ,false)]),fun y hy => ?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hy
        simp only [Function.comp_apply]
        rw [mergeRename_off_snd _ y (by simp [stemPairs,hy.1,hy.2.2.2]),
          mergeRename_off_snd _ y (by simp [chainPairs,hy.2.2.1])]
      · unfold closeDigonNone
        exact ((T.addsJunctions_mergeRegion e₀ m _ _ _ (physStem _ _ _ _ _)).trans T
          (AddsJunctions.of_rename T (T.nonPhys_dropChain _ _ _ _))).trans_idR T
          (AddsJunctions.of_eq T [] ((T.nonPhys_deleteLoneCorner _ _ _ _).trans (List.append_nil _).symm)
            fun _ hv => absurd hv List.not_mem_nil)
    · simp only [hU,hV,↓reduceIte]
      refine ⟨mergeRename (stemPairs uIn w [(U.y₁,U.y₂,U.ℓ,false)]),fun y hy => ?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hy
        exact mergeRename_off_snd _ y (by simp [stemPairs,hy.2.1,hy.2.2.1])
      · unfold closeDigonU
        exact (T.addsJunctions_mergeRegion e₀ m _ _ _ (physStem _ _ _ _ _)).trans_idR T (loopJ _ _ _ _)
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte]
      refine ⟨mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]),fun y hy => ?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hy
        exact mergeRename_off_snd _ y (by simp [stemPairs,hy.1,hy.2.2.2])
      · unfold closeDigonV
        exact (T.addsJunctions_mergeRegion e₀ m _ _ _ (physStem _ _ _ _ _)).trans_idR T (loopJ _ _ _ _)
    · simp only [hU,hV,↓reduceIte]
      refine ⟨fun x => x,fun y _ => rfl,?_⟩
      unfold closeDigonBoth
      exact ((T.addsJunctions_clearOpt _ _ _ _ _ _ _ _).trans_id T (T.addsJunctions_clearOpt _ _ _ _ _ _ _ _)).trans_id
        T (AddsJunctions.of_eq T [] ((T.nonPhys_deleteFace _ _ _ _ _ _ _ _).trans (List.append_nil _).symm)
          fun _ hv => absurd hv List.not_mem_nil)

/-! ## The old nodes after the writer -/

/-- **The old nodes pass the writer of the digon renamed by the merges of the chains on the two
stems** (Section 14): when no old node is physical and the old nodes touch ribbons of old letters only, the
non-physical nodes of the written drawing are the old nodes renamed by `digonRename`, followed by grouping junctions on
old words, and every port of an old node, renamed, carries its word. -/
theorem tag2WriteDigon_oldNodes (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    (∃ J : List MacroVertex, (T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d b m).2.2).Perm
        (old.map (renameNode (digonRename M stem fringe d b)) ++ J) ∧
      ∀ v ∈ J, T.OldJunction m.1.length (T.tag2WriteDigon M hostIn root stem fringe d b m) v) ∧
    ∀ v ∈ old, ∀ p ∈ v.2, digonRename M stem fringe d b p.1 ∈
        (T.tag2WriteDigon M hostIn root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag2WriteDigon M hostIn root stem fringe d b m) (digonRename M stem fringe d b p.1) =
        macroWord m p.1 := by
  obtain ⟨-,inB,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d bl rr
  have dB := inB d List.mem_cons_self
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  have decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves _ eB f hf).1
  have decI := T.tag1Interval_decoders M hostIn fringe d b decD decE
  have F := T.tag2WriteDigon_facts M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  obtain ⟨-,⟨X,St,-,-,-⟩,-,-⟩ :=
    T.digonPrepare_state_rest M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  obtain ⟨-,X',St'⟩ := T.sweepT_spec (M.shore (M.face d)) b m.1.length mates (tag1Interval M hostIn fringe d b).length
    8 (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St
  have hP := T.addsJunctions_tag2PrepareT M m hostIn root stem fringe d b decD
  have hS := T.addsJunctions_sweepT (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (T.tag2PrepareT M hostIn root stem fringe d b m)
    (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))) decI
  set se := M.shore (M.face d) with hse
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set U := leafSide (root (M.face d)) (stem (M.face d)) b 4 with hU
  set V := leafSide (root d) La b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set ρ := digonRename M stem fringe d b with hρ
  set m₈ := T.tag2PrepareT M hostIn root stem fringe d b m with hm₈
  set E := sweepEndT se b n 8 fs U V (hostName (M.name (M.face d))) vIn with hE
  set mS := T.sweepT se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mF := T.tag2WriteDigon M hostIn root stem fringe d b m with hmF
  have hw : mF = T.closeDigon mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length := rfl
  have ends : E.1.y₂ = U.y₂ ∧ b ≤ E.2.1.y₂ :=
    sweepEndT_y₂ se b n 8 fs U V (hostName (M.name (M.face d))) vIn (sweepName_ge b 1 2)
  -- a ribbon of old letters, renamed, reaches the end of the sweep, away from the ribbons of the closing
  have reach : ∀ x ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) →
      ρ x ∈ mS.2.1.map Prod.fst ∧ macroWord mS (ρ x) = macroWord m x ∧
        ρ x ∉ [E.1.n,E.1.ℓ,E.1.y₂,E.2.1.n,E.2.1.ℓ,E.2.1.y₂,hostIn (M.face d),E.2.2] := by
    intro x hx xOld
    have r₁ := T.digonPrepare_oldWord M m hostIn legs physical old root stem fringe W d bl rr b hb mates x hx xOld
    have r₂ := T.sweepT_oldWord se b m.1.length mates n 8 fs m₈ U V (hostIn (M.face d))
      (hostName (M.name (M.face d))) vIn X le_rfl St (ρ x) r₁.1 (by rw [r₁.2]; exact xOld)
    have wS : macroWord mS (ρ x) = macroWord m x := r₂.2.trans r₁.2
    have one : ∀ y l, macroWord mS y = [(l,false)] → l ∉ T.oldLetters → ρ x ≠ y := fun y l hy hl e =>
      hl (xOld (l,false) (by rw [← wS,e,hy]; exact List.mem_singleton_self _))
    have lt : ρ x < b := T.digonRename_lt M m hostIn legs physical old root stem fringe W d bl rr b hb x (hb x hx)
    obtain ⟨uℓ,un,-,-,-⟩ := St'.wordsU
    obtain ⟨vℓ,vn,-,-,-⟩ := St'.wordsV
    refine ⟨r₂.1,wS,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨one _ _ un (T.strand_notOld _),one _ _ uℓ (T.strand_notOld _),fun e => ?_,
      one _ _ vn (T.strand_notOld _),one _ _ vℓ (T.strand_notOld _),fun e => ?_,
      one _ _ St'.hostIn T.host_not_old,one _ _ (St'.core.hosts _ (by simp)) T.host_not_old⟩
    · rw [ends.1] at e
      have e' : ρ x = sweepName b 4 2 := e
      have := sweepName_ge b 4 2
      omega
    · have := ends.2
      omega
  -- the renaming of the writer acts on the ports of the old nodes as `ρ`
  have pm := T.nonPhys_written W oldNP
  obtain ⟨σ,fix,hC⟩ := T.addsJunctions_closeDigon mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n)
    m.1.length
  have hA : T.AddsJunctions m.1.length (σ ∘ ρ) m mF := by
    rw [hw]; exact (hP.trans_idR T hS).trans T hC
  obtain ⟨J,eJ,-⟩ := hA
  obtain ⟨σ',⟨J',eJ',hJ'⟩,-⟩ := F.old
  have congrNode : ∀ (τ τ' : ℕ → ℕ) (v : MacroVertex), (∀ p ∈ v.2, τ p.1 = τ' p.1) →
      renameNode τ v = renameNode τ' v := fun τ τ' v h => by
    simp only [renameNode]
    congr 1
    exact List.map_congr_left fun p hp => by rw [h p hp]
  have em : (T.nonPhys m.2.2).map (renameNode (σ ∘ ρ)) = (T.nonPhys m.2.2).map (renameNode ρ) := by
    refine List.map_congr_left fun u hu => congrNode _ _ u fun p hp => ?_
    have r := reach p.1 (W.wf.ports u (List.mem_filter.mp hu).1 p hp) (oldPorts u (pm.subset hu) p hp)
    refine fix (ρ p.1) fun h => r.2.2 ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  have eqJ : J = J' := List.append_inj_right (eJ.symm.trans eJ') (by simp)
  refine ⟨⟨J,?_,fun v hv => hJ' v (eqJ ▸ hv)⟩,fun v hv p hp => ?_⟩
  · rw [eJ,em]
    exact (pm.map _).append_right J
  · have r := reach p.1 (W.wf.ports v (W.nodes.symm.subset (List.mem_append_right _ hv)) p hp) (oldPorts v hv p hp)
    have k := T.closeDigon_keep mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' St' mates
      (ρ p.1) r.1 r.2.2
    rw [hw]
    exact ⟨k.1,k.2.trans r.2.1⟩

end ReplayTable

end SymPlGH.Record.Direct
