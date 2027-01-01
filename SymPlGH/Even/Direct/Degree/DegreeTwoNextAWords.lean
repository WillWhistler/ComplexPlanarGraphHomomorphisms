module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextALayout

/-!
# The words of the ribbons after the degree-two move of case A, read on the data after the cut

See Section 14. From the classification of the ribbons of the new drawing
(`tag0WriteASwept_words`): a ribbon below the base keeps its word (`low_word_a`); a new leg of a clearing carries the strand
letter; the bundles and middles of a clearing carry the concatenated word of the crossings of the cleared chain; a
renamed old ribbon of a passed leaf carries the word of its original (`high_word_a`). Every port of a node of the new
drawing names one of its ribbons (`portsA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The end of the cleared prefix followed by links is the end of the links from the root. -/
theorem linkEnd_clearPrefix (r : ℕ) (rest : List StripLink) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    linkEnd (clearLeg ts r) (((clearLinks yIn ts).lookup r).toList ++ rest) = linkEnd r rest
  | _, [] => by simp [clearLeg,clearLinks,List.lookup]
  | yIn, (o,f,w) :: ts => by
      by_cases h : o = r
      · subst h
        rw [clearLeg_cons_self]
        simp [clearLinks,List.lookup,linkEnd]
      · rw [clearLeg_cons_of_ne o f w r ts h]
        have : (((o,(yIn,w,o,false)) :: clearLinks w ts).lookup r) = (clearLinks w ts).lookup r := by
          simp [List.lookup,Ne.symm h,beq_false_of_ne (Ne.symm h)]
        simp only [clearLinks]
        rw [this]
        exact linkEnd_clearPrefix r rest w ts

/-- Renaming the leaves keeps a host path. -/
theorem hostPath_renameLeaf (σ : ℕ → ℕ) : ∀ (fs : List FringeLeaf) (a c : ℕ), HostPath a fs c →
    HostPath a (fs.map (renameLeaf σ)) c
  | [], _, _, h => h
  | f :: fs, _, c, ⟨hin,path⟩ => ⟨hin,hostPath_renameLeaf σ fs f.hostOut c path⟩

/-- The strip link of a clearing chain at one of its old legs. -/
theorem clearLinks_lookup : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) (r : ℕ), r ∈ ts.map (·.1) →
    ∃ l, (clearLinks yIn ts).lookup r = some l ∧ l.2.2.1 = r ∧ l.2.2.2 = false ∧ l.1 ∈ yIn :: ts.map (·.2.2) ∧
      l.2.1 ∈ ts.map (·.2.2) ∧ clearLeg ts r ∈ ts.map (·.2.1) ∧ ((yIn :: ts.map (·.2.2)).Nodup → l.1 ≠ l.2.1)
  | _, [], r, h => absurd h (by simp)
  | yIn, (o,f,w) :: ts, r, h => by
      by_cases hr : o = r
      · subst hr
        refine ⟨(yIn,w,o,false),by simp [clearLinks,List.lookup],rfl,rfl,List.mem_cons_self,by simp,
          by rw [clearLeg_cons_self]; simp,fun nd => fun e => ?_⟩
        have := (List.nodup_cons.mp nd).1
        simp only at e
        exact this (by rw [e]; simp)
      · have hr' : r ∈ ts.map (·.1) := by
          simp only [List.map_cons,List.mem_cons] at h
          exact h.resolve_left (Ne.symm hr)
        obtain ⟨l,hl,e₁,e₂,m₁,m₂,m₃,nd⟩ := clearLinks_lookup w ts r hr'
        have look : ((o,(yIn,w,o,false)) :: clearLinks w ts).lookup r = (clearLinks w ts).lookup r := by
          simp [List.lookup,Ne.symm hr,beq_false_of_ne (Ne.symm hr)]
        refine ⟨l,by simp only [clearLinks]; rw [look]; exact hl,e₁,e₂,?_,?_,?_,fun nd' => nd ?_⟩
        · simp only [List.map_cons,List.mem_cons] at m₁ ⊢
          tauto
        · simp only [List.map_cons,List.mem_cons]; exact Or.inr m₂
        · rw [clearLeg_cons_of_ne o f w r ts hr]; simp only [List.map_cons,List.mem_cons]; exact Or.inr m₃
        · simpa using (List.nodup_cons.mp nd').2

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ribbons below the base keep their words** after the move of case A. -/
theorem low_word_a (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst, e < b →
      e ∈ m.2.1.map Prod.fst ∧ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e = macroWord m e := by
  intro e he hl
  obtain ⟨WV,-,-⟩ := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z h₁ h₂ b hb
  obtain ⟨-,shX',-⟩ := z.shores W.coloured W.shored
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,-,dx'B,-⟩ := D
  have high : ∀ k j, e ≠ sweepName b k j := fun k j h => by have := sweepName_ge b k j; omega
  rcases WV e he with h | ⟨hbe,-⟩ | ⟨hw,he' | he' | he' | he'⟩
  · exact h
  · omega
  · exact absurd he' (high 0 0)
  · obtain ⟨j,-,hj⟩ := (clearChain_fresh b 2 _ 0).2 e (List.mem_append_left _ he')
    exact absurd hj (high 2 j)
  · obtain ⟨j,-,hj⟩ := (clearChain_fresh b 3 _ 0).2 e (List.mem_append_left _ he')
    exact absurd hj (high 3 j)
  · have ℓeq := W.ends _ dx'B
    rw [he'] at hw ⊢
    rw [ℓeq] at hw ⊢
    refine ⟨(W.names_of_black T dx'B).1,?_⟩
    rw [hw,W.legWord T dx'B,shX']

/-- **The words of the created ribbons** after the move of case A, read on the data after the cut. -/
theorem high_word_a (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    let d' := T.tag0WriteASwept M hostIn legs root stem fringe d b m
    (∀ e ∈ (chainXA M legs root d b).map (·.2.1) ++ (chainX'A M legs root d b).map (·.2.1), e ∈ d'.2.1.map Prod.fst →
      macroWord d' e = [(T.L.strand (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))),false)]) ∧
    (∀ e ∈ sweepName b 2 0 :: (chainMiddles (chainXA M legs root d b) ++
        [chainOut (sweepName b 2 0) (chainXA M legs root d b)]), e ∈ d'.2.1.map Prod.fst →
      macroWord d' e = crossWord (macroWord (T.tag0PassA M hostIn legs root stem fringe d b m))
        (chainCross (stemXA M hostIn stem fringe d b))) ∧
    (∀ e ∈ sweepName b 3 0 :: (chainMiddles (chainX'A M legs root d b) ++
        [chainOut (sweepName b 3 0) (chainX'A M legs root d b)]), e ∈ d'.2.1.map Prod.fst →
      macroWord d' e = crossWord (macroWord m) (chainCross (stem (M.face (M.degreeTwoBlack d))))) ∧
    (∀ e' ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld, tag0Rename M hostIn stem fringe d b e' ∈ d'.2.1.map Prod.fst →
      macroWord d' (tag0Rename M hostIn stem fringe d b e') = macroWord m e') := by
  intro d'
  obtain ⟨WV,-,-⟩ := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z h₁ h₂ b hb
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,-,dx'B,-⟩ := D
  obtain ⟨stX',-⟩ := W.stem_in dx'B
  have inj : ∀ {a c e f : ℕ}, sweepName b a c = sweepName b e f → a = e ∧ c = f := fun h => sweepName_injective b h
  have low : ∀ k j, sweepName b k j ∉ m.2.1.map Prod.fst := fun k j h => by
    have := hb _ h; have := sweepName_ge b k j; omega
  have ℓlow : linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) ∈ m.2.1.map Prod.fst :=
    stX' _ (List.mem_append_left _ (linkEnd_mem _ _))
  obtain ⟨nd₂,in₂⟩ := clearNames_props b 2 _ h₁
  obtain ⟨nd₃,in₃⟩ := clearNames_props b 3 _ h₂
  have fr₂ := (clearChain_fresh b 2 ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) 0).2
  have fr₃ := (clearChain_fresh b 3 ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail) 0).2
  -- slots of the clearing names
  have slot₂ : ∀ e ∈ sweepName b 2 0 :: (chainMiddles (chainXA M legs root d b) ++
      [chainOut (sweepName b 2 0) (chainXA M legs root d b)]), ∃ j, e = sweepName b 2 j := by
    intro e he
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
    rcases he with h | h | h
    · exact ⟨0,h⟩
    · exact in₂ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    · exact in₂ e (List.mem_cons_of_mem _ (by rw [h]; exact List.mem_cons_self))
  have slot₃ : ∀ e ∈ sweepName b 3 0 :: (chainMiddles (chainX'A M legs root d b) ++
      [chainOut (sweepName b 3 0) (chainX'A M legs root d b)]), ∃ j, e = sweepName b 3 j := by
    intro e he
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
    rcases he with h | h | h
    · exact ⟨0,h⟩
    · exact in₃ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    · exact in₃ e (List.mem_cons_of_mem _ (by rw [h]; exact List.mem_cons_self))
  have legSlot : ∀ e ∈ (chainXA M legs root d b).map (·.2.1) ++ (chainX'A M legs root d b).map (·.2.1),
      (∃ j, e = sweepName b 2 j) ∨ ∃ j, e = sweepName b 3 j := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨j,-,hj⟩ := fr₂ e (List.mem_append_left _ h); exact Or.inl ⟨j,hj⟩
    · obtain ⟨j,-,hj⟩ := fr₃ e (List.mem_append_left _ h); exact Or.inr ⟨j,hj⟩
  -- the legs of a clearing are apart from its bundles and middles
  have legApart₂ : ∀ e ∈ (chainXA M legs root d b).map (·.2.1), e ∉ sweepName b 2 0 :: (chainMiddles
      (chainXA M legs root d b) ++ [chainOut (sweepName b 2 0) (chainXA M legs root d b)]) := by
    intro e he hm
    have n₁ := List.nodup_cons.mp nd₂
    have n₂ := List.nodup_cons.mp n₁.2
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hm
    rcases hm with h | h | h
    · exact n₁.1 (h ▸ List.mem_cons_of_mem _ (List.mem_append_left _ he))
    · exact (List.nodup_append.mp n₂.2).2.2 e he e h rfl
    · exact n₂.1 (h ▸ List.mem_append_left _ he)
  have legApart₃ : ∀ e ∈ (chainX'A M legs root d b).map (·.2.1), e ∉ sweepName b 3 0 :: (chainMiddles
      (chainX'A M legs root d b) ++ [chainOut (sweepName b 3 0) (chainX'A M legs root d b)]) := by
    intro e he hm
    have n₁ := List.nodup_cons.mp nd₃
    have n₂ := List.nodup_cons.mp n₁.2
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hm
    rcases hm with h | h | h
    · exact n₁.1 (h ▸ List.mem_cons_of_mem _ (List.mem_append_left _ he))
    · exact (List.nodup_append.mp n₂.2).2.2 e he e h rfl
    · exact n₂.1 (h ▸ List.mem_append_left _ he)
  refine ⟨fun e he hd => ?_,fun e he hd => ?_,fun e he hd => ?_,fun e' he' hd => ?_⟩
  · rcases WV e hd with ⟨hm,-⟩ | ⟨-,c⟩ | ⟨hw,-⟩
    · rcases legSlot e he with ⟨j,hj⟩ | ⟨j,hj⟩ <;> exact absurd (hj ▸ hm) (low _ _)
    · exfalso
      rcases legSlot e he with ⟨j,hj⟩ | ⟨j,hj⟩ <;> rw [hj] at c
      · rcases c with ⟨e',-,h,-⟩ | ⟨(h | h),-⟩ | ⟨-,hX,-⟩ | ⟨-,hX,-⟩
        · exact absurd (inj h).1 (by omega)
        · exact absurd (inj h).1 (by omega)
        · exact absurd (inj h).1 (by omega)
        · exact legApart₂ _ (by
            rcases List.mem_append.mp he with h' | h'
            · rw [hj] at h'; exact h'
            · obtain ⟨j',-,hj'⟩ := fr₃ _ (List.mem_append_left _ h'); rw [hj] at hj'; exact absurd (inj hj').1 (by omega))
            (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
        · obtain ⟨j',hj'⟩ := slot₃ _ (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
          exact absurd (inj hj').1 (by omega)
      · rcases c with ⟨e',-,h,-⟩ | ⟨(h | h),-⟩ | ⟨-,hX,-⟩ | ⟨-,hX,-⟩
        · exact absurd (inj h).1 (by omega)
        · exact absurd (inj h).1 (by omega)
        · exact absurd (inj h).1 (by omega)
        · obtain ⟨j',hj'⟩ := slot₂ _ (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
          exact absurd (inj hj').1 (by omega)
        · exact legApart₃ _ (by
            rcases List.mem_append.mp he with h' | h'
            · obtain ⟨j',-,hj'⟩ := fr₂ _ (List.mem_append_left _ h'); rw [hj] at hj'; exact absurd (inj hj').1 (by omega)
            · rw [hj] at h'; exact h')
            (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
    · exact hw
  · obtain ⟨j,hj⟩ := slot₂ e he
    rcases WV e hd with ⟨hm,-⟩ | ⟨-,c⟩ | ⟨-,s⟩
    · exact absurd (hj ▸ hm) (low _ _)
    · rw [hj] at c
      rcases c with ⟨e',-,h,-⟩ | ⟨(h | h),-⟩ | ⟨-,-,hw⟩ | ⟨-,hX,-⟩
      · exact absurd (inj h).1 (by omega)
      · exact absurd (inj h).1 (by omega)
      · exact absurd (inj h).1 (by omega)
      · rw [hj]; exact hw
      · obtain ⟨j',hj'⟩ := slot₃ _ (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
        exact absurd (inj hj').1 (by omega)
    · exfalso
      rcases s with h | h | h | h
      · rw [hj] at h; exact absurd (inj h).1 (by omega)
      · exact legApart₂ e h he
      · obtain ⟨j',-,hj'⟩ := fr₃ e (List.mem_append_left _ h); rw [hj] at hj'; exact absurd (inj hj').1 (by omega)
      · rw [hj] at h; exact low _ _ (h ▸ ℓlow)
  · obtain ⟨j,hj⟩ := slot₃ e he
    rcases WV e hd with ⟨hm,-⟩ | ⟨-,c⟩ | ⟨-,s⟩
    · exact absurd (hj ▸ hm) (low _ _)
    · rw [hj] at c
      rcases c with ⟨e',-,h,-⟩ | ⟨(h | h),-⟩ | ⟨-,hX,-⟩ | ⟨-,-,hw⟩
      · exact absurd (inj h).1 (by omega)
      · exact absurd (inj h).1 (by omega)
      · exact absurd (inj h).1 (by omega)
      · obtain ⟨j',hj'⟩ := slot₂ _ (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
        exact absurd (inj hj').1 (by omega)
      · rw [hj]; exact hw
    · exfalso
      rcases s with h | h | h | h
      · rw [hj] at h; exact absurd (inj h).1 (by omega)
      · obtain ⟨j',-,hj'⟩ := fr₂ e (List.mem_append_left _ h); rw [hj] at hj'; exact absurd (inj hj').1 (by omega)
      · exact legApart₃ e h he
      · rw [hj] at h; exact low _ _ (h ▸ ℓlow)
  · rcases WV _ hd with ⟨hm,-⟩ | ⟨-,c⟩ | ⟨-,s⟩
    · exact absurd hm (low _ _)
    · rcases c with ⟨e'',he'',h,hw⟩ | ⟨(h | h),-⟩ | ⟨-,hX,-⟩ | ⟨-,hX,-⟩
      · have ee : e' = e'' := tag0Rename_injective M hostIn stem fringe d b h
        rw [hw,ee]
      · exact absurd (inj h).2 (by omega)
      · exact absurd (inj h).2 (by omega)
      · obtain ⟨j',hj'⟩ := slot₂ _ (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
        exact absurd (inj hj').1 (by omega)
      · obtain ⟨j',hj'⟩ := slot₃ _ (by simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hX ⊢; tauto)
        exact absurd (inj hj').1 (by omega)
    · exfalso
      rcases s with h | h | h | h
      · exact absurd (inj h).2 (by omega)
      · obtain ⟨j',-,hj'⟩ := fr₂ _ (List.mem_append_left _ h); exact absurd (inj hj').1 (by omega)
      · obtain ⟨j',-,hj'⟩ := fr₃ _ (List.mem_append_left _ h); exact absurd (inj hj').1 (by omega)
      · exact low _ _ (h ▸ ℓlow)

end ReplayTable

end SymPlGH.Record.Direct
