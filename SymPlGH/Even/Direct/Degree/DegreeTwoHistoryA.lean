module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWordsA

/-!
# The history of the degree-two move of case A

See Section 14. The replay of the events of the move of case A on labelled words that
reproduce the ribbons of old letters of the state, and carry the empty word at or above the base, reproduces every
ribbon of old letters of the new drawing (`tag0WriteASwept_history`): a kept ribbon is not written by the events, a
renamed old ribbon of a passed leaf receives the word of its original, the bundles of the pass the concatenated word
of the crossings of the path, the bundles and middles of a clearing the concatenated word of the crossings of the
cleared chain (`replay_passEvents`, `replay_clearEvents`); the legs carry a physical letter and are not recorded.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The strand letters are not old letters. -/
theorem strand_not_old (s : Bool) : T.L.strand s ∉ T.oldLetters := by
  obtain ⟨n₁,n₂,-⟩ := T.physicalLetters
  unfold PhysicalLabels.strand
  cases s
  · exact n₁
  · exact n₂

/-- **The history after the move of case A** (Section 14): the replay of the events of the move
reproduces every ribbon of
old letters of the new drawing. -/
theorem tag0WriteASwept_history (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (L : ℕ → LabelledWord)
    (hist : ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) → (L e).map Prod.fst = macroWord m e)
    (fresh : ∀ e, b ≤ e → L e = []) :
    ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst,
      (∀ a ∈ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e, a.1 ∈ T.oldLetters) →
      ((replayRecord L (T.tag0EventsA M hostIn legs root stem fringe d b m)) e).map Prod.fst =
        macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e := by
  intro e he hold
  obtain ⟨WV,aux₁,aux₂⟩ := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z h₁ h₂ b hb
  have oldsEq := tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  obtain ⟨stX,frX⟩ := W.stem_in dxB
  obtain ⟨-,frZ⟩ := W.stem_in dzB
  obtain ⟨stX',-⟩ := W.stem_in dx'B
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  set fs := tag0PathA M hostIn stem fringe d with hfs
  set Lx₁ := passLinks fs (stem dx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLx₁
  set tx := clearChain b 2 Ox 0 with htx
  set tx' := clearChain b 3 Ox' 0 with htx'
  set mP := T.tag0PassA M hostIn legs root stem fringe d b m with hmP
  set d' := T.tag0WriteASwept M hostIn legs root stem fringe d b m with hd'
  have inj : ∀ {a c e f : ℕ}, sweepName b a c = sweepName b e f → a = e ∧ c = f := fun h => sweepName_injective b h
  have geB : ∀ k j, b ≤ sweepName b k j := sweepName_ge b
  set E₁ := if fs = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j))
    (tag0Rename M hostIn stem fringe d b) fs (sweepName b 0 1) (sweepName b 0 2) with hE₁
  set E₂ := clearStepEvents mP b 2 Ox Lx₁ with hE₂
  set E₃ := clearStepEvents m b 3 Ox' (stem dx') with hE₃
  have eqE : T.tag0EventsA M hostIn legs root stem fringe d b m = E₁ ++ E₂ ++ E₃ := rfl
  rw [eqE,replayRecord_append,replayRecord_append]
  set L₁ := replayRecord L E₁ with hL₁
  set L₂ := replayRecord L₁ E₂ with hL₂
  -- the old ribbons of the passed leaves
  have oldsIn : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst ∧ ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters := by
    intro e he
    rw [oldsEq] at he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,hfj⟩ : ∃ j ∈ M.blackDarts, f ∈ fringe j := by
      rcases List.mem_append.mp hf with hf | hf
      · exact ⟨dx,dxB,hf⟩
      · exact ⟨dz,dzB,hf⟩
    have inR : e ∈ m.2.1.map Prod.fst := by
      rcases List.mem_append.mp hf with hf | hf
      · exact frX f hf e (leafOld_mem_ribbons f e he)
      · exact frZ f hf e (leafOld_mem_ribbons f e he)
    refine ⟨inR,?_⟩
    obtain ⟨-,-,l3,l4,-⟩ := W.leaves j hj f hfj
    simp only [leafOld,List.mem_cons] at he
    rcases he with rfl | he
    · exact l4
    · obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
      obtain ⟨w₁,w₂,-⟩ := l3.2 l hl
      rcases hel with rfl | rfl
      · exact w₂
      · rw [w₁]; exact w₂
  -- the pass
  have pass : (∀ x, (∀ j, x ≠ sweepName b 0 j) → (∀ j, x ≠ sweepName b 1 j) → L₁ x = L x) ∧
      (fs ≠ [] → (L₁ (sweepName b 0 1)).map Prod.fst = crossWord (macroWord m) (pathCrossings fs) ∧
        (L₁ (sweepName b 0 2)).map Prod.fst = crossWord (macroWord m) (pathCrossings fs) ∧
        ∀ e ∈ fs.flatMap leafOld, (L₁ (tag0Rename M hostIn stem fringe d b e)).map Prod.fst = macroWord m e) := by
    by_cases hfs : fs = []
    · have : E₁ = [] := by rw [hE₁]; exact ite_eq_left_iff.mpr fun h => absurd hfs h
      rw [hL₁,this]
      exact ⟨fun _ _ _ => rfl,fun h => absurd hfs h⟩
    have eq₁ : E₁ = passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j))
        (tag0Rename M hostIn stem fringe d b) fs (sweepName b 0 1) (sweepName b 0 2) := by
      rw [hE₁]; exact ite_eq_right_iff.mpr fun h => absurd h hfs
    have ndOld : (fs.flatMap leafOld).Nodup := by
      rw [oldsEq]
      have dzx : dz ≠ dx := by
        intro h
        have := z.vertices W.coloured
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this
        exact this.1.1 (congrArg M.vertex h)
      have sub : [dx,dz].Subperm M.blackDarts :=
        (List.nodup_cons.mpr ⟨by simp [Ne.symm dzx],List.nodup_singleton _⟩).subperm (by
          intro i hi
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
          rcases hi with rfl | rfl <;> assumption)
      obtain ⟨l,pl,sl⟩ := sub
      have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
      have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
      rw [List.flatMap_append]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
    have low : ∀ e ∈ fs.flatMap leafOld, ∀ k j, sweepName b k j ≠ e := fun e he k j h => by
      have := hb e (oldsIn e he).1; have := geB k j; omega
    obtain ⟨wB,wB',wσ,off⟩ := replay_passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j))
      (tag0Rename M hostIn stem fringe d b) (macroWord m) (fun a c h => by have := (inj h).2; omega) fs
      (sweepName b 0 1) (sweepName b 0 2) L
      (fun e he => ⟨hist e (oldsIn e he).1 (oldsIn e he).2,rfl⟩) (fun j => fresh _ (geB _ _)) (fresh _ (geB _ _))
      (fresh _ (geB _ _)) (fun e _ => fresh _ (geB _ _)) (fun h => by have := (inj h).2; omega)
      (ndOld.map fun a c h => tag0Rename_injective M hostIn stem fringe d b h)
      (fun j => ⟨fun h => by have := (inj h).1; omega,fun h => by have := (inj h).1; omega,
        fun e he => ⟨low e he _ _,fun h => by have := (inj h).1; omega⟩⟩)
      (fun e he => ⟨(low e he _ _),(low e he _ _),fun h => by have := (inj h).2; omega,
        fun h => by have := (inj h).2; omega,fun e' he' => low e' he' _ _⟩)
    rw [hL₁,eq₁]
    refine ⟨fun x h0 h1 => off x (h0 1) (h0 2) (fun h => ?_) (fun j => h1 (3 + j)),fun _ => ⟨wB,wB',wσ⟩⟩
    obtain ⟨e',-,he'⟩ := List.mem_map.mp h
    exact h0 _ he'.symm
  -- the clearing of `x`
  obtain ⟨nd₂,in₂⟩ := clearNames_props b 2 Ox h₁
  obtain ⟨nd₃,in₃⟩ := clearNames_props b 3 Ox' h₂
  have clearX : (∀ x, (∀ j, x ≠ sweepName b 2 j) → L₂ x = L₁ x) ∧
      (Lx₁ ≠ [] → ∀ w ∈ sweepName b 2 0 :: (chainMiddles tx ++ [chainOut (sweepName b 2 0) tx]),
        (L₂ w).map Prod.fst = crossWord (macroWord mP) (chainCross Lx₁)) := by
    by_cases hL : Lx₁ = []
    · have : E₂ = [] := by rw [hE₂]; unfold clearStepEvents; exact ite_eq_left_iff.mpr fun h => absurd hL h
      rw [hL₂,this]
      exact ⟨fun _ _ => rfl,fun h => absurd hL h⟩
    have eq₂ : E₂ = clearEvents (fun e => (macroWord mP e).length) (clearAux b 2 Ox) Lx₁ tx (sweepName b 2 0)
        (chainOut (sweepName b 2 0) tx) := by
      rw [hE₂]; unfold clearStepEvents; exact ite_eq_right_iff.mpr fun h => absurd h hL
    have crossCls : ∀ p ∈ chainCross Lx₁, p.1 ∈ chainYs (stem dx) ∨ (fs ≠ [] ∧ p.1 = sweepName b 0 2) := by
      intro p hp
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      have yOf : ∀ l ∈ stem dx, linkOuter l ∈ chainYs (stem dx) := fun l hl => by
        rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [hLx₁] at hl
      unfold passLinks at hl
      split_ifs at hl with hfs'
      · exact Or.inl (yOf l hl)
      · rcases List.mem_append.mp hl with hl | hl
        · exact Or.inl (yOf l hl)
        · rw [List.mem_singleton] at hl; subst hl
          exact Or.inr ⟨hfs',by simp [linkOuter]⟩
    have yLow : ∀ y ∈ chainYs (stem dx), y < b := fun y hy => hb y (stX y (List.mem_append_right _ hy))
    have slotsB : ∀ w ∈ sweepName b 2 0 :: (chainMiddles tx ++ [chainOut (sweepName b 2 0) tx]),
        ∃ j, j ≤ 2 * Ox.length ∧ w = sweepName b 2 j := by
      intro w hw
      rcases List.mem_cons.mp hw with h | h
      · exact ⟨0,by omega,h⟩
      rw [chainMiddles_last' tx _ (clearChain_ne b 2 Ox 0 h₁)] at h
      have p := clearChain_names b 2 Ox 0
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset (List.mem_append_right _ h))
      simp only [List.mem_range'_1] at hj
      exact ⟨j,by omega,rfl⟩
    have slots : ∀ w ∈ sweepName b 2 0 :: (chainMiddles tx ++ [chainOut (sweepName b 2 0) tx]),
        ∃ j, w = sweepName b 2 j := fun w hw => by
      obtain ⟨j,-,h⟩ := slotsB w hw; exact ⟨j,h⟩
    have nd₂' := List.nodup_cons.mp nd₂
    have nd₂'' := List.nodup_cons.mp nd₂'.2
    have ndW : (sweepName b 2 0 :: (chainMiddles tx ++ [chainOut (sweepName b 2 0) tx])).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_,?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact nd₂'.1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
        · rw [List.mem_singleton] at h; exact nd₂'.1 (List.mem_cons.mpr (Or.inl h))
      · refine List.nodup_append.mpr ⟨(List.nodup_append.mp nd₂''.2).2.1,List.nodup_singleton _,fun a ha c hc e => ?_⟩
        rw [List.mem_singleton] at hc; subst e; subst hc
        exact nd₂''.1 (List.mem_append_right _ ha)
    have notS01 : ∀ y ∈ chainYs (stem dx), ∀ k j, y ≠ sweepName b k j := fun y hy k j h => by
      have := yLow y hy; have := geB k j; omega
    obtain ⟨wW,off⟩ := replay_clearEvents (fun e => (macroWord mP e).length) (clearAux b 2 Ox) (macroWord mP)
      (fun a c h => by unfold clearAux at h; have := (inj h).2; omega) Lx₁ tx (sweepName b 2 0)
      (chainOut (sweepName b 2 0) tx) L₁
      (fun p hp => by
        refine ⟨?_,rfl⟩
        rcases crossCls p hp with hy | ⟨hfs',hp'⟩
        · rw [aux₁ _ hy,pass.1 _ (fun j => notS01 _ hy 0 j) (fun j => notS01 _ hy 1 j)]
          exact hist _ (stX _ (List.mem_append_right _ hy)) (by
            obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp hy
            obtain ⟨w₁,w₂,-⟩ := (W.chains dx dxB).2 l hl
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
            rcases hel with h | h <;> rw [h]
            · exact w₂
            · rw [w₁]; exact w₂)
        · rw [hp',aux₂ hfs' 2 (Or.inr rfl)]; exact (pass.2 hfs').2.1)
      (fun j => by
        unfold clearAux
        rw [pass.1 _ (fun j' h => by have := (inj h).1; omega) (fun j' h => by have := (inj h).1; omega)]
        exact fresh _ (geB _ _))
      (fun w hw => by
        obtain ⟨j,hj⟩ := slots w hw
        rw [hj,pass.1 _ (fun j' h => by have := (inj h).1; omega) (fun j' h => by have := (inj h).1; omega)]
        exact fresh _ (geB _ _))
      ndW
      (fun j => ⟨fun w hw h => by
          obtain ⟨j',hj'le,hj'⟩ := slotsB w hw
          rw [hj'] at h; unfold clearAux at h
          have h' := (inj h).2
          omega,
        fun p hp h => by
          rcases crossCls p hp with hy | ⟨-,hp'⟩
          · exact notS01 _ hy _ _ h.symm
          · rw [hp'] at h; unfold clearAux at h; have := (inj h).1; omega⟩)
      (fun w hw p hp h => by
        obtain ⟨j,hj⟩ := slots w hw
        rcases crossCls p hp with hy | ⟨-,hp'⟩
        · exact notS01 _ hy 2 j (h.symm.trans hj)
        · rw [hp',hj] at h; have := (inj h).1; omega)
    rw [hL₂,eq₂]
    exact ⟨fun x hx => off x (fun h => by obtain ⟨j,hj⟩ := slots x h; exact hx j hj)
      (fun j h => hx (2 * Ox.length + 1 + j) h),fun _ => wW⟩
  -- the clearing of `x'`
  set L₃ := replayRecord L₂ E₃ with hL₃
  have clearX' : (∀ x, (∀ j, x ≠ sweepName b 3 j) → L₃ x = L₂ x) ∧
      (stem dx' ≠ [] → ∀ w ∈ sweepName b 3 0 :: (chainMiddles tx' ++ [chainOut (sweepName b 3 0) tx']),
        (L₃ w).map Prod.fst = crossWord (macroWord m) (chainCross (stem dx'))) := by
    by_cases hL : stem dx' = []
    · have : E₃ = [] := by rw [hE₃]; unfold clearStepEvents; exact ite_eq_left_iff.mpr fun h => absurd hL h
      rw [hL₃,this]
      exact ⟨fun _ _ => rfl,fun h => absurd hL h⟩
    have eq₃ : E₃ = clearEvents (fun e => (macroWord m e).length) (clearAux b 3 Ox') (stem dx') tx' (sweepName b 3 0)
        (chainOut (sweepName b 3 0) tx') := by
      rw [hE₃]; unfold clearStepEvents; exact ite_eq_right_iff.mpr fun h => absurd h hL
    have crossY : ∀ p ∈ chainCross (stem dx'), p.1 ∈ chainYs (stem dx') := by
      intro p hp
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have yLow : ∀ y ∈ chainYs (stem dx'), y < b := fun y hy => hb y (stX' y (List.mem_append_right _ hy))
    have notS : ∀ y ∈ chainYs (stem dx'), ∀ k j, y ≠ sweepName b k j := fun y hy k j h => by
      have := yLow y hy; have := geB k j; omega
    have slotsB : ∀ w ∈ sweepName b 3 0 :: (chainMiddles tx' ++ [chainOut (sweepName b 3 0) tx']),
        ∃ j, j ≤ 2 * Ox'.length ∧ w = sweepName b 3 j := by
      intro w hw
      rcases List.mem_cons.mp hw with h | h
      · exact ⟨0,by omega,h⟩
      rw [chainMiddles_last' tx' _ (clearChain_ne b 3 Ox' 0 h₂)] at h
      have p := clearChain_names b 3 Ox' 0
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset (List.mem_append_right _ h))
      simp only [List.mem_range'_1] at hj
      exact ⟨j,by omega,rfl⟩
    have nd₃' := List.nodup_cons.mp nd₃
    have nd₃'' := List.nodup_cons.mp nd₃'.2
    have ndW : (sweepName b 3 0 :: (chainMiddles tx' ++ [chainOut (sweepName b 3 0) tx'])).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_,?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact nd₃'.1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
        · rw [List.mem_singleton] at h; exact nd₃'.1 (List.mem_cons.mpr (Or.inl h))
      · refine List.nodup_append.mpr ⟨(List.nodup_append.mp nd₃''.2).2.1,List.nodup_singleton _,fun a ha c hc e => ?_⟩
        rw [List.mem_singleton] at hc; subst e; subst hc
        exact nd₃''.1 (List.mem_append_right _ ha)
    have keep₂ : ∀ y ∈ chainYs (stem dx'), L₂ y = L y := fun y hy => by
      rw [clearX.1 _ (fun j => notS _ hy 2 j),pass.1 _ (fun j => notS _ hy 0 j) (fun j => notS _ hy 1 j)]
    obtain ⟨wW,off⟩ := replay_clearEvents (fun e => (macroWord m e).length) (clearAux b 3 Ox') (macroWord m)
      (fun a c h => by unfold clearAux at h; have := (inj h).2; omega) (stem dx') tx' (sweepName b 3 0)
      (chainOut (sweepName b 3 0) tx') L₂
      (fun p hp => by
        refine ⟨?_,rfl⟩
        have hy := crossY p hp
        rw [keep₂ _ hy]
        exact hist _ (stX' _ (List.mem_append_right _ hy)) (by
          obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp hy
          obtain ⟨w₁,w₂,-⟩ := (W.chains dx' dx'B).2 l hl
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
          rcases hel with h | h <;> rw [h]
          · exact w₂
          · rw [w₁]; exact w₂))
      (fun j => by
        unfold clearAux
        rw [clearX.1 _ (fun j' h => by have := (inj h).1; omega),
          pass.1 _ (fun j' h => by have := (inj h).1; omega) (fun j' h => by have := (inj h).1; omega)]
        exact fresh _ (geB _ _))
      (fun w hw => by
        obtain ⟨j,-,hj⟩ := slotsB w hw
        rw [hj,clearX.1 _ (fun j' h => by have := (inj h).1; omega),
          pass.1 _ (fun j' h => by have := (inj h).1; omega) (fun j' h => by have := (inj h).1; omega)]
        exact fresh _ (geB _ _))
      ndW
      (fun j => ⟨fun w hw h => by
          obtain ⟨j',hj'le,hj'⟩ := slotsB w hw
          rw [hj'] at h; unfold clearAux at h
          have h' := (inj h).2
          omega,
        fun p hp h => notS _ (crossY p hp) _ _ h.symm⟩)
      (fun w hw p hp h => by
        obtain ⟨j,-,hj⟩ := slotsB w hw
        exact notS _ (crossY p hp) 3 j (h.symm.trans hj))
    rw [hL₃,eq₃]
    exact ⟨fun x hx => off x (fun h => by obtain ⟨j,-,hj⟩ := slotsB x h; exact hx j hj)
      (fun j h => hx (2 * Ox'.length + 1 + j) h),fun _ => wW⟩
  -- the ribbons of the new drawing
  have lowAll : ∀ x, x < b → L₃ x = L x := fun x hx => by
    have ne : ∀ k j, x ≠ sweepName b k j := fun k j h => by have := geB k j; omega
    rw [clearX'.1 x (ne 3),clearX.1 x (ne 2),pass.1 x (ne 0) (ne 1)]
  rcases WV e he with ⟨hm,hw⟩ | ⟨hbe,cls⟩ | hs
  · rw [lowAll e (hb e hm),hw]
    exact hist e hm (by rw [← hw]; exact hold)
  · rcases cls with ⟨e',he',rfl,hw⟩ | ⟨hB,hw⟩ | ⟨hL,hX,hw⟩ | ⟨hL,hX,hw⟩
    · have hfs : fs ≠ [] := by intro h; rw [h] at he'; simp at he'
      rw [clearX'.1 _ (fun j h => by have := (inj h).1; omega),clearX.1 _ (fun j h => by have := (inj h).1; omega),
        hw]
      exact (pass.2 hfs).2.2 e' he'
    · rw [clearX'.1 _ (fun j h => by rcases hB with hB | hB <;> rw [hB] at h <;> have := (inj h).1 <;> omega),
        clearX.1 _ (fun j h => by rcases hB with hB | hB <;> rw [hB] at h <;> have := (inj h).1 <;> omega),hw]
      by_cases hfs : fs = []
      · have : L₁ = L := by
          rw [hL₁]
          have : E₁ = [] := by rw [hE₁]; exact ite_eq_left_iff.mpr fun h => absurd hfs h
          rw [this]; rfl
        rw [this,fresh e hbe]
        simp [hfs,pathCrossings,crossWord]
      · rcases hB with hB | hB <;> rw [hB]
        · exact (pass.2 hfs).1
        · exact (pass.2 hfs).2.1
    · have hm : e ∈ sweepName b 2 0 :: (chainMiddles tx ++ [chainOut (sweepName b 2 0) tx]) := by
        rcases hX with h | h | h
        · rw [h]; exact List.mem_cons_self
        · rw [h]; simp
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      have slot : ∃ j, e = sweepName b 2 j := by
        rcases hX with h | h | h
        · exact ⟨0,h⟩
        · exact in₂ _ (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        · exact in₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      obtain ⟨j,hj⟩ := slot
      rw [clearX'.1 _ (fun j' h => by rw [hj] at h; have := (inj h).1; omega),hw]
      exact clearX.2 hL e hm
    · have hm : e ∈ sweepName b 3 0 :: (chainMiddles tx' ++ [chainOut (sweepName b 3 0) tx']) := by
        rcases hX with h | h | h
        · rw [h]; exact List.mem_cons_self
        · rw [h]; simp
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      rw [hw]
      exact clearX'.2 hL e hm
  · exfalso
    rw [hs.1] at hold
    exact strand_not_old T _ (hold _ List.mem_cons_self)

end ReplayTable

end SymPlGH.Record.Direct
