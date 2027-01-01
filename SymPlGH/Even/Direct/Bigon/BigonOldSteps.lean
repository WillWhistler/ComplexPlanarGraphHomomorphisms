module

public import SymPlGH.Even.Direct.OldSteps

/-!
# The steps of the black bigon move write junctions on old words

See Section 14. The steps proper to the black bigon move
are `OldSteps`: the plane slides of the sweep and the deletion of the face, the two halves of the preparation of an
endpoint (`sideA_oldSteps`, `sidesX_oldSteps`, `sidesY_oldSteps`) and the closing of the face (`oldSteps_closeFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Deleting a face writes junctions on old words without renaming. -/
theorem oldSteps_deleteFace (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) :=
  OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by rw [T.nonPhys_deleteFace,List.append_nil])
    fun _ hv => absurd hv List.not_mem_nil) rfl

/-- Sliding after a plane writes junctions on old words, with a transposition as renaming. -/
theorem oldSteps_slideAfterPlane (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.OldSteps ws e₀ (Equiv.swap b₀ bin) m
      (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) :=
  OldSteps.of_adds T (AddsOldJunctions.of_rename T (T.nonPhys_slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout
    bin bout b₀ g others dec)) rfl

/-- Sliding before a plane writes junctions on old words, with a transposition as renaming. -/
theorem oldSteps_slideBeforePlane (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.OldSteps ws e₀ (Equiv.swap b₀ bout) m
      (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) :=
  OldSteps.of_adds T (AddsOldJunctions.of_rename T (T.nonPhys_slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout
    bin bout b₀ g others dec)) rfl

/-! ## The preparation of an endpoint and the closing of the face -/

/-- **The second half of the preparation of `x`** writes junctions on old words when its chain carries old words. -/
theorem oldSteps_sideBX (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (h : NamesOK m)
    (pos : 0 < m.1.length) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ)
    (oldCross : ∀ e ∈ (chainCross L).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) :
    T.OldSteps ws e₀ (fun x => x) m (T.sideBX m t ℓ f rest L base K e₀) := by
  unfold sideBX
  exact ((T.oldSteps_permCopy ws e₀ m _ _).trans T (T.oldSteps_clearOpt ws (T.permCopy m _ _) pre (T.namesOK_permCopy h _ _) pos t f L
    _ _ _ e₀ fun e he a ha => by rw [T.permCopy_word] at ha; exact oldCross e he a ha)).trans T
    (T.oldSteps_permCopy ws e₀ _ _ _)

/-- **The second half of the preparation of `y`** writes junctions on old words when its chain carries old words. -/
theorem oldSteps_sideBY (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (h : NamesOK m)
    (pos : 0 < m.1.length) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ)
    (oldCross : ∀ e ∈ (chainCross L).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) :
    T.OldSteps ws e₀ (fun x => x) m (T.sideBY m t ℓ f rest L base K e₀) := by
  unfold sideBY
  exact ((T.oldSteps_permCopy ws e₀ m _ _).trans T (T.oldSteps_clearOpt ws (T.permCopy m _ _) pre (T.namesOK_permCopy h _ _) pos t f L
    _ _ _ e₀ fun e he a ha => by rw [T.permCopy_word] at ha; exact oldCross e he a ha)).trans T
    (T.oldSteps_permCopy ws e₀ _ _ _)

/-- **The first half of the preparation of an endpoint** (Section 14) writes junctions on old words: the
strip on the empty word, then the clearing of the stem of the corner of the face, whose new strip reads the empty word
and whose other strips carry old words. -/
theorem sideA_oldSteps (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (wf : m.WellFormed) (t : Bool)
    (ra : ℕ) (others : List ℕ) (La : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    T.OldSteps ws e₀ (fun x => x) m (T.sideA m t ra others La base K e₀) := by
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have ysIn : ∀ x ∈ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip t) ra La x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) p hp'
  have nd3 : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,
      and_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have wra : macroWord m ra = [(T.L.strand t,false)] := cwA.1 ra (by cases La <;> simp [linkLegs])
  obtain ⟨-,wf₁,-,keep₁,-,-,wy,-,prog₁⟩ := T.insertStrip_spec m wf t ra (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ others (linkNodes (T.strip t) ra La ++ Y) hn wra (fun e he => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl <;> exact newK _) nd3 empty helen
  set m₁ := T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others with hm₁
  have oldCross : ∀ e ∈ (chainCross ((sweepName base K 1,sweepName base K 2,ra,false) :: La)).map Prod.fst,
      ∀ a ∈ macroWord m₁ e, a.1 ∈ T.oldLetters := by
    intro e he a ha
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    rcases List.mem_cons.mp hl with rfl | hl
    · simp only [linkOuter,Bool.false_eq_true,↓reduceIte] at ha
      rw [wy] at ha
      exact absurd ha List.not_mem_nil
    · obtain ⟨wl,ol,-⟩ := cwA.2 l hl
      have y₁ : l.1 ∈ chainYs La := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs La := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rcases linkOuter_mem l with h | h <;> rw [h] at ha
      · rw [(keep₁ _ (ysIn _ y₁)).2] at ha; exact ol a ha
      · rw [(keep₁ _ (ysIn _ y₂)).2,wl] at ha; exact ol a ha
  have pre₁ : ∃ more, m₁.1 = ws ++ more := by rw [prog₁]; exact pre
  have pos₁ : 0 < m₁.1.length := by rw [prog₁]; omega
  unfold sideA
  rw [← hm₁]
  exact (T.oldSteps_insertStrip ws m t ra _ _ _ e₀ others helen empty).trans T
    (T.oldSteps_clearOpt ws m₁ pre₁ (NamesOK.of_wellFormed wf₁) pos₁ t (sweepName base K 0)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ _ _ e₀ oldCross)

/-- **The preparation of the endpoint `x`** (Section 14) writes junctions on old words. -/
theorem sidesX_oldSteps (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (wf : m.WellFormed) (t : Bool)
    (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.OldSteps ws e₀ (fun x => x) m (T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀) := by
  have sA := T.sideA_oldSteps ws m pre wf t ra (os ++ [rb]) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ hn cwA fresh
    empty helen
  obtain ⟨-,wf₅,-,-,-,cwLB,-,-,-,-,len₅⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact sA.trans T (T.oldSteps_sideBX ws _ (sA.pre T pre) (NamesOK.of_wellFormed wf₅) (by omega) t _ _ _ _ base (K+2)
    e₀ (chainCross_old cwLB))

/-- **The preparation of the endpoint `y`** (Section 14) writes junctions on old words. -/
theorem sidesY_oldSteps (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (wf : m.WellFormed) (t : Bool)
    (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.OldSteps ws e₀ (fun x => x) m (T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) (2 * os.length + 1)) (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
      ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb) base (K+2)
      e₀) := by
  have sA := T.sideA_oldSteps ws m pre wf t ra (rb :: os) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ hn cwA fresh
    empty helen
  obtain ⟨-,wf₅,-,-,-,cwLB,-,-,-,-,len₅⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact sA.trans T (T.oldSteps_sideBY ws _ (sA.pre T pre) (NamesOK.of_wellFormed wf₅) (by omega) t _ _ _ _ base (K+2)
    e₀ (chainCross_old cwLB))

end ReplayTable

end SymPlGH.Record.Direct
