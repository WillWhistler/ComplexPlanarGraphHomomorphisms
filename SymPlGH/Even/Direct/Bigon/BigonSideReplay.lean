module

public import SymPlGH.Even.Direct.StepReplayClear
public import SymPlGH.Even.Direct.Degree.DegreeTwoNamesA
public import SymPlGH.Even.Direct.Bigon.BigonTag1
public import SymPlGH.Even.Direct.Bigon.BigonSides

/-!
# The replay of the preparation of an endpoint

See Section 14. The first half of the preparation of
an endpoint (`sideA`: the strip on the empty word, then the clearing of the stem of the corner of the face at the next
step) and the second half (`sideBX`, `sideBY`: a clearing between two reorderings of the COPY node) keep labelled words
that reproduce the ribbons of old letters, with the events of their clearings, when the labels are empty on the names
of their steps; they change no label off those names (`sideA_replays`, `sideBX_replays`, `sideBY_replays`,
`sidesX_replays`, `sidesY_replays`). So does the clearing of the one strip of one side at the closing of the face
(`clearSide_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The outputs of a clearing along a reversed chain lie at the slots up to twice the number of its legs. -/
theorem clearChainRev_slots (base K : ℕ) (os : List ℕ) :
    ∀ w ∈ sweepName base K 0 :: (chainMiddles (clearChainRev base K os) ++
      [chainOut (sweepName base K 0) (clearChainRev base K os)]), ∃ j, j ≤ 2 * os.length ∧ w = sweepName base K j := by
  have outs := revChain_out (clearChain base K os.reverse 0)
  have out : chainOut (sweepName base K 0) (clearChainRev base K os) =
      chainOut (sweepName base K 0) (clearChain base K os.reverse 0) := chainOut_of_outs _ _ _ outs
  have mid : chainMiddles (clearChainRev base K os) = chainMiddles (clearChain base K os.reverse 0) :=
    chainMiddles_of_outs _ _ outs
  have len : os.reverse.length = os.length := List.length_reverse
  intro w hw
  rw [mid,out] at hw
  rcases List.mem_cons.mp hw with h | hw
  · exact ⟨0,Nat.zero_le _,h⟩
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j,hj,e⟩ := clearNames_le base K os.reverse w (Or.inr (Or.inr (Or.inl h)))
    exact ⟨j,by omega,e⟩
  · obtain ⟨j,hj,e⟩ := clearNames_le base K os.reverse w (Or.inr (Or.inl (List.mem_singleton.mp h)))
    exact ⟨j,by omega,e⟩

/-- The auxiliary clearing names are injective. -/
theorem clearAux_injective (base K : ℕ) (os : List ℕ) : Function.Injective (clearAux base K os) := fun a c h => by
  unfold clearAux at h
  have := (sweepName_injective base h).2
  omega

/-- The auxiliary names of the events of a clearing along a reversed chain are none of its outputs. -/
theorem clearAux_apart (base K : ℕ) (os : List ℕ) :
    ∀ j, ∀ w ∈ sweepName base K 0 :: (chainMiddles (clearChainRev base K os) ++
      [chainOut (sweepName base K 0) (clearChainRev base K os)]), clearAux base K os j ≠ w := by
  intro j w hw h
  obtain ⟨j',hj',e⟩ := clearChainRev_slots base K os w hw
  unfold clearAux at h
  rw [e] at h
  have := (sweepName_injective base h).2
  omega

/-- The auxiliary names of the events of a clearing are none of its outputs. -/
theorem clearAux_apart_chain (base K : ℕ) (os : List ℕ) :
    ∀ j, ∀ w ∈ sweepName base K 0 :: (chainMiddles (clearChain base K os 0) ++
      [chainOut (sweepName base K 0) (clearChain base K os 0)]), clearAux base K os j ≠ w := by
  intro j w hw h
  have hw' : w = sweepName base K 0 ∨ w = chainOut (sweepName base K 0) (clearChain base K os 0) ∨
      w ∈ chainMiddles (clearChain base K os 0) ∨ w ∈ (clearChain base K os 0).map (·.2.1) := by
    rcases List.mem_cons.mp hw with h' | hw
    · exact Or.inl h'
    rcases List.mem_append.mp hw with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inl (List.mem_singleton.mp h'))
  obtain ⟨j',hj',e⟩ := clearNames_le base K os w hw'
  unfold clearAux at h
  rw [e] at h
  have := (sweepName_injective base h).2
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The replay of the first half of the preparation of an endpoint** (Section 14): the strip on the empty word
at the step `K`, then the clearing of the stem at the step `K + 1`. -/
theorem sideA_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) (emptyL : ∀ j, L (sweepName base (K+1) j) = []) :
    ReplaysOn T.oldLetters (T.sideA m t ra others La base K e₀)
      (replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La))) ∧
    ∀ x, (∀ j, x ≠ sweepName base (K+1) j) →
      replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La))
        x = L x := by
  obtain ⟨wra,new3,nd3,-,-,wf₁,hn₁,nd₁,cw₁,fresh₁,-,-,-,-⟩ :=
    T.sideA_steps m wf t ra others La Y base K e₀ hn nd cwA fresh empty helen
  have rep₁ := T.replaysOn_insertStrip m wf t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
    others (linkNodes (T.strip t) ra La ++ Y) hn wra new3 nd3 empty helen rep f₁ f₂
  set m₁ := T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others with hm₁
  unfold sideA clearStepEventsRev
  rw [← hm₁]
  simp only [List.cons_ne_nil,↓reduceIte]
  exact T.clearChainGen_replays m₁ wf₁ t (sweepName base K 0) others
    ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ base (K+1) e₀ (List.cons_ne_nil _ _)
    (clearChainRev base (K+1) others) (stepChain_rev base (K+1) others one) hn₁ nd₁ cw₁ fresh₁
    (clearAux base (K+1) others) (clearAux_injective base (K+1) others) (fun j => ⟨_,rfl⟩)
    (clearAux_apart base (K+1) others) L rep₁ emptyL

/-- **The replay of the second half of the preparation of `x`** (Section 14). -/
theorem sideBX_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (Lk : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : Lk ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f Lk) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f Lk ++ chainYs Lk)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    ReplaysOn T.oldLetters (T.sideBX m t ℓ f rest Lk base K e₀)
      (replayRecord L (clearStepEventsRev m base K (ℓ :: rest) Lk)) ∧
    ∀ x, (∀ j, x ≠ sweepName base K j) → replayRecord L (clearStepEventsRev m base K (ℓ :: rest) Lk) x = L x := by
  unfold sideBX clearStepEventsRev
  simp only [lne,↓reduceIte]
  exact T.clearRot_replays m wf t f (ℓ :: (rest ++ [f])) (ℓ :: rest) Lk Z base K e₀ lne _
    (stepChain_rev base K (ℓ :: rest) (List.cons_ne_nil _ _)) (List.perm_append_singleton f (ℓ :: rest)) hn nd cw
    fresh _ (clearAux base K (ℓ :: rest)) (clearAux_injective base K _) (fun j => ⟨_,rfl⟩) (clearAux_apart base K _)
    L rep emptyL

/-- **The replay of the second half of the preparation of `y`** (Section 14). -/
theorem sideBY_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (Lk : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : Lk ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f Lk) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f Lk ++ chainYs Lk)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    ReplaysOn T.oldLetters (T.sideBY m t ℓ f rest Lk base K e₀)
      (replayRecord L (clearStepEventsRev m base K (rest ++ [ℓ]) Lk)) ∧
    ∀ x, (∀ j, x ≠ sweepName base K j) → replayRecord L (clearStepEventsRev m base K (rest ++ [ℓ]) Lk) x = L x := by
  have pe : (rest ++ [ℓ]).Perm (ℓ :: rest) := List.perm_append_singleton ℓ rest
  have pr : (ℓ :: f :: rest).Perm (f :: (rest ++ [ℓ])) := (List.Perm.swap f ℓ rest).trans (List.Perm.cons f pe.symm)
  have nd' : ((rest ++ [ℓ]) ++ (linkLegs f Lk ++ chainYs Lk)).Nodup := (pe.append_right _).nodup_iff.mpr nd
  unfold sideBY clearStepEventsRev
  simp only [lne,↓reduceIte]
  exact T.clearRot_replays m wf t f (ℓ :: f :: rest) (rest ++ [ℓ]) Lk Z base K e₀ lne _
    (stepChain_rev base K (rest ++ [ℓ]) (by simp)) pr hn nd' cw fresh _ (clearAux base K (rest ++ [ℓ]))
    (clearAux_injective base K _) (fun j => ⟨_,rfl⟩) (clearAux_apart base K _) L rep emptyL

/-- **The replay of the preparation of the endpoint `x`** (Section 14): its two clearings at the steps
`K + 1` and `K + 2`. -/
theorem sidesX_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) (emptyL : ∀ k' j, K < k' → L (sweepName base k' j) = []) :
    ReplaysOn T.oldLetters (T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀)
      (replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA m t ra (os ++ [rb]) La base K e₀) base (K+2)
          (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb))) ∧
    ∀ x, (∀ k' j, K + 1 ≤ k' → k' ≤ K + 2 → x ≠ sweepName base k' j) →
      replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA m t ra (os ++ [rb]) La base K e₀) base (K+2)
          (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb)) x = L x := by
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  obtain ⟨rA,offA⟩ := T.sideA_replays m wf t ra (os ++ [rb]) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp)
    hn nd cwA fresh empty helen L rep f₁ f₂ fun j => emptyL (K+1) j (by omega)
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,-,ndOut₅,-,-,-⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  have emptyA : ∀ j, replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0)
      (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) (sweepName base (K+2) j) = [] := fun j => by
    rw [offA _ fun j' h => by have := (sweepName_injective base h).1; omega]
    exact emptyL (K+2) j (by omega)
  obtain ⟨rB,offB⟩ := T.sideBX_replays _ wf₅ t (linkEnd ra La) (sweepName base (K+1) 1) _ _ _ base (K+2) e₀
    (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB fresh₅ _ rA emptyA
  rw [replayRecord_append]
  refine ⟨rB,fun x hx => ?_⟩
  rw [offB x fun j => hx (K+2) j (by omega) le_rfl,offA x fun j => hx (K+1) j le_rfl (by omega)]

/-- **The replay of the preparation of the endpoint `y`** (Section 14): its two clearings at the steps
`K + 1` and `K + 2`. -/
theorem sidesY_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) (emptyL : ∀ k' j, K < k' → L (sweepName base k' j) = []) :
    ReplaysOn T.oldLetters (T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) (2 * os.length + 1)) (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
      ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb) base (K+2) e₀)
      (replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA m t ra (rb :: os) La base K e₀) base (K+2)
          (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
          ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb))) ∧
    ∀ x, (∀ k' j, K + 1 ≤ k' → k' ≤ K + 2 → x ≠ sweepName base k' j) →
      replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA m t ra (rb :: os) La base K e₀) base (K+2)
          (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
          ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb)) x =
        L x := by
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  obtain ⟨rA,offA⟩ := T.sideA_replays m wf t ra (rb :: os) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀
    (List.cons_ne_nil _ _) hn nd cwA fresh empty helen L rep f₁ f₂ fun j => emptyL (K+1) j (by omega)
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,-,ndOut₅,-,-,-⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  have emptyA : ∀ j, replayRecord L (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0)
      (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) (sweepName base (K+2) j) = [] := fun j => by
    rw [offA _ fun j' h => by have := (sweepName_injective base h).1; omega]
    exact emptyL (K+2) j (by omega)
  obtain ⟨rB,offB⟩ := T.sideBY_replays _ wf₅ t (linkEnd ra La) _ _ _ _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅
    ndOut₅ cwLB fresh₅ _ rA emptyA
  rw [replayRecord_append]
  refine ⟨rB,fun x hx => ?_⟩
  rw [offB x fun j => hx (K+2) j (by omega) le_rfl,offA x fun j => hx (K+1) j le_rfl (by omega)]

/-- **The replay of the clearing of the one strip of one side** (Section 14). -/
theorem clearSide_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (W : SlideSide) (os : List ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : os ≠ [])
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    ReplaysOn T.oldLetters (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] (clearChain base K os 0)
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀)
      (replayRecord L (clearStepEvents m base K os [(W.y₁,W.y₂,W.ℓ,false)])) ∧
    ∀ x, (∀ j, x ≠ sweepName base K j) →
      replayRecord L (clearStepEvents m base K os [(W.y₁,W.y₂,W.ℓ,false)]) x = L x := by
  obtain ⟨nd',cw⟩ := T.clearSide_link m t W os nd wℓ wn wy oldY basedY
  unfold clearStepEvents
  simp only [List.cons_ne_nil,↓reduceIte]
  exact T.clearChainGen_replays m wf t W.n os [(W.y₁,W.y₂,W.ℓ,false)] Y base K e₀ (List.cons_ne_nil _ _)
    (clearChain base K os 0) (stepChain_clearChain base K os one) hn nd' cw fresh (clearAux base K os)
    (clearAux_injective base K os) (fun j => ⟨_,rfl⟩) (clearAux_apart_chain base K os) L rep emptyL

end ReplayTable

end SymPlGH.Record.Direct
