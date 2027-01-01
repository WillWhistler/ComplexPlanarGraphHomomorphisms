module

public import SymPlGH.Even.Direct.ClearChainCarries

/-!
# The preparation of an endpoint of the black bigon move carries the label invariants

Lemmas 14.7, 14.9 and 14.23. The preparation of an endpoint
of the black bigon move inserts a strip on the empty word and clears the stem of the corner of the face
(`ReplayTable.sideA_carries`), then clears the stem of the bare corner between two reorderings of the COPY node
(`ReplayTable.sideBX_carries`, `ReplayTable.sideBY_carries`). Each half carries the label invariants and keeps the
replay facts, and so do both halves at the endpoints `x` and `y` (`ReplayTable.sidesX_carries`,
`ReplayTable.sidesY_carries`), on the hypotheses of the replays of the value layer (`sidesX_replays`,
`sidesY_replays`). Each also carries the owner labels, from the same derivation (`ReplayTable.sideA_carriesOwners`,
`ReplayTable.sideBX_carriesOwners`, `ReplayTable.sideBY_carriesOwners`, `ReplayTable.sidesX_carriesOwners`,
`ReplayTable.sidesY_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The new legs of the clearing at `x`, read from the new leg of the corner of the face, are those of the COPY node
listing the new leg of the last other leg first. -/
theorem sideBX_legsPerm (base K e ℓ : ℕ) (rest : List ℕ) :
    (e :: (clearChainRev base K (ℓ :: rest)).map (·.2.1)).Perm
      (sweepName base K (2 * rest.length + 1) ::
        (((clearChain base K rest.reverse 0).map (·.2.1)).reverse ++ [e])) := by
  have hcs : clearChain base K (ℓ :: rest).reverse 0 = clearChain base K rest.reverse 0 ++
      [(ℓ, sweepName base K (2 * rest.length + 1), sweepName base K (2 * rest.length + 2))] := by
    rw [List.reverse_cons, clearChain_append_single]; simp
  rw [clearChainRev_new, hcs, List.perm_iff_count]; intro a
  simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.count_cons, List.count_append, List.count_nil, List.count_reverse]
  omega

/-- The new legs of the clearing at `y`, read from the new leg of the corner of the face, are those of the COPY node
listing the new leg of the bare corner first. -/
theorem sideBY_legsPerm (base K e ℓ : ℕ) (rest : List ℕ) :
    (e :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1)).Perm
      (sweepName base K 1 :: e :: ((clearChain base K rest.reverse 2).map (·.2.1)).reverse) := by
  have hcs : clearChain base K (rest ++ [ℓ]).reverse 0 =
      (ℓ, sweepName base K 1, sweepName base K 2) :: clearChain base K rest.reverse 2 := by simp [clearChain]
  rw [clearChainRev_new, hcs, List.perm_iff_count]; intro a
  simp only [List.map_cons, List.reverse_cons, List.count_cons, List.count_append, List.count_nil,
    List.count_reverse]
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The first half of the preparation of an endpoint carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.7, 14.23 and 14.34): the strip on the empty word at the step `K`, then the clearing of the
stem at
the step `K + 1`; the replay changes no label off the step `K + 1`. -/
theorem sideA_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ)
    (La : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (wO : ∀ o ∈ others, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
      (sweepName base K 1) (sweepName base K 2) e₀ others) base (K+1) others
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La)))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) (emptyL : ∀ j, L (sweepName base (K+1) j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.sideA st.1 t ra others La base K e₀)
        (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
          e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La))) ∧
      LabelReplay T (st.afterMove (T.sideA st.1 t ra others La base K e₀)
        (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
          e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La)))
        (replayRecord L (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1)
          (sweepName base K 2) e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La)))
        ∧
      ∀ x, (∀ j, x ≠ sweepName base (K+1) j) →
        replayRecord L (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1)
          (sweepName base K 2) e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La))
          x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.sideA st.1 t ra others La base K e₀)
        (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
          e₀ others) base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La))) := by
  obtain ⟨wra,new3,nd3,-,-,wf₁,hn₁,nd₁,cw₁,fresh₁,-,keepO,emp₁,len₁⟩ :=
    T.sideA_steps st.1 wf t ra others La Y base K e₀ hn nd cwA fresh empty helen
  -- the strip on the empty word
  have phys : ∀ e ∈ others, ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters := fun e he a ha => by
    rw [wO e he, List.mem_singleton] at ha
    rw [ha]
    exact T.strand_notOld t
  have rec₀ : WiringWellFormed st.wiring := wiringWellFormed_of_append_left rec
  obtain ⟨c₁, lr₁⟩ := T.insertStrip_carries listOne tsrc st t ra (sweepName base K 0) (sweepName base K 1)
    (sweepName base K 2) e₀ others rec₀ wf (linkNodes (T.strip t) ra La ++ Y) hn wra new3 nd3 empty helen phys lr f₁ f₂
  set m₁ := T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others
    with hm₁
  set st₁ := st.afterMove m₁ [] with hst₁
  have o₁ : CarriesOwners T listOne tsrc st st₁ := fun _ hs =>
    T.insertStrip_owners listOne tsrc st t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others
      rec₀ wf (linkNodes (T.strip t) ra La ++ Y) hn wra new3 nd3 empty helen phys (lr.nil f₁) (lr.nil f₂) hs
  -- the clearing of the stem of `ra` on the new drawing
  have wO₁ : ∀ o ∈ others, macroWord m₁ o = [(T.L.strand t,false)] := fun o ho => (keepO o ho).trans (wO o ho)
  have hE : clearEvents (fun e => (macroWord st₁.1 e).length) (clearAux base (K+1) others)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La) (clearChainRev base (K+1) others)
      (sweepName base (K+1) 0) (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) =
      clearStepEventsRev m₁ base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La) := by
    unfold clearStepEventsRev
    simp only [List.cons_ne_nil, ↓reduceIte]
    rfl
  obtain ⟨⟨c₂, lr₂, off⟩, o₂⟩ := T.clearChainGen_carriesOwners listOne tsrc st₁ wf₁ t (sweepName base K 0) others
    ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ base (K+1) e₀ (List.cons_ne_nil _ _)
    (clearChainRev base (K+1) others) (stepChain_rev base (K+1) others one) hn₁ nd₁ cw₁ wO₁ fresh₁ emp₁ len₁ mates
    (clearAux base (K+1) others) (clearAux_injective base (K+1) others) (fun j => ⟨_,rfl⟩)
    (clearAux_apart base (K+1) others) (clearAux_legs base (K+1) others)
    (show WiringWellFormed ((st.wiring ++ []) ++ clearEvents (fun e => (macroWord st₁.1 e).length)
        (clearAux base (K+1) others) ((sweepName base K 1,sweepName base K 2,ra,false) :: La)
        (clearChainRev base (K+1) others) (sweepName base (K+1) 0)
        (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others))) by
      rw [List.append_nil, hE]; exact rec)
    lr₁ emptyL
  have e₂ : st₁.afterMove (T.clearOpt st₁.1 t (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) ::
      La) (clearChainRev base (K+1) others) (sweepName base (K+1) 0)
      (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) e₀)
      (clearEvents (fun e => (macroWord st₁.1 e).length) (clearAux base (K+1) others)
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La) (clearChainRev base (K+1) others)
        (sweepName base (K+1) 0) (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others))) =
      st.afterMove (T.sideA st.1 t ra others La base K e₀)
        (clearStepEventsRev m₁ base (K+1) others ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) := by
    rw [hst₁, MacroState.afterMove_afterMove, List.nil_append, hE]
    rfl
  rw [e₂, hE] at lr₂
  rw [hE] at off
  exact ⟨⟨(c₁.trans c₂).of_eq e₂, lr₂, off⟩, (CarriesOwners.trans c₁ o₁ o₂).of_eq e₂⟩

/-- **The second half of the preparation of `x` carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.23 and 14.34): the clearing of the stem of the bare corner `f` at the step `K`, between two
reorderings of the COPY node. -/
theorem sideBX_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ)
    (Lk : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ) (lne : Lk ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f Lk) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f Lk ++ chainYs Lk)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (wO : ∀ o ∈ ℓ :: rest, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ clearStepEventsRev st.1 base K (ℓ :: rest) Lk))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.sideBX st.1 t ℓ f rest Lk base K e₀)
        (clearStepEventsRev st.1 base K (ℓ :: rest) Lk)) ∧
      LabelReplay T (st.afterMove (T.sideBX st.1 t ℓ f rest Lk base K e₀)
        (clearStepEventsRev st.1 base K (ℓ :: rest) Lk))
        (replayRecord L (clearStepEventsRev st.1 base K (ℓ :: rest) Lk)) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearStepEventsRev st.1 base K (ℓ :: rest) Lk) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.sideBX st.1 t ℓ f rest Lk base K e₀)
        (clearStepEventsRev st.1 base K (ℓ :: rest) Lk)) := by
  unfold clearStepEventsRev at rec
  unfold sideBX clearStepEventsRev
  simp only [lne, ↓reduceIte] at rec ⊢
  exact T.clearRot_carriesOwners listOne tsrc st wf t f (ℓ :: (rest ++ [f])) (ℓ :: rest) Lk Z base K e₀ lne _
    (stepChain_rev base K (ℓ :: rest) (List.cons_ne_nil _ _)) (List.perm_append_singleton f (ℓ :: rest)) hn nd cw wO
    fresh empty helen mates _ (sideBX_legsPerm base K (linkEnd f Lk) ℓ rest) (clearAux base K (ℓ :: rest))
    (clearAux_injective base K _) (fun j => ⟨_,rfl⟩) (clearAux_apart base K _) (clearAux_legs base K _) rec lr emptyL

/-- **The second half of the preparation of `y` carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.23 and 14.34): the clearing of the stem of the bare corner `f` at the step `K`, between two
reorderings of the COPY node. -/
theorem sideBY_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ)
    (Lk : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ) (lne : Lk ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f Lk) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f Lk ++ chainYs Lk)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (wO : ∀ o ∈ ℓ :: rest, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ clearStepEventsRev st.1 base K (rest ++ [ℓ]) Lk))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.sideBY st.1 t ℓ f rest Lk base K e₀)
        (clearStepEventsRev st.1 base K (rest ++ [ℓ]) Lk)) ∧
      LabelReplay T (st.afterMove (T.sideBY st.1 t ℓ f rest Lk base K e₀)
        (clearStepEventsRev st.1 base K (rest ++ [ℓ]) Lk))
        (replayRecord L (clearStepEventsRev st.1 base K (rest ++ [ℓ]) Lk)) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearStepEventsRev st.1 base K (rest ++ [ℓ]) Lk) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.sideBY st.1 t ℓ f rest Lk base K e₀)
        (clearStepEventsRev st.1 base K (rest ++ [ℓ]) Lk)) := by
  have pe : (rest ++ [ℓ]).Perm (ℓ :: rest) := List.perm_append_singleton ℓ rest
  have pr : (ℓ :: f :: rest).Perm (f :: (rest ++ [ℓ])) := (List.Perm.swap f ℓ rest).trans (List.Perm.cons f pe.symm)
  have nd' : ((rest ++ [ℓ]) ++ (linkLegs f Lk ++ chainYs Lk)).Nodup := (pe.append_right _).nodup_iff.mpr nd
  unfold clearStepEventsRev at rec
  unfold sideBY clearStepEventsRev
  simp only [lne, ↓reduceIte] at rec ⊢
  exact T.clearRot_carriesOwners listOne tsrc st wf t f (ℓ :: f :: rest) (rest ++ [ℓ]) Lk Z base K e₀ lne _
    (stepChain_rev base K (rest ++ [ℓ]) (by simp)) pr hn nd' cw (fun o ho => wO o (pe.subset ho)) fresh empty helen
    mates _ (sideBY_legsPerm base K (linkEnd f Lk) ℓ rest) (clearAux base K (rest ++ [ℓ]))
    (clearAux_injective base K _) (fun j => ⟨_,rfl⟩) (clearAux_apart base K _) (clearAux_legs base K _) rec lr emptyL

/-- **The preparation of the endpoint `x` carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.9, 14.23 and 14.34): its first half at the steps `K` and `K + 1`, its second half at the
step `K + 2`, on the hypotheses of `sidesX_replays`; the replay changes no label off the steps `K + 1` and `K + 2`. -/
theorem sidesX_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ)
    (La Lb : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : st.1.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
      (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
      clearStepEventsRev (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) base (K+2)
        (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
        ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb))))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) (emptyL : ∀ k' j, K < k' → L (sweepName base k' j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.sideBX (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) t
        (linkEnd ra La) (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
        ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀)
      (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) base (K+2)
          (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb))) ∧
      LabelReplay T (st.afterMove (T.sideBX (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) t
        (linkEnd ra La) (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
        ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀)
      (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) base (K+2)
          (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb)))
      (replayRecord L (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) base (K+2)
          (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb))) ∧
      ∀ x, (∀ k' j, K + 1 ≤ k' → k' ≤ K + 2 → x ≠ sweepName base k' j) →
        replayRecord L (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
          (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
            ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
          clearStepEventsRev (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) base (K+2)
            (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
            ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.sideBX (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) t
        (linkEnd ra La) (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
        ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀)
      (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (os ++ [rb])) base (K+1) (os ++ [rb])
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (os ++ [rb]) La base K e₀) base (K+2)
          (linkEnd ra La :: ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb))) := by
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ os ++ [rb], macroWord st.1 o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact wO o ho
    · rw [List.mem_singleton.mp ho]; exact cwB.1 rb (head_mem_linkLegs rb Lb)
  obtain ⟨⟨cA, lrA, offA⟩, oA⟩ := T.sideA_carriesOwners listOne tsrc st wf t ra (os ++ [rb]) La
    (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp) hn nd cwA wO' fresh empty helen mates
    (wiringWellFormed_of_append_left (by rw [List.append_assoc]; exact rec)) lr f₁ f₂
    fun j => emptyL (K+1) j (by omega)
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,wO₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAX_spec st.1 wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  set stA := st.afterMove (T.sideA st.1 t ra (os ++ [rb]) La base K e₀)
    (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
      (os ++ [rb])) base (K+1) (os ++ [rb]) ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) with hstA
  obtain ⟨⟨cB, lrB, offB⟩, oB⟩ := T.sideBX_carriesOwners listOne tsrc stA wf₅ t (linkEnd ra La)
    (sweepName base (K+1) 1) _ _ (Y ++ J₅) base (K+2) e₀ (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wO₅ fresh₅ emp₅ len₅
    mates (by have h := rec; rw [← List.append_assoc] at h; exact h) lrA fun j =>
      (offA _ fun j' h => by have := (sweepName_injective base h).1; omega).trans (emptyL (K+2) j (by omega))
  refine ⟨⟨(cA.trans cB).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_, fun x hx => ?_⟩,
    (CarriesOwners.trans cA oA oB).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
  · rw [replayRecord_append]
    exact lrB.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
  · rw [replayRecord_append]
    exact (offB x fun j => hx (K+2) j (by omega) le_rfl).trans (offA x fun j => hx (K+1) j le_rfl (by omega))

/-- **The preparation of the endpoint `y` carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.9, 14.23 and 14.34): its first half at the steps `K` and `K + 1`, its second half at the
step `K + 2`, on the hypotheses of `sidesY_replays`; the replay changes no label off the steps `K + 1` and `K + 2`. -/
theorem sidesY_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ)
    (La Lb : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : st.1.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
      (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
      clearStepEventsRev (T.sideA st.1 t ra (rb :: os) La base K e₀) base (K+2)
        (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
        ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb))))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) (emptyL : ∀ k' j, K < k' → L (sweepName base k' j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.sideBY (T.sideA st.1 t ra (rb :: os) La base K e₀) t
        (linkEnd ra La) (sweepName base (K+1) (2 * os.length + 1))
        (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
        ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb)
        base (K+2) e₀)
      (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (rb :: os) La base K e₀) base (K+2)
          (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
          ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb))) ∧
      LabelReplay T (st.afterMove (T.sideBY (T.sideA st.1 t ra (rb :: os) La base K e₀) t
        (linkEnd ra La) (sweepName base (K+1) (2 * os.length + 1))
        (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
        ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb)
        base (K+2) e₀)
      (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (rb :: os) La base K e₀) base (K+2)
          (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
          ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb)))
      (replayRecord L (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (rb :: os) La base K e₀) base (K+2)
          (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
          ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb))) ∧
      ∀ x, (∀ k' j, K + 1 ≤ k' → k' ≤ K + 2 → x ≠ sweepName base k' j) →
        replayRecord L (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
          (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
            ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
          clearStepEventsRev (T.sideA st.1 t ra (rb :: os) La base K e₀) base (K+2)
            (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
            ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb)) x =
          L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.sideBY (T.sideA st.1 t ra (rb :: os) La base K e₀) t
        (linkEnd ra La) (sweepName base (K+1) (2 * os.length + 1))
        (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
        ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb)
        base (K+2) e₀)
      (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0)
        (sweepName base K 1) (sweepName base K 2) e₀ (rb :: os)) base (K+1) (rb :: os)
          ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
        clearStepEventsRev (T.sideA st.1 t ra (rb :: os) La base K e₀) base (K+2)
          (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse ++ [linkEnd ra La])
          ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb))) := by
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons]
    omega
  have wO' : ∀ o ∈ rb :: os, macroWord st.1 o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact cwB.1 o (head_mem_linkLegs o Lb)
    · exact wO o ho
  obtain ⟨⟨cA, lrA, offA⟩, oA⟩ := T.sideA_carriesOwners listOne tsrc st wf t ra (rb :: os) La
    (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (List.cons_ne_nil _ _) hn nd cwA wO' fresh empty helen mates
    (wiringWellFormed_of_append_left (by rw [List.append_assoc]; exact rec)) lr f₁ f₂
    fun j => emptyL (K+1) j (by omega)
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,wO₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAY_spec st.1 wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  set stA := st.afterMove (T.sideA st.1 t ra (rb :: os) La base K e₀)
    (clearStepEventsRev (T.insertStrip st.1 t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
      (rb :: os)) base (K+1) (rb :: os) ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) with hstA
  obtain ⟨⟨cB, lrB, offB⟩, oB⟩ := T.sideBY_carriesOwners listOne tsrc stA wf₅ t (linkEnd ra La) _ _ _
    (Y ++ J₅) base (K+2) e₀ (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wO₅ fresh₅ emp₅ len₅ mates
    (by have h := rec; rw [← List.append_assoc] at h; exact h) lrA fun j =>
      (offA _ fun j' h => by have := (sweepName_injective base h).1; omega).trans (emptyL (K+2) j (by omega))
  refine ⟨⟨(cA.trans cB).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_, fun x hx => ?_⟩,
    (CarriesOwners.trans cA oA oB).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
  · rw [replayRecord_append]
    exact lrB.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
  · rw [replayRecord_append]
    exact (offB x fun j => hx (K+2) j (by omega) le_rfl).trans (offA x fun j => hx (K+1) j le_rfl (by omega))

end ReplayTable

end SymPlGH.Record.Direct
