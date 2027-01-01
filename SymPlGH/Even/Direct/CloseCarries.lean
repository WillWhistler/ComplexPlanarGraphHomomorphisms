module

public import SymPlGH.Even.Direct.SweepCarries
public import SymPlGH.Even.Direct.ClearChainCarries
public import SymPlGH.Even.Direct.FaceDeleteLabels
public import SymPlGH.Even.Direct.WriterStepLabels
public import SymPlGH.Even.Direct.MergeStep

/-!
# The closing of the face and the merges carry the label invariants

Lemmas 14.7, 14.9, 14.23 and 14.34. The clearing of the one strip
of a side (`ReplayTable.clearSide_carries`) and the deletion of the face (`ReplayTable.deleteFace_carries`) carry the
label invariants and keep the replay facts, and so does the closing of the face after the sweep, the two clearings and
the deletion in the drawings given by `closeFace_steps` (`ReplayTable.closeFace_carries`). Each step also carries the
owner labels, from the same derivation (`ReplayTable.clearSide_carriesOwners`, `ReplayTable.deleteFace_carriesOwners`,
`ReplayTable.closeFace_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The auxiliary names of a clearing are none of its new legs. -/
theorem clearAux_newLegs (base K : ℕ) (os : List ℕ) (j : ℕ) :
    clearAux base K os j ∉ (clearChain base K os 0).map (·.2.1) := by
  intro h
  obtain ⟨j', hj', e⟩ := clearNames_le base K os _ (Or.inr (Or.inr (Or.inr h)))
  unfold clearAux at e
  have := (sweepName_injective base e).2
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The clearing of the one strip of one side carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.9 and 14.23): the hypotheses of `clearSide_spec`, and the labelled letters empty on the
names of the step `K`; the replay changes no label off the step. -/
theorem clearSide_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (W : SlideSide) (os : List ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : os ≠ [])
    (hn : st.1.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord st.1 W.ℓ = [(T.L.strand t,false)]) (wn : macroWord st.1 W.n = [(T.L.strand t,false)])
    (wO : ∀ o ∈ os, macroWord st.1 o = [(T.L.strand t,false)])
    (wy : macroWord st.1 W.y₂ = macroWord st.1 W.y₁) (oldY : ∀ a ∈ macroWord st.1 W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord st.1 W.y₁))
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ clearStepEvents st.1 base K os [(W.y₁,W.y₂,W.ℓ,false)]))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.clearOpt st.1 t W.n [(W.y₁,W.y₂,W.ℓ,false)]
        (clearChain base K os 0) (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀)
        (clearStepEvents st.1 base K os [(W.y₁,W.y₂,W.ℓ,false)])) ∧
      LabelReplay T (st.afterMove (T.clearOpt st.1 t W.n [(W.y₁,W.y₂,W.ℓ,false)]
        (clearChain base K os 0) (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀)
        (clearStepEvents st.1 base K os [(W.y₁,W.y₂,W.ℓ,false)]))
        (replayRecord L (clearStepEvents st.1 base K os [(W.y₁,W.y₂,W.ℓ,false)])) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearStepEvents st.1 base K os [(W.y₁,W.y₂,W.ℓ,false)]) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.clearOpt st.1 t W.n [(W.y₁,W.y₂,W.ℓ,false)]
        (clearChain base K os 0) (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀)
        (clearStepEvents st.1 base K os [(W.y₁,W.y₂,W.ℓ,false)])) := by
  obtain ⟨nd',cw⟩ := T.clearSide_link st.1 t W os nd wℓ wn wy oldY basedY
  unfold clearStepEvents at rec ⊢
  simp only [List.cons_ne_nil,↓reduceIte] at rec ⊢
  exact T.clearChainGen_carriesOwners listOne tsrc st wf t W.n os [(W.y₁,W.y₂,W.ℓ,false)] Y base K e₀
    (List.cons_ne_nil _ _) (clearChain base K os 0) (stepChain_clearChain base K os one) hn nd' cw wO fresh empty helen
    mates (clearAux base K os) (clearAux_injective base K os) (fun j => ⟨_,rfl⟩) (clearAux_apart_chain base K os)
    (clearAux_newLegs base K os) rec lr emptyL

/-- **The deletion of the face carries the labels and keeps the replay facts** (Section 14): a step without
events whose new nodes, the COPY nodes on the other legs, are coupons and no strips. -/
theorem deleteFace_carries (st : MacroState) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (oxne : ox ≠ []) (oyne : oy ≠ []) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm st.1.2.2)
    (nd : [ℓA,ℓQ,h₁,h₂].Nodup) (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂])
    (wℓA : macroWord st.1 ℓA = [(T.L.strand s,false)]) (wℓQ : macroWord st.1 ℓQ = [(T.L.strand (!s),false)])
    (wh₁ : macroWord st.1 h₁ = [(T.L.host,false)]) (wh₂ : macroWord st.1 h₂ = [(T.L.host,false)])
    (wox : ∀ o ∈ ox, macroWord st.1 o = [(T.L.strand s,false)])
    (woy : ∀ o ∈ oy, macroWord st.1 o = [(T.L.strand (!s),false)])
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    CarriesLabels T listOne tsrc st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) ∧
      LabelReplay T (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) (replayRecord L []) := by
  have items := T.deleteFace_labels listOne tsrc st s ℓA ℓQ h₁ h₂ ox oy rec wf oxne oyne sub nd away wℓA wℓQ wh₁ wh₂
    wox woy
  have copies : ∀ v ∈ [copyNode T.L ox,copyNode T.L oy], v = copyNode T.L ox ∨ v = copyNode T.L oy := fun v hv => by
    simpa using hv
  refine ⟨CarriesLabels.of_items items,lr.step items.1 (lr.replays.replaceRegion_nil _ _ _)
    (newOwners_of_inl fun v hv => ?_) (newStripYs_of_unflagged fun v hv q hq => ?_)⟩
  · rcases copies v hv with rfl | rfl <;> exact ⟨_,rfl⟩
  · rcases copies v hv with rfl | rfl <;>
    · simp only [copyNode,List.mem_map] at hq
      obtain ⟨_,_,rfl⟩ := hq
      rfl

/-- **The deletion of the face carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9 and 14.23): its new nodes are COPY nodes. -/
theorem deleteFace_carriesOwners (st : MacroState) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (oxne : ox ≠ []) (oyne : oy ≠ []) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm st.1.2.2)
    (nd : [ℓA,ℓQ,h₁,h₂].Nodup) (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂])
    (wℓA : macroWord st.1 ℓA = [(T.L.strand s,false)]) (wℓQ : macroWord st.1 ℓQ = [(T.L.strand (!s),false)])
    (wh₁ : macroWord st.1 h₁ = [(T.L.host,false)]) (wh₂ : macroWord st.1 h₂ = [(T.L.host,false)])
    (wox : ∀ o ∈ ox, macroWord st.1 o = [(T.L.strand s,false)])
    (woy : ∀ o ∈ oy, macroWord st.1 o = [(T.L.strand (!s),false)])
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) ∧
      LabelReplay T (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) (replayRecord L [])) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) :=
  ⟨T.deleteFace_carries listOne tsrc st s ℓA ℓQ h₁ h₂ ox oy rec wf oxne oyne sub nd away wℓA wℓQ wh₁ wh₂ wox woy lr,
    fun _ ho => T.deleteFace_owners listOne tsrc st s ℓA ℓQ h₁ h₂ ox oy rec wf oxne oyne sub nd away wℓA wℓQ wh₁ wh₂ wox
      woy ho⟩

/-- **The closing of the face carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9 and 14.23): from a state of the sweep with an empty interval, the clearing of the strip
of `V` at the step `k`, that of
the strip of `U` at the step `k + 1`, and the deletion of the face, with the labelled letters empty on the names of the
steps from `k` on. -/
theorem closeFace_carriesOwners (st : MacroState) (s : Bool) (U V : SlideSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState st.1 s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : (V.r :: V.others).Nodup)
    (wOU : ∀ o ∈ U.others, macroWord st.1 o = [(T.L.strand s,false)])
    (wOV : ∀ o ∈ V.others, macroWord st.1 o = [(T.L.strand (!s),false)])
    (rec : WiringWellFormed (st.wiring ++
      (clearStepEvents st.1 base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
          base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k' j, k ≤ k' → L (sweepName base k' j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.closeFace st.1 s U V uIn w base k e₀)
      (clearStepEvents st.1 base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
          base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])) ∧
    LabelReplay T (st.afterMove (T.closeFace st.1 s U V uIn w base k e₀)
      (clearStepEvents st.1 base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
          base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]))
      (replayRecord L (clearStepEvents st.1 base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
          base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.closeFace st.1 s U V uIn w base k e₀)
      (clearStepEvents st.1 base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
          base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])) := by
  obtain ⟨hnV,ndV,wOV',wf₁,⟨YU,hnU⟩,ndU,uℓ,un,wOU',uy,uold,ubased,fresh₁,emp₁,len₁,wf₂,oxne,oyne,sub,nd4,away,
    wℓA,wℓQ,wh₁,wh₂,wox,woy⟩ := T.closeFace_steps st.1 s U V uIn w base e₀ k X St mates ndOU ndOV wOU wOV
  obtain ⟨vℓ,vn,-,vy,vold,vbased,-,-⟩ := St.wordsV
  set m₁ := T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀ with hm₁
  set m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
    (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
    with hm₂
  rw [← List.append_assoc] at rec
  -- the clearing of the strip of `V`
  obtain ⟨⟨c₁,lr₁,off₁⟩,ow₁⟩ := T.clearSide_carriesOwners listOne tsrc st St.wf (!s) V (V.others ++ [V.r]) _ base k e₀
    (by simp) hnV ndV vℓ vn wOV' vy vold vbased St.fresh St.empty.1 St.empty.2 mates
    (wiringWellFormed_of_append_left rec) lr (fun j => emptyL k j le_rfl)
  -- the clearing of the strip of `U`
  obtain ⟨⟨c₂,lr₂,-⟩,ow₂⟩ := T.clearSide_carriesOwners listOne tsrc (st.afterMove m₁ _) wf₁ s U (U.r :: U.others) YU
    base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU uℓ un wOU' uy uold ubased fresh₁ emp₁ len₁ mates rec lr₁
    (fun j => by
      rw [off₁ _ fun j' h => by have := (sweepName_injective base h).1; omega]
      exact emptyL (k+1) j (by omega))
  -- the deletion of the face
  obtain ⟨⟨c₃,lr₃⟩,ow₃⟩ := T.deleteFace_carriesOwners listOne tsrc ((st.afterMove m₁ _).afterMove m₂ _) (!s) V.ℓ U.ℓ
    uIn w _ _ rec wf₂ oxne oyne sub nd4 away wℓA wℓQ wh₁ wh₂ wox woy lr₂
  refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq (by
    simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]; rfl), ?_⟩,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ ow₁ ow₂) ow₃).of_eq (by
      simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]; rfl)⟩
  rw [replayRecord_append]
  exact lr₃.of_eq (by simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]; rfl)

end ReplayTable

end SymPlGH.Record.Direct
