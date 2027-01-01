module

public import SymPlGH.Even.Direct.SweepLeafReplay
public import SymPlGH.Even.Direct.Leaf.LeafStepReplay

/-!
# The leaf-labelled replay of the sweep

See Lemmas 14.9 and 14.23. The pass of
the first leaf of a state of the sweep keeps the leaf-labelled replay (`ReplayTable.leafSweepCore_pass_replays`), and by
induction along the interval, with the slides and their junctions, so does the sweep (`ReplayTable.leafSweep_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf-labelled replay of the pass of the first leaf of a state** (Section 14):
`leafReplaysOn_passOpt` with its inputs from the state. The labelled letters change only on the slots from `3` on of
the steps `k` and `k + 1`; they stay empty on the cut piece `sweepName base (k+1) 0` and the fresh ribbon
`sweepName base k 0` of the slide to `V` and on the names of the later steps. -/
theorem leafSweepCore_pass_replays (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X)
    (hf : f.shore = !s) (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (empty : ∀ k' j, k ≤ k' → L (sweepName base k' j) = []) :
    LeafReplaysOn T.oldLetters (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
        f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀)
      (replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5))) ∧
    (∀ x, (∀ j, x ≠ sweepName base k (3 + j)) → (∀ j, x ≠ sweepName base (k+1) (3 + j)) →
      replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) x = L x) ∧
    replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) (sweepName base (k+1) 0) = [] ∧
    replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) (sweepName base k 0) = [] ∧
    ∀ k' j, k + 2 ≤ k' → replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) (sweepName base k' j) = [] := by
  obtain ⟨-,-,-,-,freshNew,ndP⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  obtain ⟨inI,oldsIn,oldsOld,inℓ,ℓWord,inj,tmpOut⟩ :=
    T.sweepCore_pass_inputs m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  obtain ⟨rep₁,off₁⟩ := T.leafReplaysOn_passOpt m (NamesOK.of_wellFormed St.wf) (!s) (sweepPassName base k rest) rest
    (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    freshNew ndP inI oldsIn inℓ ℓWord oldsOld (fun j => sweepName base (k+1) (3 + j)) inj L rep
    (fun j => empty (k+1) (3 + j) (by omega)) (empty k 4 le_rfl) (empty k 5 le_rfl) (fun e _ => empty k _ le_rfl)
    (fun j => ⟨(tmpOut j).1,(tmpOut j).2.1,(tmpOut j).2.2.1,(tmpOut j).2.2.2.2⟩)
  have off : ∀ x, (∀ j, x ≠ sweepName base k (3 + j)) → (∀ j, x ≠ sweepName base (k+1) (3 + j)) →
      replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) x = L x := fun x h₁ h₂ => off₁ x (h₁ 1) (h₁ 2) (fun h => by
    obtain ⟨e,-,he⟩ := List.mem_map.mp h
    exact h₁ (3 + (rest.flatMap leafOld).idxOf e) (he.symm.trans (congrArg (sweepName base k) (by omega)))) h₂
  refine ⟨rep₁,off,?_,?_,fun k' j hk => ?_⟩
  · rw [off _ (fun j h => by have := (sweepName_injective base h).1; omega)
      (fun j h => by have := (sweepName_injective base h).2; omega)]
    exact empty (k+1) 0 (by omega)
  · rw [off _ (fun j h => by have := (sweepName_injective base h).2; omega)
      (fun j h => by have := (sweepName_injective base h).1; omega)]
    exact empty k 0 le_rfl
  · rw [off _ (fun j' h => by have := (sweepName_injective base h).1; omega)
      (fun j' h => by have := (sweepName_injective base h).1; omega)]
    exact empty k' j (by omega)

/-- **The leaf-labelled replay of the sweep** (Section 14): labelled words that reproduce the leaf-labelled
ribbons of old letters of a state of the sweep at the step `k`, and are empty on the names of the steps from `k` on,
reproduce those of the drawing at the end of the sweep after its events; the events change no label off the names of
the steps from `k` to `k + 2n`. -/
theorem leafSweep_replays (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∀ L : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
        LeafReplaysOn T.oldLetters (T.sweep s base e₀ n k fs m U V uIn vIn)
          (replayRecord L (T.sweepEvents s base e₀ n k fs m U V uIn vIn)) ∧
        ∀ x, (∀ k' j, k ≤ k' → k' < k + 2 * n → x ≠ sweepName base k' j) →
          replayRecord L (T.sweepEvents s base e₀ n k fs m U V uIn vIn) x = L x := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ L rep _; exact ⟨rep,fun _ _ => rfl⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St L rep empty
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨rep,fun _ _ => rfl⟩
      have lenRest : rest.length ≤ n := by simpa using len
      by_cases hf : f.shore = s
      · -- a slide to `U`
        have es := T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have ee := T.sweepEvents_after s base e₀ n k f rest m U V uIn vIn hf
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨fin,-⟩ := St.path
        subst fin
        obtain ⟨nd,-,-⟩ := T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)
        obtain ⟨inM,notOld⟩ := T.sweepCore_after_inputs m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)
        obtain ⟨rep₁,off₁⟩ := T.leafReplaysOn_slideAfterJ m s f U uIn base k e₀ nd inM
          (sweepName_not_mem m base k St.fresh)
          (T.sweepCore_afterJ_new m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X (St.toCore T))
          St.wordsU.2.2.2.2.1 notOld L rep (empty k 0 le_rfl) (empty k 3 le_rfl)
        obtain ⟨repN,offN⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' _ rep₁ (fun k' j hk => by
          rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)
            (fun h => by have := (sweepName_injective base h).1; omega)]
          exact empty k' j (by omega))
        rw [es,ee,replayRecord_append]
        refine ⟨repN,fun x hx => ?_⟩
        rw [offN x (fun k' j h₁ h₂ => hx k' j (by omega) (by omega)),
          off₁ x (hx k 0 le_rfl (by omega)) (hx k 3 le_rfl (by omega))]
      · -- a pass and a slide to `V`
        have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        have es := T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf
        have ee := T.sweepEvents_pass s base e₀ n k f rest m U V uIn vIn hf
        obtain ⟨fin,-⟩ := St.path
        subst fin
        -- the pass
        obtain ⟨rep₁,off₁,empty10,emptyJ,later⟩ :=
          T.leafSweepCore_pass_replays m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T) hf' L rep empty
        obtain ⟨X₁,St₁⟩ := T.sweepState_passOpt_next m s U V uIn vIn f rest base e₀ k X St hf' mates
        have yoNew := T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
        rw [es,ee]
        set σ := sweepPassName base k rest with hσ
        set m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'd
        set Ep := (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
          (fun j => sweepName base (k+1) (3 + j)) σ rest (sweepName base k 4) (sweepName base k 5)) with hEp
        set L₁ := replayRecord L Ep with hL₁
        -- the slide of the passed leaf
        obtain ⟨nd₁,-,-⟩ := T.sweepState_before_data m₁ s U V uIn f.hostIn _ f' base e₀ (k+1) _ St₁
        obtain ⟨inM₁,oldY,notOld⟩ := T.sweepState_before_inputs m₁ s U V uIn f.hostIn vIn _ f' base e₀ (k+1) _ St₁
        obtain ⟨rep₂,off₂⟩ := T.leafReplaysOn_slideBeforeJ m₁ s f' V uIn vIn base k e₀ nd₁ inM₁
          (sweepName_not_mem m₁ base (k+1) St₁.fresh) yoNew
          (T.sweepState_beforeJ_new m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ yoNew) oldY notOld L₁ rep₁
          empty10 emptyJ
        -- the rest of the sweep
        have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ hf' yoNew
        obtain ⟨repN,offN⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
          rw [shiftPath_length,List.length_map]; exact lenRest) St₂ _ rep₂ (fun k' j hk => by
            rw [off₂ _ (fun h => by have := (sweepName_injective base h).1; omega)
              (fun h => by have := (sweepName_injective base h).1; omega)]
            exact later k' j (by omega))
        rw [replayRecord_append,replayRecord_append,← hL₁]
        refine ⟨repN,fun x hx => ?_⟩
        rw [offN x (fun k' j h₁ h₂ => hx k' j (by omega) (by omega)),
          off₂ x (hx (k+1) 0 (by omega) (by omega)) (hx k 0 le_rfl (by omega)),
          off₁ x (fun j => hx k (3 + j) le_rfl (by omega)) (fun j => hx (k+1) (3 + j) (by omega) (by omega))]

end ReplayTable

end SymPlGH.Record.Direct
