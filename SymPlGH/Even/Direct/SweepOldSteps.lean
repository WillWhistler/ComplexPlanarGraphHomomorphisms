module

public import SymPlGH.Even.Direct.Bigon.BigonOldSteps
public import SymPlGH.Even.Direct.Bigon.BigonTrack

/-!
# The sweep writes junctions on old words

See Lemmas 14.9 and 14.23. Along the sweep of a black bigon move every
grouping junction reads an old word: the junction after a slide to `U` reads the cut piece of the wire of `U`, which
carries its old word (`oldSteps_slideAfterJ`); the pass of a leaf reads the old ribbons of the rest of the interval; the
junction after a slide to `V` reads the old wire of `V`, which keeps its word through the plane slide
(`slideBeforePlane_word_y₂`, `oldSteps_slideBeforeJ`). By induction along the interval the whole sweep is an `OldSteps`
with the renaming of the sweep (`sweep_oldSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The wire of `V` keeps its word through the plane slide before the corner of `V`.** -/
theorem slideBeforePlane_word_y₂ (m : Macro) (s : Bool) (f : FringeLeaf) (V : SlideSide) (uIn base k : ℕ)
    (nd : (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base (k+1) 0 :: uIn :: V.bin :: V.bout ::
      sweepName base (k+1) 1 :: sweepName base (k+1) 2 :: f.hostIn :: f.hostOut :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup) :
    macroWord (T.slideBeforePlane m s f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn f.hostOut uIn V.bin
      V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) V.y₂ = macroWord m V.y₂ := by
  have n₁ := nodup_of_count_le nd (l' := V.y₂ :: V.n :: V.r :: V.ℓ :: f.hostOut :: V.bout :: sweepName base (k+1) 0 ::
    sweepName base (k+1) 1 :: (linkLegs f.leg f.links ++ [sweepName base (k+1) 2])) fun x => by
      simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have out := (List.nodup_cons.mp n₁).1
  simp only [List.mem_cons,List.mem_append,List.mem_singleton,not_or] at out
  obtain ⟨o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈,o₉⟩ := out
  unfold slideBeforePlane
  rw [macroWord_rename_swap,Equiv.swap_apply_of_ne_of_ne o₇ o₅]
  refine macroWord_replaceRegion m _ _ _ _ V.y₂ ?_ ?_
  · simp only [List.mem_cons,not_or]
    exact ⟨o₁,o₂,o₃,o₄,o₈⟩
  · rw [slideFresh_names,linkLegs_append_single]
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,not_or]
    exact ⟨o₁,o₂,o₃,o₆,o₇,o₈,o₉⟩

/-- **A slide to `U` with its junction writes a junction on an old word**: the cut piece of the wire of `U` carries
its old word. -/
theorem oldSteps_slideAfterJ (ws : WordProgram) (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    T.OldSteps ws e₀ (Equiv.swap (sweepName base k 1) U.bin) m (T.slideAfterJ m s f U uIn base k e₀) := by
  obtain ⟨C,-⟩ := T.sweepCore_after_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T) hf
  have s₁ := T.oldSteps_slideAfterPlane ws e₀ m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
    f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others (St.leaves f List.mem_cons_self).1.member
  have s₂ := T.oldSteps_junctionAfter ws _ (NamesOK.of_wellFormed C.wf) (by have := C.empty.2; omega) f.shore
    (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀
    C.wordsU.2.2.2.2.1
  exact s₁.trans T s₂

/-- **A slide to `V` with its junction writes a junction on an old word**: the old wire of `V` keeps its word through
the plane slide. -/
theorem oldSteps_slideBeforeJ (ws : WordProgram) (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s) :
    T.OldSteps ws e₀ (Equiv.swap (sweepName base (k+1) 1) V.bout) m
        (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) := by
  obtain ⟨nd,-,-⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ (k+1) X St
  have St₂ := T.sweepState_before_next m s U V uIn uOut f.hostOut fs f base e₀ (k+1) X St hf
  have s₁ := T.oldSteps_slideBeforePlane ws e₀ m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn
    f.hostOut uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others
    (St.leaves f (List.mem_append_right _ List.mem_cons_self)).1.member
  have old : ∀ a ∈ macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn
      f.hostOut uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) V.y₂,
      a.1 ∈ T.oldLetters := by
    rw [T.slideBeforePlane_word_y₂ m (!s) f V uIn base k nd,St.wordsV.2.2.2.1]
    exact St.wordsV.2.2.2.2.1
  have s₂ := T.oldSteps_junctionAfter ws _ (NamesOK.of_wellFormed St₂.wf) (by have := St₂.empty.2; omega) f.shore
    (linkEnd f.leg f.links) (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) (sweepName base k 0) e₀ old
  exact s₁.trans T s₂

/-- **The sweep writes junctions on old words** (Lemmas 14.9 and 14.23): from a state of the sweep over a word program
extending `ws`, the sweep of the interval is an `OldSteps` with the renaming of the sweep. -/
theorem sweep_oldSteps (s : Bool) (base e₀ : ℕ) (ws : WordProgram)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X → (∃ more, m.1 = ws ++ more) →
        T.OldSteps ws e₀ (sweepTrackName s base n k fs U V) m (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X _ _ _
      exact OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (List.append_nil _).symm
        fun _ hv => absurd hv List.not_mem_nil) rfl
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St pre
      rcases fs with _ | ⟨f,rest⟩
      · exact OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (List.append_nil _).symm
          fun _ hv => absurd hv List.not_mem_nil) rfl
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨fin,-⟩ := St.path
      subst fin
      by_cases hf : f.shore = s
      · -- a slide to `U`
        have eσ : sweepTrackName s base (n+1) k (f :: rest) U V =
            sweepTrackName s base n (k+1) rest { U with y₁ := sweepName base k 0 } V ∘
              Equiv.swap (sweepName base k 1) U.bin := by
          funext x; simp only [sweepTrackName,hf,↓reduceIte,Function.comp_apply]
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep s base e₀ n (k+1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn :=
          T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have s₁ := T.oldSteps_slideAfterJ ws m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        have St' := T.sweepState_afterJ_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        have h₂ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' (s₁.pre T pre)
        rw [eσ,es]
        exact s₁.trans T h₂
      · -- a pass and a slide to `V`
        have hf' : f.shore = !s := Bool.eq_not_iff.mpr hf
        set σ₀ : ℕ → ℕ := sweepPassName base k rest with hσ₀
        set m₁ := T.passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'd
        set fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ₀)) with hfs'
        have eσ : sweepTrackName s base (n+1) k (f :: rest) U V =
            sweepTrackName s base n (k+2) fs' U { V with y₂ := sweepName base (k+1) 0 } ∘
              Equiv.swap (sweepName base (k+1) 1) V.bout := by
          funext x; simp only [sweepTrackName,hf,↓reduceIte,Function.comp_apply]; rfl
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
            T.sweep s base e₀ n (k+2) fs' (T.slideBeforeJ m₁ s f' V uIn vIn base k e₀) U
              { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn :=
          T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf
        -- the pass
        have decRest : ∀ g ∈ rest, g.decoder ∈ T.decoders g.shore := fun g hg =>
          (St.leaves g (List.mem_cons_of_mem _ hg)).1.member
        have oldRest : ∀ e ∈ rest.flatMap leafOld, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters :=
          T.leafOld_old (macroWord m) rest fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1
        have s₁ : T.OldSteps ws e₀ (fun x => x) m m₁ := T.oldSteps_passOpt ws m pre (NamesOK.of_wellFormed St.wf)
          (by have := St.empty.2; omega) (!s) σ₀ rest _ _ _ _ _ _ _ e₀ decRest oldRest
        -- the state after the pass
        obtain ⟨X₁,St₁⟩ : ∃ X₁, T.SweepState m₁ s U V uIn f.hostIn vIn (fs' ++ [f']) base e₀ (k+1) X₁ :=
          T.sweepState_passOpt_next m s U V uIn vIn f rest base e₀ k X St hf' mates
        -- the slide of the passed leaf with its junction
        have s₂ := T.oldSteps_slideBeforeJ ws m₁ s U V uIn f.hostIn fs' f' base e₀ k X₁ St₁ hf'
        have yoNew : sweepName base k 0 ∉ m₁.2.1.map Prod.fst :=
          T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
        have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ hf' yoNew
        have lenFs' : fs'.length ≤ n := by rw [hfs',shiftPath_length,List.length_map]; exact lenRest
        have h₃ := ih (k+2) fs' _ U _ uIn f.hostIn _ _ lenFs' St₂ (s₂.pre T (s₁.pre T pre))
        rw [eσ,es]
        exact (s₁.trans T s₂).trans T h₃

end ReplayTable

end SymPlGH.Record.Direct
