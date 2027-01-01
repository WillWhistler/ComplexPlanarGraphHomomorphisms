module

public import SymPlGH.Even.Direct.Bigon.BigonSlidePlanar
public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec
public import SymPlGH.Even.Direct.Connect

/-!
# The sweep of the black bigon move keeps the drawing plane

See Lemmas 14.9 and 14.23. On a state of the sweep a slide to `U` with
its junction (`slideAfterJ_isPlanar`), the pass of a leaf of the shore of `V` over the rest of the interval
(`sweepPass_isPlanar`) and the slide of the passed leaf to `V` with its junction (`slideBeforeJ_isPlanar`) keep a plane
drawing plane; by induction along the interval so does the sweep (`sweep_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A slide to `U` with its junction keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem slideAfterJ_isPlanar (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = s)
    (planar : m.toMap.IsPlanar) :
    (T.slideAfterJ m s f U uIn base k e₀).toMap.IsPlanar := by
  obtain ⟨nd,oth,⟨l,pl,sl⟩⟩ := T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)
  obtain ⟨X',hX'⟩ := sl.exists_perm_append
  have new := sweepName_not_mem m base k St.fresh
  obtain ⟨C,-⟩ := T.sweepCore_after_next m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X (St.toCore T) hf
  have p₁ := T.slideAfterPlane_isPlanar m St.wf s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
    U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others X' (hX'.trans (pl.append_right _)) rfl rfl nd oth
    (new 0) (new 1) (new 2) C.wf planar
  have p := C.junction_perm T _ _ (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2)
    (sweepName base k 1) U.bin (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin))))
  exact Macro.junctionAfter_isPlanar _ C.wf _ _ _ _ _ _ e₀ _ p
    (T.sweepCore_afterJ_new m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X (St.toCore T)) p₁

/-- **A slide to `V` with its junction keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem slideBeforeJ_isPlanar (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (yoNew : sweepName base k 0 ∉ m.2.1.map Prod.fst) (planar : m.toMap.IsPlanar) :
    (T.slideBeforeJ m s f V uIn f.hostOut base k e₀).toMap.IsPlanar := by
  obtain ⟨nd,oth,⟨l,pl,sl⟩⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ (k+1) X St
  obtain ⟨X',hX'⟩ := sl.exists_perm_append
  have new := sweepName_not_mem m base (k+1) St.fresh
  have St' := T.sweepState_before_next m s U V uIn uOut f.hostOut fs f base e₀ (k+1) X St hf
  have p₁ := T.slideBeforePlane_isPlanar m St.wf (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn
    f.hostOut uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others X'
    (hX'.trans (pl.append_right _)) rfl rfl nd oth (new 0) (new 1) (new 2) St'.wf planar
  have p := (St'.toCore T).junction_perm T _ _ (slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂
    (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1)
    (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout))))
  exact Macro.junctionAfter_isPlanar _ St'.wf _ _ _ _ _ _ e₀ _ p
    (T.sweepState_beforeJ_new m s U V uIn uOut f.hostOut fs f base e₀ k X St yoNew) p₁

/-- **The pass of a leaf of the shore of `V` over the rest of the interval keeps the drawing plane**
(Lemmas 14.9 and 14.23). -/
theorem sweepPass_isPlanar (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s)
    (planar : m.toMap.IsPlanar) :
    (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).toMap.IsPlanar := by
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndF⟩ := T.sweepState_pass_data m s U V uIn vIn f rest base e₀ k X St hf
  refine T.passOpt_isPlanar m St.wf (!s) _ rest _ _ _ _ _ _ _ e₀ _ hn St.path.2 ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1.flags) ℓOld aOld freshNew
    (ndF.sublist (List.Sublist.append_left (List.sublist_append_left [_,_,_] _) _)) planar

/-- **The sweep keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem sweep_isPlanar (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X → m.toMap.IsPlanar →
        (T.sweep s base e₀ n k fs m U V uIn vIn).toMap.IsPlanar := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X _ _ planar
      exact planar
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St planar
      rcases fs with _ | ⟨f,rest⟩
      · exact planar
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨fin,-⟩ := St.path
      subst fin
      by_cases hf : f.shore = s
      · -- a slide to `U`
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep s base e₀ n (k+1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn :=
          T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have p₁ := T.slideAfterJ_isPlanar m s U V uIn vIn f rest base e₀ k X St hf planar
        have St' := T.sweepState_afterJ_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        rw [es]
        exact ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' p₁
      · -- a pass and a slide to `V`
        have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        set σ₀ : ℕ → ℕ := sweepPassName base k rest with hσ₀
        set m₁ := T.passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'd
        set fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ₀)) with hfs'
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
            T.sweep s base e₀ n (k+2) fs' (T.slideBeforeJ m₁ s f' V uIn vIn base k e₀) U
              { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn :=
          T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf
        have p₁ : m₁.toMap.IsPlanar := T.sweepPass_isPlanar m s U V uIn vIn f rest base e₀ k X St hf' planar
        -- the state after the pass
        obtain ⟨X₁,St₁⟩ : ∃ X₁, T.SweepState m₁ s U V uIn f.hostIn vIn (fs' ++ [f']) base e₀ (k+1) X₁ :=
          T.sweepState_passOpt_next m s U V uIn vIn f rest base e₀ k X St hf' mates
        -- the slide of the passed leaf with its junction
        have yoNew : sweepName base k 0 ∉ m₁.2.1.map Prod.fst :=
          T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
        have p₂ := T.slideBeforeJ_isPlanar m₁ s U V uIn f.hostIn fs' f' base e₀ k X₁ St₁ hf' yoNew p₁
        have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ hf' yoNew
        have lenFs' : fs'.length ≤ n := by rw [hfs',shiftPath_length,List.length_map]; exact lenRest
        rw [es]
        exact ih (k+2) fs' _ U _ uIn f.hostIn _ _ lenFs' St₂ p₂

end ReplayTable

end SymPlGH.Record.Direct
