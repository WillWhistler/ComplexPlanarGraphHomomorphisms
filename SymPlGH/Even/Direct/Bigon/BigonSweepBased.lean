module

public import SymPlGH.Even.Direct.OldBasedSteps
public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec

/-!
# The sweep of the black bigon move keeps the based words of the old ribbons

See Lemmas 14.9 and 14.23 (the moves write whole based words between junctions). On
a state of the sweep a slide to `U` with its junction (`slideAfterJ_based`), the pass of a leaf of the shore of `V`
over the rest of the interval (`sweepPass_based`) and the slide of the passed leaf to `V` with its junction
(`slideBeforeJ_based`) keep the based words of the old ribbons: every ribbon a slide writes reads the word of a ribbon
of its region, and the junction passes on the word of the wire it continues. By induction along the interval so does
the sweep (`sweep_based`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A slide to `U` with its junction keeps the based words of the old ribbons** (Lemma 14.9). -/
theorem slideAfterJ_based (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = s)
    (based : T.OldBased m) :
    T.OldBased (T.slideAfterJ m s f U uIn base k e₀) := by
  have names := St.namesIn T
  have inF : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hx⟩)))
  have b₁ := based.slideAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
    (sweepName base k 1) (sweepName base k 2) U.others (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | hx
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_right _ List.mem_cons_self)
      · exact inF x (by simp [leafRibbons,hx]))
  obtain ⟨C,-⟩ := T.sweepCore_after_next m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X (St.toCore T) hf
  exact b₁.junctionAfter _ _ _ _ _ _ _ ((C.namesIn T) _ (by simp [coreNames]))

/-- **A slide to `V` with its junction keeps the based words of the old ribbons** (Lemma 14.9). -/
theorem slideBeforeJ_based (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (based : T.OldBased m) :
    T.OldBased (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) := by
  have names := St.namesIn T
  have inF : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (by
      rw [List.flatMap_append]; exact List.mem_append_right _ (by simpa using hx))))
  have b₁ := based.slideBeforePlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn f.hostOut uIn
    V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | hx
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact names _ (List.mem_append_left _ (by simp [sideNames]))
      · exact inF _ (by simp [leafRibbons])
      · exact inF x (by simp [leafRibbons,hx]))
  have St' := T.sweepState_before_next m s U V uIn uOut f.hostOut fs f base e₀ (k+1) X St hf
  have p := (St'.toCore T).junction_perm T _ _ (slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂
    (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1)
    (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout))))
  exact b₁.junctionAfter _ _ _ _ _ _ _
    (St'.wf.ports _ (p.symm.subset List.mem_cons_self) (V.y₂,true) (by simp [stripNode]))

/-- **The pass of a leaf of the shore of `V` over the rest of the interval keeps the based words of the old ribbons**
(Lemma 14.9). -/
theorem sweepPass_based (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (based : T.OldBased m) :
    T.OldBased (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) := by
  have names := St.namesIn T
  have inF : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hx⟩)))
  have inRest : ∀ x ∈ rest.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (by
      rw [List.flatMap_cons]; exact List.mem_append_right _ hx)))
  refine based.passOpt (NamesOK.of_wellFormed St.wf) _ _ rest _ _ _ _ _ _ _ _ (fun e he => ?_)
    (inF _ (by simp [leafRibbons,linkEnd_mem])) (fun e he => ?_)
  · obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
    exact inRest e (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g e he⟩)
  · rcases List.mem_cons.mp he with rfl | he
    · exact inF _ (by simp [leafRibbons])
    · exact inRest e ((pathInternal_sublist rest).subset he)

/-- **The sweep keeps the based words of the old ribbons** (Lemma 14.9). -/
theorem sweep_based (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X → T.OldBased m →
        T.OldBased (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X _ _ based
      exact based
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St based
      rcases fs with _ | ⟨f,rest⟩
      · exact based
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨fin,-⟩ := St.path
      subst fin
      by_cases hf : f.shore = s
      · -- a slide to `U`
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep s base e₀ n (k+1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn :=
          T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have b₁ := T.slideAfterJ_based m s U V uIn vIn f rest base e₀ k X St hf based
        have St' := T.sweepState_afterJ_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        rw [es]
        exact ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' b₁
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
        have b₁ : T.OldBased m₁ := T.sweepPass_based m s U V uIn vIn f rest base e₀ k X St based
        -- the state after the pass
        obtain ⟨X₁,St₁⟩ : ∃ X₁, T.SweepState m₁ s U V uIn f.hostIn vIn (fs' ++ [f']) base e₀ (k+1) X₁ :=
          T.sweepState_passOpt_next m s U V uIn vIn f rest base e₀ k X St hf' mates
        -- the slide of the passed leaf with its junction
        have b₂ := T.slideBeforeJ_based m₁ s U V uIn f.hostIn fs' f' base e₀ k X₁ St₁ hf' b₁
        have yoNew : sweepName base k 0 ∉ m₁.2.1.map Prod.fst :=
          T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
        have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ hf' yoNew
        have lenFs' : fs'.length ≤ n := by rw [hfs',shiftPath_length,List.length_map]; exact lenRest
        rw [es]
        exact ih (k+2) fs' _ U _ uIn f.hostIn _ _ lenFs' St₂ b₂

end ReplayTable

end SymPlGH.Record.Direct
