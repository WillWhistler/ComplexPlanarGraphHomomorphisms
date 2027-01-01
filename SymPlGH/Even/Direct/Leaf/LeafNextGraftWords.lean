module

public import SymPlGH.Even.Direct.Leaf.LeafDigonWords
public import SymPlGH.Even.Direct.Leaf.LeafPetalTrack

/-!
# The words of the decoders grafted by the sweep of the black leaf petal

See Section 14. A ribbon of a state of the sweep of the black leaf petal
outside the named ribbons of the state other than the second wire `y₂` of the strip of the leaf keeps its name and its
word to the end of the sweep (`sweep2_frameY`): a slide works at the hub, a pass on the host path, and a graft cuts
`y₂` into a fresh piece carrying its word. A leaf of the shore of the leaf grafted just before the corner of the face
there has the words of a grafted decoder (`sweepState2_graft_graftWords`), and the ribbons of the grafted decoder lie
outside the finer frame of the next state (`sweepState2_graft_frameY`), so every decoder grafted by the sweep has the
words of a grafted decoder at the end of the sweep (`sweep2_graftWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The decoder grafted just before the corner of the leaf has the words of a grafted decoder** (Lemma 14.9): the cut
piece carries the word of the wire `y₂`, the new leg that of the leg of the leaf, and the other ribbons keep theirs. -/
theorem sweepState2_graft_graftWords (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    T.GraftWords (macroWord (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
      (sweepName base k 1) V.others)) (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)) := by
  have C := St.core
  obtain ⟨L,bi⟩ := C.leaves f (List.mem_append_right _ List.mem_cons_self)
  exact T.graftBefore_graftWords m s V uIn f base k (T.sweepState2_graft_data m s U V uIn uOut fs f base e₀ k X St).1
    (sweepName_not_mem m base k C.fresh) L bi St.wordsV
    (C.namesIn T _ (List.mem_append_left _ (by simp [coreNames,graftNames])))
    fun y hy => C.namesIn T y (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨f,List.mem_append_right _ List.mem_cons_self,hy⟩)))

/-- **The ribbons of the decoder grafted just before the corner of the leaf lie outside the finer frame of the next
state of the sweep** (Lemma 14.9): they are ribbons of the drawing after the graft, and none of them is a named ribbon
of the hub, the COPY leg, the corner leg or the first wire of the strip of the leaf, a host ribbon at an end of the
interval or a ribbon of a later leaf. -/
theorem sweepState2_graft_frameY (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    ∀ x ∈ (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).input ::
      (linkLegs (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).root
        (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).links ++
      (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).links.flatMap fun l => [l.1,l.2.1]),
      x ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst ∧ x ∉ coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut :: fs.flatMap leafRibbons) := by
  have C := St.core
  have names := C.namesIn T
  have nd := C.nd
  simp only [coreNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    leafRibbons,List.cons_append,List.nil_append,List.append_assoc] at nd
  have P : ((V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])) ++
      (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: U.bin :: U.bout :: V.n :: V.ℓ :: V.y₁ :: uIn :: uOut ::
        fs.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have frameSub : ∀ y ∈ coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut :: fs.flatMap leafRibbons),
      y ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: U.bin :: U.bout :: V.n :: V.ℓ :: V.y₁ :: uIn :: uOut ::
        fs.flatMap leafRibbons := by
    intro y hy
    clear * - hy
    simp only [coreNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
    tauto
  have frameNames : ∀ y ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: U.bin :: U.bout :: V.n :: V.ℓ :: V.y₁ :: uIn :: uOut ::
      fs.flatMap leafRibbons, y ∈ m.2.1.map Prod.fst := by
    intro y hy
    refine names y ?_
    clear * - hy
    simp only [coreNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      leafRibbons,List.mem_cons,List.mem_append] at hy ⊢
    tauto
  have ribIn : ∀ y ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]),
      y ∈ m.2.1.map Prod.fst := by
    intro y hy
    refine names y ?_
    clear * - hy
    simp only [coreNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      leafRibbons,List.mem_cons,List.mem_append] at hy ⊢
    tauto
  have ndQ : ((V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links) ++
      (V.y₂ :: f.input :: f.links.flatMap fun l => [l.1,l.2.1])).Nodup :=
    nodup_of_count_le nd fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  exact T.graftBefore_frame m s V uIn f base k (sweepName_not_mem m base k C.fresh) P ndQ ribIn frameNames frameSub

/-- **The decoders grafted by the sweep of the black leaf petal have the words of grafted decoders at the end of the
sweep** (Lemma 14.9): each has them just after its graft, and the rest of the sweep keeps the words of its ribbons. -/
theorem sweep2_graftWords (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∀ g ∈ sweepGraftsV s base n k fs V.y₂ vIn,
        T.GraftWords (macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn)) g ∧
          ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
            x ∈ (T.sweep2 s base e₀ n k fs m U V uIn vIn).2.1.map Prod.fst := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ g hg; simp [sweepGraftsV] at hg
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St g hg
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepGraftsV] at hg
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      have uOutEq : f.hostIn = uOut := C.path.1
      subst uOutEq
      simp only [sweep2,sweepGraftsV] at hg ⊢
      split_ifs at hg ⊢ with hf
      · have St' := T.sweepState2_afterJ_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        exact ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' g hg
      · have hf' : f.shore = !s := Bool.eq_not_iff.mpr hf
        -- the words just after the graft, kept to the end of the sweep
        have grafted : ∀ (m₁ : Macro) (fs₁ : List FringeLeaf) (g₁ : FringeLeaf) (X₁ : List MacroVertex) (uOut₁ : ℕ),
            T.SweepState2 m₁ s U V uIn uOut₁ g₁.hostOut (fs₁ ++ [g₁]) base e₀ (k+1) X₁ → g₁.shore = !s →
            fs₁.length ≤ n →
            T.GraftWords (macroWord (T.sweep2 s base e₀ n (k+2) fs₁ (T.graftBefore m₁ (!s) g₁ V.ℓ V.n V.y₁ V.y₂
                (sweepName base (k+1) 0) g₁.hostIn g₁.hostOut uIn (sweepName base (k+1) 1) V.others) U
                (graftNext V base (k+1)) uIn g₁.hostIn))
              (graftOf g₁ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)) ∧
            ∀ x ∈ (graftOf g₁ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)).input ::
              (linkLegs (graftOf g₁ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)).root
                (graftOf g₁ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)).links ++
              (graftOf g₁ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)).links.flatMap
                fun l => [l.1,l.2.1]),
              x ∈ (T.sweep2 s base e₀ n (k+2) fs₁ (T.graftBefore m₁ (!s) g₁ V.ℓ V.n V.y₁ V.y₂
                (sweepName base (k+1) 0) g₁.hostIn g₁.hostOut uIn (sweepName base (k+1) 1) V.others) U
                (graftNext V base (k+1)) uIn g₁.hostIn).2.1.map Prod.fst := by
          intro m₁ fs₁ g₁ X₁ uOut₁ St₁ hg₁ len₁
          have St₂ := T.sweepState2_graft_next m₁ s U V uIn uOut₁ g₁.hostOut fs₁ g₁ base e₀ (k+1) X₁ St₁ hg₁
          have W₁ := T.sweepState2_graft_graftWords m₁ s U V uIn uOut₁ fs₁ g₁ base e₀ (k+1) X₁ St₁
          have Fr := T.sweepState2_graft_frameY m₁ s U V uIn uOut₁ fs₁ g₁ base e₀ (k+1) X₁ St₁
          have keepEnd := fun x hx => T.sweep2_frameY s base e₀ mates n (k+2) fs₁ _ U (graftNext V base (k+1)) uIn
            uOut₁ g₁.hostIn _ len₁ St₂ x (Fr x hx).1 (Fr x hx).2
          exact ⟨W₁.congr T fun x hx => (keepEnd x hx).2,fun x hx => (keepEnd x hx).1⟩
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := C.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath,sweepGraftsV_nil] at hg ⊢
          have St₁ : T.SweepState2 m s U V uIn f.hostIn f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          rw [List.mem_singleton] at hg
          subst hg
          exact grafted m [] f X f.hostIn St₁ hf' (Nat.zero_le _)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          have lenS : (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).length ≤
              n := by
            rw [shiftPath_length,List.length_map]; exact lenRest
          rcases List.mem_cons.mp hg with rfl | hg
          · exact grafted _ _ _ _ f.hostIn St₁ hf' lenS
          · have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
            exact ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ lenS St₂ g hg

end ReplayTable

end SymPlGH.Record.Direct
