module

public import SymPlGH.Even.Direct.Leaf.LeafDigonFacts
public import SymPlGH.Even.Direct.Leaf.LeafPetalEvents
public import SymPlGH.Even.Direct.Leaf.LeafPetalGraft
public import SymPlGH.Even.Direct.SweepReplay
public import SymPlGH.Even.Direct.Bigon.BigonSweepPlanar
public import SymPlGH.Even.Direct.Bigon.BigonSweepBased
public import SymPlGH.Even.Direct.SweepOldSteps

/-!
# The facts of the sweep of the black leaf petal

See Section 14. The sweep of a black leaf petal whose hub has
degree at least three slides the leaves of the shore of the hub to the hub, each followed by the junction after its
visit (`writerFacts_slideAfterJ`, on any state of a sweep, `SweepCore`), and grafts the leaves of the other shore onto
the COPY node of the leaf after their pass. Each step writes junctions on old words only, keeps the drawing plane, the
based words and the two ends of the old ribbons, and its events replay the old ribbons (`sweep2_facts`,
`WriterFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The legs of a leaf of a state of a sweep are ribbons of the drawing, each carrying a physical letter. -/
theorem SweepCore.leafFacts {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex} {VNames VOthers : List ℕ}
    {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (C : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) {f : FringeLeaf} (hf : f ∈ fs) :
    (∀ x ∈ linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) ∧
      ∀ x ∈ linkLegs f.leg f.links, ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters :=
  ⟨fun x hx => C.namesIn T x (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,hx]⟩))),fun x hx =>
    ⟨_,by rw [(C.leaves f hf).1.chain.1 x hx]; exact List.mem_cons_self,T.strand_notOld _⟩⟩

/-- **A slide to `U` with its junction** (Section 14): from a state of a sweep at the step `k`, the slide of its
first leaf to `U` and the junction after its visit write the cut piece `S_k,0` and the fresh ribbon `S_k,3`, with a
continuation onto each. -/
theorem writerFacts_slideAfterJ (ws : WordProgram) (A A' : ℕ → Prop) (m : Macro) (s : Bool) (U : SlideSide)
    (VN : List MacroVertex) (VNames VOthers : List ℕ) (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf)
    (base e₀ k : ℕ) (X : List MacroVertex)
    (C : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = s)
    (A₀ : A (sweepName base k 0)) (A₃ : A (sweepName base k 3))
    (hA' : ∀ x, A' x → A x ∧ x ≠ sweepName base k 0 ∧ x ≠ sweepName base k 3) :
    T.WriterFacts ws e₀ A A' m (T.slideAfterJ m s f U uIn base k e₀)
      (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3)) := by
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨nd,oth,sub⟩ := T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X C
  obtain ⟨l,pl,sl⟩ := sub
  obtain ⟨X',hX'⟩ := sl.exists_perm_append
  obtain ⟨inM,notOld⟩ := T.sweepCore_after_inputs m s U _ _ _ uIn vIn f rest base e₀ k X C
  obtain ⟨C',-⟩ := T.sweepCore_after_next m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X C hf
  have p := C'.junction_perm T _ _ (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2)
    (sweepName base k 1) U.bin (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin))))
  have newJ := T.sweepCore_afterJ_new m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X C
  refine ⟨⟨_,(T.oldSteps_slideAfterPlane ws e₀ m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others
      (C.leaves f List.mem_cons_self).1.member).trans T
      (T.oldSteps_junctionAfter ws _ (NamesOK.of_wellFormed C'.wf) (by have := C'.empty.2; omega) f.shore
        (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀
        C'.wordsU.2.2.2.2.1)⟩,fun planar => ?_,fun based => ?_,fun opp => ?_,fun L rep hA => ?_,fun L rep hA => ?_⟩
  · have p₁ := T.slideAfterPlane_isPlanar m C.wf s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others X' (hX'.trans (pl.append_right _))
      rfl rfl nd oth (new 0) (new 1) (new 2) C'.wf planar
    exact Macro.junctionAfter_isPlanar _ C'.wf _ _ _ _ _ _ e₀ _ p newJ p₁
  · have b₁ := based.slideAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
      U.bout (sweepName base k 1) (sweepName base k 2) U.others (fun x hx => inM x (by
        simp only [List.mem_cons] at hx ⊢
        (first | (clear * -; tauto) | tauto)))
    exact b₁.junctionAfter _ _ _ _ _ _ _ ((C'.namesIn T) _ (by simp [coreNames]))
  · have nd' : (U.n :: U.r :: U.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
        (linkLegs f.leg f.links ++ [sweepName base k 2])).Nodup := nodup_of_count_le nd fun x => by
      simp only [List.count_cons,List.count_append,List.count_nil]; omega
    have wI : ∀ e ∈ U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links,
        ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters := fun e he =>
      T.sweepCore_after_notOld m s U _ _ _ uIn vIn f rest base e₀ k X C e (by
        simp only [List.mem_cons] at he ⊢; (first | (clear * -; tauto) | tauto))
    have o₁ := T.slideAfterPlane_opposite m opp s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others ⟨l,pl,sl⟩ rfl rfl nd' (new 1) (new 2)
      wI
    exact o₁.junctionAfter _ _ _ _ _ _ e₀ (List.singleton_sublist.mpr (p.symm.subset List.mem_cons_self)).subperm
  · obtain ⟨rep₁,off₁⟩ := T.replaysOn_slideAfterJ m s f U uIn base k e₀ nd inM new newJ C.wordsU.2.2.2.2.1 notOld L
      rep (hA _ A₀) (hA _ A₃)
    exact ⟨rep₁,fun x hx => by rw [off₁ x (hA' x hx).2.1 (hA' x hx).2.2]; exact hA x (hA' x hx).1⟩
  · obtain ⟨rep₁,off₁⟩ := T.leafReplaysOn_slideAfterJ m s f U uIn base k e₀ nd inM new newJ C.wordsU.2.2.2.2.1
      notOld L rep (hA _ A₀) (hA _ A₃)
    exact ⟨rep₁,fun x hx => by rw [off₁ x (hA' x hx).2.1 (hA' x hx).2.2]; exact hA x (hA' x hx).1⟩

/-- **The sweep of the black leaf petal keeps the facts of `WriterFacts`** (Lemma 14.9): from a
state of the sweep at the
step `k`, the sweep of `n` leaves writes its events at the steps from `k` to before `k + 2n`. -/
theorem sweep2_facts (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ws : WordProgram) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex),
      fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X → (∃ more, m.1 = ws ++ more) →
      T.WriterFacts ws e₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k ≤ k')
        (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 * n ≤ k') m (T.sweep2 s base e₀ n k fs m U V uIn vIn)
        (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X _ _ _
      exact (WriterFacts.refl ws e₀ _ m).weaken (fun _ h => h) fun x ⟨k',j,e,h⟩ => ⟨k',j,e,by omega⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St pre
      rcases fs with _ | ⟨f,rest⟩
      · exact (WriterFacts.refl ws e₀ _ m).weaken (fun _ h => h) fun x ⟨k',j,e,h⟩ => ⟨k',j,e,by omega⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      have new := sweepName_not_mem m base k C.fresh
      have names := C.namesIn T
      obtain ⟨wℓV,wnV,wyV,oldV,-⟩ := St.wordsV
      simp only [sweep2,sweepEvents2]
      by_cases hf : f.shore = s
      · -- a leaf of the shore of the hub slides to the hub, followed by the junction after its visit
        simp only [hf,↓reduceIte]
        obtain ⟨fin,-⟩ := C.path
        subst fin
        have F₁ := T.writerFacts_slideAfterJ ws (fun x => ∃ k' j, x = sweepName base k' j ∧ k ≤ k')
          (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k') m s U _ _ _ uIn vIn f rest base e₀ k X C hf
          ⟨k,0,rfl,le_rfl⟩ ⟨k,3,rfl,le_rfl⟩ (by
            rintro x ⟨k',j,rfl,hk⟩
            exact ⟨⟨k',j,rfl,by omega⟩,fun h => by have := (sweepName_injective base h).1; omega,
              fun h => by have := (sweepName_injective base h).1; omega⟩)
        have St' := T.sweepState2_afterJ_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        have pre₁ : ∃ more, (T.slideAfterJ m s f U uIn base k e₀).1 = ws ++ more := by
          obtain ⟨σ,o⟩ := F₁.old
          exact o.pre T pre
        have F₂ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' pre₁
        exact (F₁.trans F₂).weaken (fun _ h => h) fun x ⟨k',j,e,h⟩ => ⟨k',j,e,by omega⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [hf,↓reduceIte]
        by_cases ne : rest = []
        · -- the last leaf, of the shore of the leaf, is grafted just before the corner of the leaf
          subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath,↓reduceIte,List.nil_append,eq_self_iff_true]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          obtain ⟨nd,oth,sub⟩ := T.sweepState2_graft_data m s U V uIn uOut [] f base e₀ (k+1) X St₁
          obtain ⟨legsIn,legsW⟩ := St.core.leafFacts T (List.mem_cons_self (a := f) (l := []))
          have new₁ := sweepName_not_mem m base (k+1) St₁.core.fresh
          have inM : ∀ x ∈ V.n :: V.ℓ :: V.y₂ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact names _ (by simp [coreNames,graftNames])
            rcases List.mem_cons.mp hx with rfl | hx
            · exact names _ (by simp [coreNames,graftNames])
            rcases List.mem_cons.mp hx with rfl | hx
            · exact names _ (by simp [coreNames,graftNames])
            · exact legsIn x hx
          have wI : ∀ x ∈ V.n :: V.ℓ :: linkLegs f.leg f.links, ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨_,by rw [wnV]; exact List.mem_cons_self,T.strand_notOld _⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨_,by rw [wℓV]; exact List.mem_cons_self,T.strand_notOld _⟩
            · exact legsW x hx
          have F₁ := T.writerFacts_graftBefore ws e₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k ≤ k')
            (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m C.wf (!s) f V.ℓ V.n V.y₁ V.y₂
            (sweepName base (k+1) 0) f.hostIn f.hostOut uIn (sweepName base (k+1) 1) V.others sub rfl rfl nd oth
            (new₁ 0) (new₁ 1) (C.leaves f List.mem_cons_self).1.member inM (by rw [wyV]; exact oldV) wI
            ⟨k+1,0,rfl,by omega⟩ (by
              rintro x ⟨k',j,rfl,hk⟩
              exact ⟨⟨k',j,rfl,by omega⟩,fun h => by have := (sweepName_injective base h).1; omega⟩)
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          have F₂ := ih (k+2) [] _ U (graftNext V base (k+1)) uIn uOut f.hostIn _ (Nat.zero_le _) St₂ pre
          exact (F₁.trans F₂).weaken (fun _ h => h) fun x ⟨k',j,e,h⟩ => ⟨k',j,e,by omega⟩
        · -- a leaf of the shore of the leaf passes the rest of the interval, then is grafted
          obtain ⟨fin,path⟩ := C.path
          subst fin
          have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ :=
            T.sweepCore_pass_data m s U _ _ _ uIn vIn f rest base e₀ k X C hf'
          have newK1 : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
            sweepName_not_mem m base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ =>
              ⟨k',j,by omega,h⟩
          have Fp := T.writerFacts_passOpt ws (fun x => ∃ k' j, x = sweepName base k' j ∧ k ≤ k')
            (fun x => ∃ k' j, x = sweepName base k' j ∧ (k + 2 ≤ k' ∨ (k' = k + 1 ∧ j < 3))) m C.wf pre (!s)
            (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn (sweepName base k 3)
            (sweepName base k 4) (sweepName base k 5) e₀ _ hn path ndOld
            (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1)
            (fun g hg => C.leafHosts g (List.mem_cons_of_mem _ hg)) (C.leafHosts f List.mem_cons_self) ℓOld aOld
            freshNew ndFresh (by rw [← hf']; exact (C.leaves f List.mem_cons_self).1.chain) C.empty.2
            (fun j => sweepName base (k+1) (3 + j)) (fun j j' h => by have := (sweepName_injective base h).2; omega)
            (fun j => ⟨newK1 _,fun h => by have := (sweepName_injective base h).1; omega,
              fun h => by have := (sweepName_injective base h).1; omega,
              fun y _ h => by have := (sweepName_injective base h).1; omega⟩)
            ⟨k,4,rfl,le_rfl⟩ ⟨k,5,rfl,le_rfl⟩ (fun y _ => ⟨k,_,rfl,le_rfl⟩) (fun j => ⟨k+1,3 + j,rfl,by omega⟩)
            (by
              rintro x ⟨k',j,rfl,hk⟩
              refine ⟨⟨k',j,rfl,by omega⟩,fun h => ?_,fun h => ?_,fun h => ?_,fun j' h => ?_⟩
              · have := (sweepName_injective base h).1; omega
              · have := (sweepName_injective base h).1; omega
              · obtain ⟨y,-,h⟩ := List.mem_map.mp h
                have := (sweepName_injective base h).1; omega
              · have := sweepName_injective base h; omega)
          rw [p0] at Fp
          rw [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          set m₁ := T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
          set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'd
          have hfp : f'.shore = !s := hf'
          have C₁ := St₁.core
          have names₁ := C₁.namesIn T
          obtain ⟨wℓV₁,wnV₁,wyV₁,oldV₁,-⟩ := St₁.wordsV
          obtain ⟨nd,oth,sub⟩ := T.sweepState2_graft_data m₁ s U V uIn f.hostIn _ f' base e₀ (k+1) _ St₁
          obtain ⟨legsIn,legsW⟩ := St₁.core.leafFacts T (List.mem_append_right _ (List.mem_singleton_self f'))
          have new₁ := sweepName_not_mem m₁ base (k+1) C₁.fresh
          have inM : ∀ x ∈ V.n :: V.ℓ :: V.y₂ :: linkLegs f'.leg f'.links, x ∈ m₁.2.1.map Prod.fst := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact names₁ _ (by simp [coreNames,graftNames])
            rcases List.mem_cons.mp hx with rfl | hx
            · exact names₁ _ (by simp [coreNames,graftNames])
            rcases List.mem_cons.mp hx with rfl | hx
            · exact names₁ _ (by simp [coreNames,graftNames])
            · exact legsIn x hx
          have wI : ∀ x ∈ V.n :: V.ℓ :: linkLegs f'.leg f'.links, ∃ a ∈ macroWord m₁ x, a.1 ∉ T.oldLetters := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨_,by rw [wnV₁]; exact List.mem_cons_self,T.strand_notOld _⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨_,by rw [wℓV₁]; exact List.mem_cons_self,T.strand_notOld _⟩
            · exact legsW x hx
          have pre₁ : ∃ more, m₁.1 = ws ++ more := by
            obtain ⟨σ,o⟩ := Fp.old
            exact o.pre T pre
          have Fg := T.writerFacts_graftBefore ws e₀
            (fun x => ∃ k' j, x = sweepName base k' j ∧ (k + 2 ≤ k' ∨ (k' = k + 1 ∧ j < 3)))
            (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m₁ C₁.wf (!s) f' V.ℓ V.n V.y₁ V.y₂
            (sweepName base (k+1) 0) f'.hostIn vIn uIn (sweepName base (k+1) 1) V.others sub rfl rfl nd oth
            (new₁ 0) (new₁ 1) (C₁.leaves f' (List.mem_append_right _ (List.mem_singleton_self f'))).1.member inM
            (by rw [wyV₁]; exact oldV₁) wI ⟨k+1,0,rfl,Or.inr ⟨rfl,by omega⟩⟩ (by
              rintro x ⟨k',j,rfl,hk⟩
              exact ⟨⟨k',j,rfl,Or.inl hk⟩,fun h => by have := (sweepName_injective base h).1; omega⟩)
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          have F₂ := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂ pre₁
          refine ((Fp.trans Fg).trans F₂).weaken (fun _ h => h) ?_
          rintro x ⟨k',j,e,h⟩
          exact ⟨k',j,e,by omega⟩


end ReplayTable

end SymPlGH.Record.Direct
