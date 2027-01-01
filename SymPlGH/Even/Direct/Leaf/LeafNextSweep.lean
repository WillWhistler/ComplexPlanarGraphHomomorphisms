module

public import SymPlGH.Even.Direct.Leaf.LeafNextPrep

/-!
# The physical nodes carried by the sweep of the black leaf petal

See Lemma 14.9. Along the sweep of the black leaf petal the physical other nodes of
the state are renamed by every slide at the hub, every leaf slid to the hub joins them after its slide, and every leaf
grafted onto the COPY node of the leaf joins them as a grafted decoder (`sweepPhysX2`); the junctions of the slides and
of the passes are not physical (`sweep2_physNodes`). Written out, they are the other nodes renamed by `sweepTrackName2`,
the leaves slid to the hub (`sweepSlidU2`, in the order of the sweep) and the grafted decoders, each renamed by the
slides after it (`sweepGraftNodes2`, `sweepPhysX2_perm`). The slides after a graft exchange only fresh names of their
steps with the host ribbon read by the bare corner of the hub, which no grafted decoder reads, so the grafted decoders
are those of `sweepGraftsV` (`sweepGraftNodes2_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical other nodes at the end of the sweep of the black leaf petal, by the recursion of the sweep: renamed by
every slide, with every slid leaf added after its slide and every grafted leaf added at its graft. -/
def sweepPhysX2 (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → GraftSide → ℕ → List MacroVertex →
    List MacroVertex
  | 0, _, _, _, _, _, X => X
  | _ + 1, _, [], _, _, _, X => X
  | n + 1, k, f :: rest, U, V, vIn, X =>
    if f.shore = s then
      sweepPhysX2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
        (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
          FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1)
            U.bin))
    else
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      sweepPhysX2 s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
        { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } f'.hostIn
        (X ++ T.graftNodes f' (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1))

/-- The grafted leaves of the sweep of the black leaf petal, each renamed by the slides after it. -/
def sweepGraftNodes2 (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → GraftSide → ℕ → List MacroVertex
  | 0, _, _, _, _, _ => []
  | _ + 1, _, [], _, _, _ => []
  | n + 1, k, f :: rest, U, V, vIn =>
    if f.shore = s then sweepGraftNodes2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
    else
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      let rest' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))
      let V' := { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
      (T.graftNodes f' (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)).map
          (renameNode (sweepTrackName2 s base n (k+2) rest' U V')) ++
        sweepGraftNodes2 s base n (k+2) rest' U V' f'.hostIn

/-- **The physical other nodes at the end of the sweep of the black leaf petal, written out**: the other nodes renamed
by the slides, the leaves slid to the hub and the grafted leaves. -/
theorem sweepPhysX2_perm (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ) (X : List MacroVertex), (T.sweepPhysX2 s base n k fs U V vIn X).Perm
      (X.map (renameNode (sweepTrackName2 s base n k fs U V)) ++
        (sweepSlidU2 s base n k fs U V).flatMap (FringeLeaf.nodes T) ++ T.sweepGraftNodes2 s base n k fs U V vIn) := by
  intro n
  induction n with
  | zero => intro k fs U V vIn X; simp [sweepPhysX2,sweepTrackName2,sweepSlidU2,sweepGraftNodes2,map_renameNode_id]
  | succ n ih =>
      intro k fs U V vIn X
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepPhysX2,sweepTrackName2,sweepSlidU2,sweepGraftNodes2,map_renameNode_id]
      · by_cases hf : f.shore = s
        · have eσ : sweepTrackName2 s base (n+1) k (f :: rest) U V =
              sweepTrackName2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V ∘
                Equiv.swap (sweepName base k 1) U.bin := by
            funext x; simp only [sweepTrackName2,hf,↓reduceIte,Function.comp_apply]
          simp only [sweepPhysX2,sweepSlidU2,sweepGraftNodes2,hf,↓reduceIte]
          refine (ih _ _ _ _ _ _).trans (List.Perm.of_eq ?_)
          rw [eσ,List.map_append,List.map_map,List.flatMap_cons,← fringeNodes_renameAll T]
          simp only [List.append_assoc]
          congr 1
          exact List.map_congr_left fun v _ => renameNode_renameNode _ _ v
        · have eσ : sweepTrackName2 s base (n+1) k (f :: rest) U V =
              sweepTrackName2 s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf
                (sweepPassName base k rest)))) U
                { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } := by
            funext x; simp only [sweepTrackName2,hf,↓reduceIte]
          simp only [sweepPhysX2,sweepSlidU2,sweepGraftNodes2,hf,↓reduceIte]
          refine (ih _ _ _ _ _ _).trans ?_
          rw [eσ,List.map_append]
          rw [List.perm_iff_count]; intro v
          simp only [List.count_append]
          omega

/-- **The physical other nodes at the end of the sweep of the black leaf petal** (Lemma 14.9): the sweep ends in a state
of the sweep whose physical other nodes are those of `sweepPhysX2`. -/
theorem sweep2_physNodes (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∃ X' : List MacroVertex, T.SweepState2 (T.sweep2 s base e₀ n k fs m U V uIn vIn) s
        (sweepEnd2 s base n k fs U V vIn).1 (sweepEnd2 s base n k fs U V vIn).2.1 uIn
        (sweepEnd2 s base n k fs U V vIn).2.2 (sweepEnd2 s base n k fs U V vIn).2.2 [] base e₀ (k + 2 * n) X' ∧
        (T.physOf X').Perm (T.sweepPhysX2 s base n k fs U V vIn (T.physOf X)) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.core.path
      subst hv
      exact ⟨X,St.mono T (by omega),by simp only [sweepPhysX2]; exact List.Perm.refl _⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.core.path
        subst hv
        exact ⟨X,St.mono T (by omega),by simp only [sweepPhysX2]; exact List.Perm.refl _⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have decf : f.decoder ∈ T.decoders f.shore := (St.core.leaves f List.mem_cons_self).1.member
      simp only [sweep2,sweepEnd2,sweepPhysX2]
      split_ifs with hf
      · have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨X',St'',ph⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        rw [T.physOf_append _ [_],T.physOf_cons_junction _ [] (T.physNode_bundle _ _ _ _),T.physOf_nil,List.append_nil,
          T.physOf_append,T.physOf_map_rename,T.physOf_of_phys _ (T.physNode_leaf _
          (by simpa [slideLeafBefore] using decf))] at ph
        exact ⟨X',St''.mono T (by omega),ph⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        have gphys : ∀ (g : FringeLeaf) (y y' g' : ℕ), g.decoder ∈ T.decoders g.shore →
            T.physOf (T.graftNodes g y y' g') = T.graftNodes g y y' g' := fun g y y' g' dg =>
          T.physOf_of_phys _ fun v hv => by
            simp only [graftNodes,List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact T.physNode_decoder _ _ _ _ dg
            · exact T.physNode_linkNodes _ _ _ v hv
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨X',St'',ph⟩ := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          rw [T.physOf_append,gphys _ _ _ _ decf] at ph
          exact ⟨X',St''.mono T (by omega),ph⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          obtain ⟨X',St'',ph⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          rw [T.physOf_append,T.physOf_append,T.physOf_cons_junction _ _ (T.physNode_bundle _ _ _ _),
            T.physOf_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.physOf_nil,List.append_nil,
            gphys _ _ _ _ (by simpa [passedLeaf] using decf)] at ph
          exact ⟨X',St''.mono T (by omega),ph⟩

/-- A name that the slides of the sweep from the step `k` on keep: not the host ribbon `bin` read by the bare corner of
the hub, and below the base or named at an earlier step. -/
def GraftSafe (base k bin x : ℕ) : Prop := x ≠ bin ∧ (x < base ∨ ∃ k' j, k' < k ∧ x = sweepName base k' j)

/-- Graft safety holds for every later step bound. -/
theorem GraftSafe.mono {base k k' bin x : ℕ} (h : GraftSafe base k bin x) (hk : k ≤ k') : GraftSafe base k' bin x :=
  ⟨h.1,h.2.imp id fun ⟨k₀,j,lt,e⟩ => ⟨k₀,j,by omega,e⟩⟩

/-- A name of a step `k₀` below `k` is safe at `k` when the host ribbon of the bare corner is older. -/
theorem graftSafe_new {base k k₀ bin : ℕ} (j : ℕ) (hk : k₀ < k)
    (hbin : bin < base ∨ ∃ k' j', k' < k₀ ∧ bin = sweepName base k' j') :
    GraftSafe base k bin (sweepName base k₀ j) := by
  refine ⟨fun e => ?_,Or.inr ⟨k₀,j,hk,rfl⟩⟩
  rcases hbin with lt | ⟨k',j',lt,e'⟩
  · have := sweepName_ge base k₀ j; omega
  · have := (sweepName_injective base (e.trans e')).1; omega

/-- The renaming along the sweep from the step `k` keeps a name safe at `k`. -/
theorem sweepTrackName2_safe (s : Bool) (base n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    {x : ℕ} (h : GraftSafe base k U.bin x) : sweepTrackName2 s base n k fs U V x = x := by
  refine sweepTrackName2_fix s base n k fs U V x (fun k' hk e => ?_) h.1
  rcases h.2 with lt | ⟨k₀,j,lt,e'⟩
  · have := sweepName_ge base k' 1; omega
  · have := (sweepName_injective base (e'.symm.trans e)).1; omega

/-- The ports of a grafted leaf: its decoder input, the legs and the `Y` ribbons of its chain extended by the strip of
the graft. -/
theorem graftNodes_ports (f : FringeLeaf) (y y' g : ℕ) : ∀ v ∈ T.graftNodes f y y' g, ∀ p ∈ v.2,
    p.1 ∈ f.input :: (linkLegs f.leg f.links ++ chainYs f.links) ∨ p.1 = y ∨ p.1 = y' ∨ p.1 = g := by
  intro v hv p hp
  simp only [graftNodes,List.mem_cons] at hv
  rcases hv with rfl | hv
  · simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ (head_mem_linkLegs _ _)))
  · rcases linkNodes_ports _ _ _ v hv p hp with h | h
    · rw [linkLegs_append_single] at h
      rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h)))
    · rw [List.flatMap_append] at h
      rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,List.not_mem_nil,
          or_false] at h
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))

/-- **The grafted leaves of the sweep of the black leaf petal are the grafted decoders of `sweepGraftsV`** (Lemma 14.9):
when the ribbons of the leaves of the interval and the wire `y₂` of the strip of the leaf are safe at the step `k`, the
slides after a graft keep the grafted leaf. -/
theorem sweepGraftNodes2_perm (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide)
    (V : GraftSide) (vIn : ℕ),
    (∀ f ∈ fs, ∀ x ∈ f.input :: (linkLegs f.leg f.links ++ chainYs f.links), GraftSafe base k U.bin x) →
    GraftSafe base k U.bin V.y₂ → (U.bin < base ∨ ∃ k' j, k' < k ∧ U.bin = sweepName base k' j) →
    (T.sweepGraftNodes2 s base n k fs U V vIn).Perm
      ((sweepGraftsV s base n k fs V.y₂ vIn).flatMap (GraftedDecoder.nodes T)) := by
  intro n
  induction n with
  | zero => intro k fs U V vIn _ _ _; simp [sweepGraftNodes2,sweepGraftsV]
  | succ n ih =>
      intro k fs U V vIn hfs hy hbin
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepGraftNodes2,sweepGraftsV]
      by_cases hf : f.shore = s
      · simp only [sweepGraftNodes2,sweepGraftsV,hf,↓reduceIte]
        exact ih (k+1) rest _ V vIn (fun g hg x hx => (hfs g (List.mem_cons_of_mem _ hg) x hx).mono (by omega))
          (hy.mono (by omega)) (hbin.imp id fun ⟨k',j,lt,e⟩ => ⟨k',j,by omega,e⟩)
      · simp only [sweepGraftNodes2,sweepGraftsV,hf,↓reduceIte,List.flatMap_cons]
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'
        set σ := sweepPassName base k rest with hσ
        set rest' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)) with hrest'
        have hbin' : U.bin < base ∨ ∃ k' j, k' < k ∧ U.bin = sweepName base k' j := hbin
        have fSafe := hfs f List.mem_cons_self
        -- the ports of the grafted leaf are safe after its step
        have portsSafe : ∀ v ∈ T.graftNodes f' (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1), ∀ p ∈ v.2,
            GraftSafe base (k+2) U.bin p.1 := by
          intro v hv p hp
          rcases T.graftNodes_ports f' _ _ _ v hv p hp with h | h | h | h
          · have hl : f'.links =
                passLinks rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) := rfl
            have hin : f'.input = f.input := rfl
            have hleg : f'.leg = f.leg := rfl
            rw [hin,hleg,hl] at h
            unfold passLinks at h
            split_ifs at h
            · exact (fSafe p.1 h).mono (by omega)
            · rcases List.mem_cons.mp h with h | h
              · exact (fSafe p.1 (h ▸ List.mem_cons_self)).mono (by omega)
              rcases List.mem_append.mp h with h | h
              · rw [linkLegs_append_single] at h
                rcases List.mem_append.mp h with h | h
                · exact (fSafe p.1 (List.mem_cons_of_mem _ (List.mem_append_left _ h))).mono (by omega)
                · rw [List.mem_singleton.mp h]; exact graftSafe_new 3 (by omega) hbin'
              · rw [show chainYs (f.links ++ [(sweepName base k 4,sweepName base k 5,sweepName base k 3,true)]) =
                    chainYs f.links ++ [sweepName base k 4,sweepName base k 5] by simp [chainYs]] at h
                rcases List.mem_append.mp h with h | h
                · exact (fSafe p.1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))).mono (by omega)
                · simp only [chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
                    List.not_mem_nil,or_false] at h
                  rcases h with h | h <;> rw [h]
                  · exact graftSafe_new 4 (by omega) hbin'
                  · exact graftSafe_new 5 (by omega) hbin'
          · rw [h]; exact graftSafe_new 0 (by omega) (hbin'.imp id fun ⟨k',j,lt,e⟩ => ⟨k',j,by omega,e⟩)
          · rw [h]; exact hy.mono (by omega)
          · rw [h]; exact graftSafe_new 1 (by omega) (hbin'.imp id fun ⟨k',j,lt,e⟩ => ⟨k',j,by omega,e⟩)
        have fix : (T.graftNodes f' (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1)).map
            (renameNode (sweepTrackName2 s base n (k+2) rest' U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] })) =
            T.graftNodes f' (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1) := by
          conv_rhs => rw [← List.map_id (T.graftNodes f' (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1))]
          exact List.map_congr_left fun v hv => renameNode_eq_self _ v fun p hp =>
            sweepTrackName2_safe s base n (k+2) rest' U _ (portsSafe v hv p hp)
        rw [fix]
        refine (T.graftNodes_perm f' _ _ _).append (ih (k+2) rest' U _ f'.hostIn ?_ ?_ ?_)
        · intro g hg x hx
          obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ f.hostOut rest f.hostIn g hg
          have g₀Safe := hfs g₀ (List.mem_cons_of_mem _ hg₀)
          rw [eg] at hx
          simp only [renameLeaf] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact graftSafe_new _ (by omega) hbin'
          rcases List.mem_append.mp hx with hx | hx
          · rw [linkLegs_rename] at hx
            exact (g₀Safe x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))).mono (by omega)
          · simp only [chainYs,List.flatMap_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hx
            obtain ⟨l,-,hl⟩ := hx
            rcases hl with rfl | rfl <;> exact graftSafe_new _ (by omega) hbin'
        · exact graftSafe_new 0 (by omega) (hbin'.imp id fun ⟨k',j,lt,e⟩ => ⟨k',j,by omega,e⟩)
        · exact hbin'.imp id fun ⟨k',j,lt,e⟩ => ⟨k',j,by omega,e⟩

end ReplayTable

end SymPlGH.Record.Direct
