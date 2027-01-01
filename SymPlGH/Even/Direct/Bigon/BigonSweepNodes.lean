module

public import SymPlGH.Even.Direct.Bigon.BigonSweepEnd
public import SymPlGH.Even.Direct.PhysPart
public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.RenamedPath

/-!
# The physical nodes carried by the sweep of the black bigon

See Lemma 14.9. Along the sweep the physical other nodes of the state are renamed by
every slide, and every slid leaf, read from its new corner and ending on the fresh ribbon of the junction after its
visit, joins them (`sweepPhysX`); the junctions of the passes and of the visits are not physical (`sweep_physNodes`). Written out, they are the other nodes renamed by `sweepTrackName`, the leaves slid to
the bare corner of `U` (`sweepSlidU`, in the order of the sweep) and those slid to the bare corner of `V`
(`sweepSlidV`, the last one first), each renamed by the slides after it (`sweepPhysX_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical other nodes at the end of the sweep, by the recursion of the sweep: renamed by every slide, with every
slid leaf added after its slide. -/
def sweepPhysX (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → SlideSide → ℕ → List MacroVertex →
    List MacroVertex
  | 0, _, _, _, _, _, X => X
  | _ + 1, _, [], _, _, _, X => X
  | n + 1, k, f :: rest, U, V, vIn, X =>
    if f.shore = s then
      sweepPhysX s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
        (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
          FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1)
            U.bin))
    else
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      sweepPhysX s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
        U { V with y₂ := sweepName base (k+1) 0 } f'.hostIn
        (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout)) ++
          FringeLeaf.nodes T (slideLeaf f' (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2) V.bout
            (sweepName base (k+1) 1)))

end ReplayTable

/-- The leaves slid to the bare corner of `U` by the sweep, in the order of the sweep, each renamed by the slides after
it: they lie on the host path into the bare corner of `U`, the last one next to it. -/
def sweepSlidU (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → SlideSide → List FringeLeaf
  | 0, _, _, _, _ => []
  | _ + 1, _, [], _, _ => []
  | n + 1, k, f :: rest, U, V =>
    if f.shore = s then
      (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1) U.bin).renameAll
          (sweepTrackName s base n (k+1) rest { U with y₁ := sweepName base k 0 } V) ::
        sweepSlidU s base n (k+1) rest { U with y₁ := sweepName base k 0 } V
    else
      sweepSlidU s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
        { V with y₂ := sweepName base (k+1) 0 }

/-- The leaves slid to the bare corner of `V` by the sweep, the last one first, each renamed by the slides after it:
they lie on the host path out of the bare corner of `V`, the last one next to it. -/
def sweepSlidV (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → SlideSide → ℕ → List FringeLeaf
  | 0, _, _, _, _, _ => []
  | _ + 1, _, [], _, _, _ => []
  | n + 1, k, f :: rest, U, V, vIn =>
    if f.shore = s then sweepSlidV s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
    else
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      let rest' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))
      sweepSlidV s base n (k+2) rest' U { V with y₂ := sweepName base (k+1) 0 } f'.hostIn ++
        [(slideLeaf f' (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2) V.bout
          (sweepName base (k+1) 1)).renameAll
          (sweepTrackName s base n (k+2) rest' U { V with y₂ := sweepName base (k+1) 0 })]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The physical other nodes at the end of the sweep, written out**: the other nodes renamed by the slides, the leaves
slid to `U` and the leaves slid to `V`. -/
theorem sweepPhysX_perm (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (vIn : ℕ)
    (X : List MacroVertex), (T.sweepPhysX s base n k fs U V vIn X).Perm
      (X.map (renameNode (sweepTrackName s base n k fs U V)) ++
        (sweepSlidU s base n k fs U V).flatMap (FringeLeaf.nodes T) ++
        (sweepSlidV s base n k fs U V vIn).flatMap (FringeLeaf.nodes T)) := by
  intro n
  induction n with
  | zero => intro k fs U V vIn X; simp [sweepPhysX,sweepTrackName,sweepSlidU,sweepSlidV,map_renameNode_id]
  | succ n ih =>
      intro k fs U V vIn X
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepPhysX,sweepTrackName,sweepSlidU,sweepSlidV,map_renameNode_id]
      · by_cases hf : f.shore = s
        · have eσ : sweepTrackName s base (n+1) k (f :: rest) U V =
              sweepTrackName s base n (k+1) rest { U with y₁ := sweepName base k 0 } V ∘
                Equiv.swap (sweepName base k 1) U.bin := by
            funext x; simp only [sweepTrackName,hf,↓reduceIte,Function.comp_apply]
          simp only [sweepPhysX,sweepSlidU,sweepSlidV,hf,↓reduceIte]
          refine (ih _ _ _ _ _ _).trans (List.Perm.of_eq ?_)
          rw [eσ,List.map_append,List.map_map,List.flatMap_cons,← fringeNodes_renameAll T]
          simp only [List.append_assoc]
          congr 1
          exact List.map_congr_left fun v _ => renameNode_renameNode _ _ v
        · have eσ : sweepTrackName s base (n+1) k (f :: rest) U V =
              sweepTrackName s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf
                (sweepPassName base k rest)))) U { V with y₂ := sweepName base (k+1) 0 } ∘
                Equiv.swap (sweepName base (k+1) 1) V.bout := by
            funext x; simp only [sweepTrackName,hf,↓reduceIte,Function.comp_apply]
          simp only [sweepPhysX,sweepSlidU,sweepSlidV,hf,↓reduceIte]
          refine (ih _ _ _ _ _ _).trans ?_
          rw [eσ,List.map_append,List.map_map,List.flatMap_append,List.flatMap_singleton,← fringeNodes_renameAll T]
          have ex : X.map (renameNode (sweepTrackName s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf
              (sweepPassName base k rest)))) U { V with y₂ := sweepName base (k+1) 0 }) ∘
                renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout)) =
              X.map (renameNode (sweepTrackName s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf
              (sweepPassName base k rest)))) U { V with y₂ := sweepName base (k+1) 0 } ∘
                Equiv.swap (sweepName base (k+1) 1) V.bout)) :=
            List.map_congr_left fun v _ => renameNode_renameNode _ _ v
          rw [ex]
          rw [List.perm_iff_count]; intro v
          simp only [List.count_append]
          omega

/-- **The physical other nodes at the end of the sweep** (Lemma 14.9): the sweep ends in a state of the sweep whose
physical other nodes are those of `sweepPhysX`. -/
theorem sweep_physNodes (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∃ X' : List MacroVertex, T.SweepState (T.sweep s base e₀ n k fs m U V uIn vIn) s
        (sweepEnd s base n k fs U V uOut vIn).1 (sweepEnd s base n k fs U V uOut vIn).2.1 uIn
        (sweepEnd s base n k fs U V uOut vIn).2.2 (sweepEnd s base n k fs U V uOut vIn).2.2 [] base e₀ (k + 2 * n) X' ∧
        (T.physOf X').Perm (T.sweepPhysX s base n k fs U V vIn (T.physOf X)) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.path
      subst hv
      exact ⟨X,St.mono T (by omega),by simp only [sweepPhysX]; exact List.Perm.refl _⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.path
        subst hv
        exact ⟨X,St.mono T (by omega),by simp only [sweepPhysX]; exact List.Perm.refl _⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have decf : f.decoder ∈ T.decoders f.shore := (St.leaves f List.mem_cons_self).1.member
      simp only [sweep,sweepEnd,sweepPhysX]
      split_ifs with hf
      · have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨X',St'',ph⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        rw [T.physOf_append _ [_],T.physOf_cons_junction _ [] (T.physNode_bundle _ _ _ _),T.physOf_nil,List.append_nil,
          T.physOf_append,T.physOf_map_rename,T.physOf_of_phys _ (T.physNode_leaf _
          (by simpa [slideLeafBefore] using decf))] at ph
        exact ⟨X',St''.mono T (by omega),ph⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have St₂ := T.sweepState_beforeJ_next m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf'
            (sweepName_not_mem m base k St.fresh 0)
          obtain ⟨X',St'',ph⟩ := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          rw [T.physOf_append _ [_],T.physOf_cons_junction _ [] (T.physNode_bundle _ _ _ _),T.physOf_nil,
            List.append_nil,T.physOf_append,T.physOf_map_rename,T.physOf_of_phys _ (T.physNode_leaf _
            (by simpa [slideLeaf] using decf))] at ph
          exact ⟨X',St''.mono T (by omega),ph⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have hu : f.hostIn = uOut := St.path.1
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          obtain ⟨X',St'',ph⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          rw [T.physOf_append _ [_],T.physOf_cons_junction _ [] (T.physNode_bundle _ _ _ _),T.physOf_nil,
            List.append_nil,T.physOf_append,T.physOf_map_rename,T.physOf_append,
            T.physOf_cons_junction _ _ (T.physNode_bundle _ _ _ _),
            T.physOf_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.physOf_nil,List.append_nil,
            T.physOf_of_phys _ (T.physNode_leaf _ (by simpa [slideLeaf,passedLeaf] using decf))] at ph
          rw [← hu]
          exact ⟨X',St''.mono T (by omega),ph⟩

end ReplayTable

end SymPlGH.Record.Direct
