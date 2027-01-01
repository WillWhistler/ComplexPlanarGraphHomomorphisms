module

public import SymPlGH.Even.Direct.Leaf.LeafPetalWriter
public import SymPlGH.Even.Direct.Bigon.BigonSweepJunction

/-!
# The state of the sweep of the black leaf petal

See Lemma 14.9. In the sweep of the black leaf petal the far end is the endpoint of
degree two: its COPY node, the one strip on the stem of its corner and its corner (`graftSideNodes`), the grafted decoders
among the other nodes. `SweepState2` is the state `SweepCore` with this far end, the words of its strip and the strand
words of the legs of the grafted decoders. The slides at the hub, each with the junction after its visit, and the passes
keep it (`sweepState2_afterJ_next`, `sweepState2_pass_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The named ribbons of an endpoint of degree two. -/
def graftNames (V : GraftSide) : List ℕ := [V.n,V.ℓ,V.y₁,V.y₂]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The port list of the graft side nodes, written out. -/
theorem portList_graftSideNodes (s : Bool) (V : GraftSide) (cin cout : ℕ) :
    portList (T.graftSideNodes s V cin cout) = V.n :: (V.others ++ [V.ℓ,V.y₁,V.n,V.y₂,V.ℓ,cin,cout]) := by
  simp [graftSideNodes,portList,ports_copyNode,stripNode,cornerNode]

/-- **The state of the sweep of the black leaf petal** (Lemma 14.9): the state `SweepCore` whose far
end is the endpoint of
degree two `V`, with the words of its strip and the strand words of the legs of the grafted decoders. -/
structure SweepState2 (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (base e₀ k : ℕ) (X : List MacroVertex) : Prop where
  core : T.SweepCore m s U (T.graftSideNodes (!s) V vIn uIn) (graftNames V) V.others uIn uOut vIn fs base e₀ k X
  wordsV : T.GraftSideWords (macroWord m) (!s) V
  othersWords : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]

/-- The ports of the far end of degree two are its named ribbons, its other legs, `cin` and `cout`. -/
theorem graftSide_vports (s : Bool) (V : GraftSide) (cin cout : ℕ) :
    ∀ x ∈ portList (T.graftSideNodes s V cin cout), x ∈ graftNames V ∨ x ∈ V.others ∨ x = cin ∨ x = cout := by
  intro x hx
  rw [T.portList_graftSideNodes] at hx
  simp only [graftNames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢
  (first | (clear * -; tauto) | tauto)

/-- The graft names and other ribbons are ports of the graft side nodes. -/
theorem graftSide_vnames (s : Bool) (V : GraftSide) (cin cout : ℕ) :
    ∀ x ∈ graftNames V ++ V.others, x ∈ portList (T.graftSideNodes s V cin cout) := by
  intro x hx
  rw [T.portList_graftSideNodes]
  simp only [graftNames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢
  (first | (clear * -; tauto) | tauto)

/-- The words of the far end are determined by the words of its named ribbons and other legs. -/
theorem sweepState2_of_keep {m m' : Macro} {s : Bool} {U U' : SlideSide} {V : GraftSide} {uIn uOut uOut' vIn : ℕ}
    {fs fs' : List FringeLeaf} {base e₀ k k' : ℕ} {X X' : List MacroVertex}
    (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X)
    (core' : T.SweepCore m' s U' (T.graftSideNodes (!s) V vIn uIn) (graftNames V) V.others uIn uOut' vIn fs' base e₀ k'
      X')
    (keep : ∀ x ∈ graftNames V ++ V.others, macroWord m' x = macroWord m x) :
    T.SweepState2 m' s U' V uIn uOut' vIn fs' base e₀ k' X' := by
  obtain ⟨wℓ,wn,wy,oldW,based⟩ := St.wordsV
  have k₁ : ∀ x ∈ graftNames V, macroWord m' x = macroWord m x := fun x hx => keep x (List.mem_append_left _ hx)
  refine ⟨core',⟨?_,?_,?_,?_,?_⟩,fun o ho => (keep o (List.mem_append_right _ ho)).trans (St.othersWords o ho)⟩
  · rw [k₁ V.ℓ (by simp [graftNames])]; exact wℓ
  · rw [k₁ V.n (by simp [graftNames])]; exact wn
  · rw [k₁ V.y₂ (by simp [graftNames]),k₁ V.y₁ (by simp [graftNames])]; exact wy
  · rw [k₁ V.y₁ (by simp [graftNames])]; exact oldW
  · rw [k₁ V.y₁ (by simp [graftNames])]; exact based

/-- **A leaf of the shore of the hub slides** (Lemma 14.9): the state of the sweep of the black leaf petal is kept. -/
theorem sweepState2_after_next (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    T.SweepState2 (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
        U.bout (sweepName base k 1) (sweepName base k 2) U.others) s { U with y₁ := sweepName base k 0 } V uIn
      f.hostOut vIn rest base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
        FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1)
          U.bin)) := by
  obtain ⟨core',keep⟩ := T.sweepCore_after_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core hf
  exact T.sweepState2_of_keep St core' keep

/-- **A leaf of the shore of the hub slides, and the junction follows its visit** (Section 14): the state of the
sweep of the black leaf petal is kept; the slid leaf ends on the fresh ribbon `sweepName base k 3` and the junction joins
the other nodes. -/
theorem sweepState2_afterJ_next (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    T.SweepState2 (T.slideAfterJ m s f U uIn base k e₀) s { U with y₁ := sweepName base k 0 } V uIn f.hostOut vIn rest
      base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
        FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1)
          U.bin) ++
        [bundleNode e₀ ((T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others).address (sweepName base k 0))
          (sweepName base k 3) [(sweepName base k 0,false)]]) := by
  obtain ⟨core',keep⟩ := T.sweepCore_afterJ_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core hf
  exact T.sweepState2_of_keep St core' keep

/-- **A leaf of the shore of the endpoint of degree two passes the rest of the interval** (Lemma 14.9): the state of
the sweep of the black leaf petal is kept. -/
theorem sweepState2_pass_next (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.SweepState2 (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s U V uIn f.hostIn vIn
      (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
        [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) base e₀ (k+1)
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)]) := by
  obtain ⟨core',keep⟩ := T.sweepCore_pass_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core hf ne mates
  exact T.sweepState2_of_keep St core' keep

end ReplayTable

end SymPlGH.Record.Direct
