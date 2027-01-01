module

public import SymPlGH.Even.Direct.Bigon.BigonSweepCorePass

/-!
# One step of the sweep: a leaf of the shore of the second corner passes the rest of the interval

See Section 14: for an `L` leaf `f` that leaf is passed across the remaining suffix `D` in one operation to put it
next to `P_k`; this is one strip through `V` on the moved leaf, with its cut ports rejoined in
order. In a state of the sweep whose first leaf `f` has the shore `!s` of the corner `V`, the
corner of `f` passes the rest of the interval (`passStep`, Section 14: the pass of Lemma 14.9 of `f` across all the
following leaves at once, one bundled strip on the leg of `f`): the value is kept and the drawing is a state of the
sweep on the renamed rest followed by `f`, which is now the last leaf, next to `V`. The far end `V` is a frame of the
pass: the statements are those of the state with its far end given by its nodes (`sweepCore_pass_next`), with `V`
kept.

* `ReplayTable.sweepState_pass_data`, `ReplayTable.sweepState_pass_value`, `ReplayTable.sweepState_pass_nodes`,
  `ReplayTable.sweepState_pass_words`, `ReplayTable.sweepState_pass_names`, `ReplayTable.sweepState_pass_next`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The data of the pass of the first leaf of a state of the sweep over the rest of the interval. -/
theorem sweepState_pass_data (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) :
    m.2.2.Perm ((cornerNode (T.L.corner (!s)) (linkEnd f.leg f.links) f.hostIn f.hostOut ::
        rest.flatMap (FringeLeaf.nodes T)) ++ (decoderNode f.decoder f.input f.leg ::
        linkNodes (T.strip (!s)) f.leg f.links ++ (T.sideNodes s U uIn f.hostIn ++ T.sideNodesV (!s) V vIn uIn ++ X))) ∧
    (f.hostOut :: rest.flatMap leafRibbons).Nodup ∧
    linkEnd f.leg f.links ∉ f.hostOut :: rest.flatMap leafRibbons ∧
    f.hostIn ∉ f.hostOut :: rest.flatMap leafRibbons ∧
    (∀ x ∈ (rest.flatMap leafOld).map (sweepPassName base k rest) ++
      [sweepName base k 3,sweepName base k 4,sweepName base k 5], x ∉ m.2.1.map Prod.fst) ∧
    ((rest.flatMap leafOld).map (sweepPassName base k rest) ++ (sweepName base k 3 :: sweepName base k 4 ::
      sweepName base k 5 :: (f.hostOut :: pathInternal rest))).Nodup :=
  T.sweepCore_pass_data m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T) hf

/-- **A leaf of the shore of the second corner passes the rest of the interval** (Lemma 14.9): the value is kept
and the drawing is well formed. -/
theorem sweepState_pass_value (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.passStep m (!s) (sweepPassName base k rest) rest
      (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) ∧
    (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).WellFormed ∧
    (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.2.Perm
      ((decoderNode f.decoder f.input f.leg :: linkNodes (T.strip (!s)) f.leg f.links ++
        (T.sideNodes s U uIn f.hostIn ++ T.sideNodesV (!s) V vIn uIn ++ X)) ++
        bundlePassNodes T (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
          (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ (m.crossAt (pathCrossings rest))) :=
  T.sweepCore_pass_value m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T) hf ne mates

/-- **A leaf of the shore of the second corner passes the rest of the interval** (Lemma 14.9): the drawing after the
pass is a state of the sweep on the renamed rest followed by the leaf. -/
theorem sweepState_pass_next (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.SweepState (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s U V uIn f.hostIn vIn
      (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) base e₀ (k+1)
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)]) := by
  obtain ⟨C,keep⟩ := T.sweepCore_pass_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T) hf ne mates
  exact C.toState T (T.sideWords_of_keep (fun x hx => keep x (List.mem_append_left _ hx)) St.wordsV)

end ReplayTable

end SymPlGH.Record.Direct
