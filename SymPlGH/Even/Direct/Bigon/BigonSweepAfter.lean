module

public import SymPlGH.Even.Direct.Bigon.BigonSweepCoreAfter

/-!
# One step of the sweep: a leaf of the shore of the first corner

See Lemma 14.9. In a state of the sweep whose first leaf has the shore
`s` of the corner `U`, the leaf slides to just before the bare corner of the vertex of `U`
(`macroDenote_slideAfterPlane`): the value is kept and the drawing is again a state of the sweep, on the rest of
the interval, with the corner of `U` writing the host ribbon the leaf wrote, the wire of the strip of `U` cut at
the new ribbon `y_m` (the strip of `U` now reads `y_m → y₂`), and the moved leaf among the other nodes (renamed
with them by the exchange of the new host ribbon `b₀` and the host ribbon read by the bare corner). The far end `V`
is a frame of the slide: the statements are those of the state with its far end given by its nodes
(`sweepCore_after_next`), with `V` kept.

* `ReplayTable.sweepState_after_data`, `ReplayTable.sweepState_after_value`, `ReplayTable.sweepState_after_nodes`,
  `ReplayTable.sweepState_after_words`, `ReplayTable.sweepState_after_names`, `ReplayTable.sweepState_after_next`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ports of the nodes of a state of the sweep are ribbons of the drawing. -/
theorem SweepState.portNames {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    ∀ x ∈ portList (T.sideNodes s U uIn uOut ++ T.sideNodesV (!s) V vIn uIn ++ fs.flatMap (FringeLeaf.nodes T) ++ X),
      x ∈ m.2.1.map Prod.fst :=
  (St.toCore T).portNames T

/-- The named ribbons of a state of the sweep are ribbons of the drawing. -/
theorem SweepState.namesIn {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    ∀ x ∈ sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons), x ∈ m.2.1.map Prod.fst :=
  (St.toCore T).namesIn T

/-- The data of the slide of the first leaf of a state of the sweep, when it has the shore of `U`. -/
theorem sweepState_after_data (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout :: sweepName base k 1 ::
      sweepName base k 2 :: uIn :: f.hostIn :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup ∧
    (∀ o ∈ U.others, o ∉ U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)) ∧
    (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others).Subperm m.2.2 :=
  T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)

/-- **A leaf of the shore of the first corner slides** (Lemma 14.9): the drawing after the slide is again a state of
the sweep, on the rest of the interval. -/
theorem sweepState_after_next (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    T.SweepState (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others) s { U with y₁ := sweepName base k 0 } V uIn f.hostOut vIn
      rest base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
        FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1)
          U.bin)) := by
  obtain ⟨C,keep⟩ := T.sweepCore_after_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T) hf
  exact C.toState T (T.sideWords_of_keep (fun x hx => keep x (List.mem_append_left _ hx)) St.wordsV)

end ReplayTable

end SymPlGH.Record.Direct
