module

public import SymPlGH.Even.Direct.StemRotateCopy
public import SymPlGH.Even.Direct.StemBundleRecord

/-!
# The data of a written drawing during the clearing of a white bigon

See Section 14. The clearing passes of a white bigon act on a written drawing
step by step: a corner pass, a reading of a COPY node from another leg, a clearing through a COPY node, a strip on the
empty word and a bundling. Each step acts on the drawing together with the data it writes (`ClearData`: the drawing,
the host ribbons read by the corners, the COPY legs, the roots, stems and fringe leaves, the old nodes and the face
assignment). A step keeps the written drawing (`ClearData.Written`) and the face assignment (`ClearData.Faces`) and
names its new ribbons in the slots of its index above a base (`SlotsBelow`). The step of a corner pass
(`clearPassD`) is the pass with the exchange of names (`passCorner_written`), or nothing when the interval is empty.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The data of a written drawing during a clearing. -/
structure ClearData where
  m : Macro
  hostIn : ℕ → ℕ
  legs : ℕ → List ℕ
  root : ℕ → ℕ
  stem : ℕ → List StripLink
  fringe : ℕ → List FringeLeaf
  old : List MacroVertex
  rf : ℕ → ℕ

/-- The drawing writes the live map with the data. -/
def ClearData.Written {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (D : ClearData) : Prop :=
  WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe

/-- The face assignment of the data. -/
def ClearData.Faces {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (D : ClearData) : Prop :=
  StemFaces T M D.m D.old D.stem D.fringe D.rf

/-- Every ribbon of the drawing is below the base `b` or in a slot of a step before `K`. -/
def SlotsBelow (b K : ℕ) (m : Macro) : Prop :=
  ∀ e ∈ m.2.1.map Prod.fst, e < b ∨ ∃ k j, k < K ∧ e = sweepName b k j

/-- Slots below a bound for a step bound stay below it for every larger step bound. -/
theorem SlotsBelow.mono {b K K' : ℕ} {m : Macro} (h : SlotsBelow b K m) (le : K ≤ K') : SlotsBelow b K' m :=
  fun e he => (h e he).imp_right fun ⟨k, j, hk, e'⟩ => ⟨k, j, by omega, e'⟩

/-- A name of a slot of the step `K` is not a ribbon of a drawing named below that step. -/
theorem SlotsBelow.fresh {b K : ℕ} {m : Macro} (h : SlotsBelow b K m) (j : ℕ) :
    sweepName b K j ∉ m.2.1.map Prod.fst := by
  intro hm
  rcases h _ hm with lt | ⟨k, j', hk, e⟩
  · unfold sweepName at lt; omega
  · have := (sweepName_injective b e).1; omega

/-- **The fresh names of a corner pass at the step `kk`**: the renamed old ribbons of the passed leaves in the slots
from `3`, and the slots `0`, `1`, `2`. They are distinct, and none is a ribbon of a drawing named below the step. -/
theorem passFresh_slots {b kk : ℕ} {m : Macro} (slots : SlotsBelow b kk m) {olds : List ℕ} (ndOlds : olds.Nodup) :
    (∀ x ∈ olds.map (passName b kk 3 olds) ++ [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2],
      x ∉ m.2.1.map Prod.fst) ∧
    (olds.map (passName b kk 3 olds) ++ [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2]).Nodup := by
  have σval : ∀ e ∈ olds, ∃ j, 3 ≤ j ∧ passName b kk 3 olds e = sweepName b kk j :=
    (passSlots_passName b kk 3 olds).1
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, -, hj⟩ := σval e he
      rw [hj]; exact slots.fresh j
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact slots.fresh _
  · refine List.nodup_append.mpr ⟨?_, ?_, fun x hx y hy e => ?_⟩
    · exact ndOlds.map_on fun x hx y _ e => passName_injOn b kk 3 olds hx e
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, by simp⟩⟩ <;> have := (sweepName_injective b e).2 <;> omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj3, hj⟩ := σval e' he'
      rw [hj] at e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> have := (sweepName_injective b e).2 <;> omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A written drawing writes the live map with its physical material read off its stems and fringe leaves. -/
theorem WrittenData.to_stem_physical {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    WrittenData T M m hostIn legs (T.stemPhysical M root stem fringe) old root stem fringe :=
  { W with
    nodes := W.nodes.trans ((((List.Perm.refl _).append W.phys).append (List.Perm.refl old)))
    phys := List.Perm.refl _ }

/-- **A written drawing with words appended to its word program** writes the same live map. -/
theorem WrittenData.extendWords {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (more : WordProgram) :
    WrittenData T M (m.extendWords more) hostIn legs physical old root stem fringe := by
  have kw : ∀ e ∈ m.2.1.map Prod.fst, macroWord (m.extendWords more) e = macroWord m e := fun e he =>
    macroWord_extendWords' m (NamesOK.of_wellFormed W.wf) more e he
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  refine { W with
    wf := m.wellFormed_extendWords W.wf more
    nodes := W.nodes
    chains := fun k hk => chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (stem_in k hk e he)) (W.chains k hk)
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => by rw [kw _ (namesB k hk).2]; exact W.hostWord k hk
    hostOutWord := fun k hk f hf => by
      rw [kw _ (leafIn k hk f hf _ List.mem_cons_self)]; exact W.hostOutWord k hk f hf }
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := W.leaves k hk f hf
  have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
    intro e he
    simp only [leafRibbons, List.mem_cons, List.mem_append]
    rcases List.mem_append.mp he with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨d₁, d₂, chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (leafIn k hk f hf e (inL e he))) d₃, ?_, ?_⟩
  · rw [kw _ (leafIn k hk f hf _ inputIn)]; exact d₄
  · rw [kw _ (leafIn k hk f hf _ inputIn)]; exact d₅

/-- The faces of a drawing with words appended to its word program are those before. -/
theorem StemFaces.extendWords {M : LiveMap} {m : Macro} {old : List MacroVertex} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) (h : NamesOK m)
    (more : WordProgram) : StemFaces T M (m.extendWords more) old stem fringe rf := by
  refine ⟨fun c e he hold => ?_, F.olds, F.leaves, F.stems⟩
  have he' : e ∈ m.ribbonNames := he
  refine F.darts c e he' ?_
  obtain ⟨a, ha, ho⟩ := hold
  exact ⟨a, by rw [← macroWord_extendWords' m h more e he']; exact ha, ho⟩

/-- **The step of a corner pass** (Theorem 14.10): the corner of `i` passes its interval, its names
restored, with the new
ribbons in the slots of the step `K` above `b`; nothing when the interval is empty. -/
def clearPassD (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) : ClearData :=
  if D.fringe i = [] then D else
    { m := (T.passOpt D.m (M.shore i) (passName b kk 3 ((D.fringe i).flatMap leafOld)) (D.fringe i)
          (legName (M.name i)) (D.hostIn i) (D.hostIn (M.face i)) (hostName (M.name i)) (sweepName b kk 0)
          (sweepName b kk 1) (sweepName b kk 2) e₀).rename
          (passSwap (sweepName b kk 0) (legName (M.name i)) (hostName (M.name i)) (D.hostIn (M.face i)))
      hostIn := passedHostIn M D.hostIn i
      legs := fun v => (D.legs v).map (Equiv.swap (sweepName b kk 0) (legName (M.name i)))
      root := fun k => Equiv.swap (sweepName b kk 0) (legName (M.name i)) (D.root k)
      stem := passedStem D.stem i (sweepName b kk 0) (legName (M.name i)) (sweepName b kk 1) (sweepName b kk 2)
      fringe := passedFringe M D.hostIn D.fringe (passName b kk 3 ((D.fringe i).flatMap leafOld)) i
      old := D.old ++ [bundleNode e₀ (D.m.crossAt (pathCrossings (D.fringe i))) (sweepName b kk 2)
          (pathCrossings (D.fringe i)),
        unbundleNode e₀ (D.m.crossAt (pathCrossings (D.fringe i))) (sweepName b kk 1)
          (passName b kk 3 ((D.fringe i).flatMap leafOld)) (pathCrossings (D.fringe i))]
      rf := passedFace M D.rf i (sweepName b kk 1) (sweepName b kk 2) (passName b kk 3 ((D.fringe i).flatMap leafOld))
        (D.fringe i) }

set_option maxHeartbeats 800000 in
/-- **The step of a corner pass keeps the written drawing** (Section 14), and it is a typed step. -/
theorem clearPassD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) :
    let D' := T.clearPassD M D i b kk e₀
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b (kk + 1) D'.m ∧
      D'.m.1.length ≥ D.m.1.length ∧ (∀ x < D.m.1.length, D'.m.1.word x = D.m.1.word x) ∧
      D'.fringe i = [] ∧ ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := by
  intro D'
  by_cases hfs : D.fringe i = []
  · have e : D' = D := by simp [D', clearPassD, hfs]
    rw [e]
    exact ⟨rfl, hW, hF, id, slots.mono (by omega), le_refl _, fun _ _ => rfl, hfs,
      fun R _ => typedStep_refl T R D.m⟩
  -- the fresh names of the step
  set olds := (D.fringe i).flatMap leafOld with holds
  set σ := passName b kk 3 olds with hσ
  have ndOlds : olds.Nodup := by
    have := (List.nodup_flatMap.mp hW.leafOlds).1 i hi
    exact this
  have σval : ∀ e ∈ olds, ∃ j, 3 ≤ j ∧ σ e = sweepName b kk j := fun e _ =>
    ⟨3 + olds.idxOf e, by omega, rfl⟩
  obtain ⟨freshNew, ndFresh⟩ := passFresh_slots slots ndOlds
  obtain ⟨v, W', -, namesSub, progs, planar, -, -, -, typed⟩ := T.passCorner_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi hfs σ (sweepName b kk 0)
    (sweepName b kk 1) (sweepName b kk 2) e₀ freshNew ndFresh empty helen
  have F' := T.passCorner_faces M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
    D.fringe D.rf hW hF hi hfs σ (sweepName b kk 0) (sweepName b kk 1) (sweepName b kk 2) e₀ freshNew ndFresh empty helen
  simp only [D', clearPassD, hfs, ↓reduceIte]
  refine ⟨v, W', F', planar, fun x hx => ?_, progs.1, progs.2, by simp [passedFringe], typed⟩
  rcases namesSub x hx with h | h
  · exact (slots x h).imp_right fun ⟨k, j, hk, e'⟩ => ⟨k, j, by omega, e'⟩
  · right
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
      obtain ⟨j, -, hj⟩ := σval e' he'
      exact ⟨kk, j, by omega, hj⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨kk, 0, by omega, rfl⟩
      · exact ⟨kk, 1, by omega, rfl⟩
      · exact ⟨kk, 2, by omega, rfl⟩

end ReplayTable

end SymPlGH.Record.Direct
