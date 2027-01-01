module

public import SymPlGH.Even.Direct.White.WhitePetalStateReplayCases
public import SymPlGH.Even.Direct.White.WhitePetalStateFacesOld
public import SymPlGH.Even.Direct.ShapeMoveBorn

/-!
# The move of a white petal gives a shape of the live map after the cut

Lemma 14.11. At a
white leaf petal of a route-typed shape whose hub has degree at least four, with written data of the shape and a face
assignment of its stems, the state after the move (`tag4State`) is a shape of the live map after the cut, is
route-typed, and has the value of the state up to `tag4Scale`, which is not zero: for a bare petal
(`tag4Next_bare`), at a clear of a transparent interior (`tag4Next_clear`) and at a fold of a gathered vacuum
(`tag4Next_fold`). The drawing after the move is written by the data after the move, with the face assignment after the
cut (`tag4FaceAfter`); its events are a well-formed record of outputs above the base and replay its ribbons of old
letters (`tag4Events_wf`, `tag4_replays`); a fold bears the wire reading the current letter of the vacuum. So, at the
drawing data of any shape, the move gives a shape of the live map after the cut (`ReplayTable.Shape.tag4State_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ribbons of the swept front of a bare petal are ribbons of the state. -/
theorem tag4Bare_names (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (hb : Tag4Bare M stem fringe d) :
    ∀ e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst := by
  have hPB : PetalBare (fringe (M.pair d) ++ (fringe (M.rot d)).map (FringeLeaf.renameAll
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))))
      (stem (M.pair d)) (stem (M.face (M.rot d))) := ⟨by simp [hb.1,hb.2.1],hb.2.2.1,hb.2.2.2⟩
  intro e he
  simp only [tag4WriteSwept,tag4WriteFront,petalFront,petalConnect] at he
  rw [ite_eq_left hPB] at he
  rcases Macro.names_replaceRegion_sub _ _ _ _ [] e he with h | h
  · exact T.tag4Merged_names M m hostIn legs root stem d e h
  · exact absurd h (by simp)

/-- The ribbons of the bundled front are ribbons of the state or named at the steps `0`, `2` and `4` of the sweep. -/
theorem tag4Loop_names (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    ∀ e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst,
      e < base ∨ ∃ k j, (k = 0 ∨ k = 2 ∨ k = 4) ∧ e = sweepName base k j := by
  obtain ⟨-,-,-,-,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesSw,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  intro e he
  rcases (namesL e).mp he with ⟨hF,-⟩ | h | h
  · rcases namesSw e hF with h | ⟨k,j,hk,h⟩
    · exact Or.inl (hbase e h)
    · rcases hk with rfl | rfl
      · exact Or.inr ⟨0,j,Or.inl rfl,h⟩
      · exact Or.inr ⟨2,j,Or.inr (Or.inl rfl),h⟩
  · exact Or.inr ⟨4,0,Or.inr (Or.inr rfl),h⟩
  · exact Or.inr ⟨4,1,Or.inr (Or.inr rfl),h⟩

/-- No ribbon of the bundled front is the born wire. -/
theorem tag4Loop_notBorn (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    ∀ e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst, e ≠ sweepName base 6 0 := by
  intro e he h
  rcases T.tag4Loop_names R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order nb
    e he with h' | ⟨k,j,hk,e'⟩
  · have := sweepName_ge base 6 0; omega
  · rw [h] at e'
    have := (sweepName_injective base e').1
    omega

/-- The old nodes off the interior of the petal have their ports on one face before the cut and read no born wire. -/
theorem tag4OldOut_faces (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M (tag4Face M hostIn legs root stem fringe d base rf ds)
        (T.tag4OldOut M hostIn legs root stem fringe old d base m) ∧
      ∀ v ∈ T.tag4OldOut M hostIn legs root stem fringe old d base m, ∀ p ∈ v.2, p.1 ≠ sweepName base 6 0 := by
  have PF := tag4Face_olds W w hub hbase F cB dsMem Ob₁ order oldPorts
  have hNP := T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb step oldNP
  obtain ⟨-,wfL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb
  have notB := T.tag4Loop_notBorn R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb
  refine ⟨fun v hv => PF v (List.mem_filter.mp hv).1,fun v hv p hp => ?_⟩
  have hv' : v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2 :=
    hNP.symm.subset (List.mem_filter.mp hv).1
  have hvL : v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2 := (List.mem_filter.mp hv').1
  exact notB _ (wfL.ports v hvL p hp)

end ReplayTable

end SymPlGH.Record.Direct
