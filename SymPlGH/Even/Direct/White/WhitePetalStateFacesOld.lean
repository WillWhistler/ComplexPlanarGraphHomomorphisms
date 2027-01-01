module

public import SymPlGH.Even.Direct.White.WhitePetalStateFaces

/-!
# The old nodes after the move of a white petal have their ports on one face

See Section 14. The ports of the interior of the petal lie on the petal
before the cut: each is joined to the loop ribbon `u` through the interior, whose nodes have their ports on one face,
and `u` lies on the petal (`tag4Interior_petal`). After the cut, through the face assignment after the move: nodes with
their ports on one face before the cut and off the born wire keep them on one face (`tag4_faceOlds`); the interior read
through the outer ribbon `vo` of the loop strip (`tag4_faceInterior`) and the owner of the gathered interior, reading
the born wire and `vo` (`tag4_faceOwner`), have all their ports on the face before `pair d`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The interior of the petal lies on the petal before the cut** (Lemma 14.11). -/
theorem tag4Interior_petal (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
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
    ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m, ∀ p ∈ v.2,
      tag4Face M hostIn legs root stem fringe d base rf ds p.1 = d ∨
        tag4Face M hostIn legs root stem fringe d base rf ds p.1 = M.pair (M.rot d) := by
  have col := W.coloured
  have sh := W.shored
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  have PF : PortsOnFaces M G (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) :=
    (tag4Face_olds W w hub hbase F cB dsMem Ob₁ order oldPorts).of_perm
      (T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
        nb step oldNP)
  obtain ⟨-,-,-,-,vU,-⟩ := tag4Face_values col hostIn stem fringe rf cB
  have Gu : G (sweepName base 4 1) = d := by rw [hG,vU,col.pairPair d w.lt]
  intro v hv p hp
  have key : ∀ b, NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) p.1 b →
      M.SameFace (G b) (G p.1) := by
    intro b hl
    induction hl with
    | refl => exact M.sameFace_refl _
    | tail _ hbc ih =>
      obtain ⟨v',hv',hb',hc'⟩ := hbc
      obtain ⟨q,hq,e₁⟩ := List.mem_map.mp hb'
      obtain ⟨q',hq',e₂⟩ := List.mem_map.mp hc'
      rw [← e₁] at ih
      rw [← e₂]
      exact (PF v' hv' q' hq' q hq).trans ih
  have sf := key _ ((bigonInterior_linked hv hp).elim id id)
  rw [Gu] at sf
  exact whitePetal_sameFace_petal col sh w (Or.inl rfl) sf

end ReplayTable

section Olds

variable {M M' : LiveMap} (col : M.Coloured)
  (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
  (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
  (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (base : ℕ) (rf : ℕ → ℕ) (ds : List ℕ)

include col sh w in
/-- **Nodes with their ports on one face before the cut, off the born wire, keep them on one face**
(for Lemma 14.13). -/
theorem tag4_faceOlds
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {L : List MacroVertex} (hL : PortsOnFaces M (tag4Face M hostIn legs root stem fringe d base rf ds) L)
    (h₆ : ∀ v ∈ L, ∀ p ∈ v.2, p.1 ≠ sweepName base 6 0) :
    PortsOnFaces M' (tag4FaceAfter M hostIn legs root stem fringe d base rf ds) L := fun v hv =>
  tag4FaceAfter_ports col sh w hostIn legs root stem fringe base rf ds step (h₆ v hv) (hL v hv)

include col sh w hub in
/-- The outer ribbon `vo` of the loop strip lies on the face before `pair d` after the move. -/
theorem tag4Dart_vo
    (hvo : tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 4 0) = M.rotBefore (M.pair d)) :
    tag4Dart M hostIn legs root stem fringe d base rf ds (sweepName base 4 0) = M.rotBefore (M.pair d) := by
  have n₆ : sweepName base 4 0 ≠ sweepName base 6 0 := fun h => by
    have := (sweepName_injective base h).1; omega
  have v := whitePetal_rotBefore_survives col sh w hub
  rw [← hvo] at v
  rw [tag4Dart_of_face hostIn legs root stem fringe base rf ds n₆ v,hvo]

/-- Ports all read on the face before `pair d` lie on one face. -/
theorem tag4_faceRot {v : MacroVertex}
    (h : ∀ p ∈ v.2, tag4Dart M hostIn legs root stem fringe d base rf ds p.1 = M.rotBefore (M.pair d)) :
    ∀ p ∈ v.2, ∀ p' ∈ v.2, M'.SameFace (tag4FaceAfter M hostIn legs root stem fringe d base rf ds p.1)
      (tag4FaceAfter M hostIn legs root stem fringe d base rf ds p'.1) := by
  intro p hp p' hp'
  unfold tag4FaceAfter
  rw [h p hp,h p' hp']
  exact M'.sameFace_refl _

include col sh w hub in
/-- **The interior read through `vo` lies on the face before `pair d` after the move** (Lemma 14.11): its ports on the
petal and the outer ribbon `vo` of the loop strip in place of `u`. -/
theorem tag4_faceInterior {O : List MacroVertex}
    (petal : ∀ v ∈ O, ∀ p ∈ v.2, p.1 ≠ sweepName base 4 1 →
      tag4Face M hostIn legs root stem fringe d base rf ds p.1 = d ∨
        tag4Face M hostIn legs root stem fringe d base rf ds p.1 = M.pair (M.rot d))
    (hvo : tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 4 0) = M.rotBefore (M.pair d)) :
    PortsOnFaces M' (tag4FaceAfter M hostIn legs root stem fringe d base rf ds)
      (O.map (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0)))) := by
  intro v hv
  obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hv
  refine tag4_faceRot hostIn legs root stem fringe base rf ds fun p hp => ?_
  simp only [renameNode,List.mem_map] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  simp only [loopRename]
  split_ifs with hu
  · exact tag4Dart_vo col sh w hub hostIn legs root stem fringe base rf ds hvo
  · apply tag4Dart_of_not
    rintro ⟨-,-,n₁,n₂⟩
    rcases petal u₀ hu₀ q hq hu with h | h
    · exact n₁ h
    · exact n₂ h

include col sh w hub in
/-- **The owner of the gathered interior lies on the face before `pair d` after the move** (Lemma 14.11): it reads the
born wire and the outer ribbon `vo` of the loop strip. -/
theorem tag4_faceOwner {v : MacroVertex}
    (hv : ∀ p ∈ v.2, p.1 = sweepName base 6 0 ∨ p.1 = sweepName base 4 1)
    (hvo : tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 4 0) = M.rotBefore (M.pair d)) :
    PortsOnFaces M' (tag4FaceAfter M hostIn legs root stem fringe d base rf ds)
      ([v].map (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0)))) := by
  intro v' hv'
  rw [List.map_singleton,List.mem_singleton] at hv'
  subst hv'
  refine tag4_faceRot hostIn legs root stem fringe base rf ds fun p hp => ?_
  simp only [renameNode,List.mem_map] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  have n₆ : sweepName base 6 0 ≠ sweepName base 4 1 := fun h => by
    have := (sweepName_injective base h).1; omega
  rcases hv q hq with h | h
  · simp only [loopRename,h,n₆,↓reduceIte]
    exact tag4Dart_born hostIn legs root stem fringe base rf ds
  · simp only [loopRename,h,↓reduceIte]
    exact tag4Dart_vo col sh w hub hostIn legs root stem fringe base rf ds hvo

end Olds

end SymPlGH.Record.Direct
