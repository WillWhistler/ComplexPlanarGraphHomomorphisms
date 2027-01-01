module

public import SymPlGH.Even.Direct.White.WhitePetalStateOld

/-!
# The fold of a white petal on a written state

Lemma 14.11.
When the factor of the fused interior on the bank of the shore of the hub is a vacuum `ω`, the bundled front is gathered
(`tag4Gathered`, with the owner `tag4FoldOwner`) and folded (`tag4Folded`). On a written state the folded drawing has
the value of the state up to the scale of the fusion and `d_Q^(1/2)`, is typed, plane, written by the data after the
move, extends the program of the state by words of old and physical letters, keeps its ribbons of old letters based at
the source one with a port of each flag, and its old nodes (the old nodes and junctions outside the interior, and the
owner reading the outer ribbon `vo` of the loop strip in place of `u`) are nodes the gather writes (`tag4Fold_facts`).
The other legs of the hub COPY node carry no old letter (`tag4OtherLegs_notOld`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The gathered drawing of the petal at a vacuum `ω`** (for Lemma 14.13). -/
abbrev tag4Gathered (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (ω : ℕ) : Macro :=
  X.gatherWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
    (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
    (sweepName base 4 1) (M.shore (M.pair d)) ω (sweepName base 6 0)

/-- **The owner of the gathered interior of the petal at a vacuum `ω`.** -/
abbrev tag4FoldOwner (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (ω : ℕ) : MacroVertex :=
  X.gatherOwner (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
    (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
    (sweepName base 4 1) (M.shore (M.pair d)) ω (sweepName base 6 0)

/-- **The folded drawing of the petal at a vacuum `ω`** (Lemma 14.11). -/
abbrev tag4Folded (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (ω : ℕ) : Macro :=
  T.tag4WriteFold M hostIn legs root stem fringe d base X ω (sweepName base 6 0) []
    [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
        (T.tag4Gathered X M hostIn legs root stem fringe d base m ω)

/-- With a vacuum factor the tag-4 writer, in closed form. -/
theorem tag4Write_folded (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro)
    (h : ¬Tag4Bare M stem fringe d) {ω : ℕ} (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) :
    T.tag4Write X M hostIn legs root stem fringe d base m = T.tag4Folded X M hostIn legs root stem fringe d base m ω :=
  T.tag4Write_fold X M hostIn legs root stem fringe d base m h hω

/-- **The other legs of the hub COPY node of the bundled front carry no old letter** (Lemma 14.11): they are legs of the
COPY node of the hub after the move, which carry strand letters. -/
theorem tag4OtherLegs_notOld (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ x ∈ tag4OtherLegs M legs root stem d base,
      ¬∀ a ∈ macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) x, a.1 ∈ T.oldLetters := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  obtain ⟨-,-,-,w₂,-,-,-,-,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  have hF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord mL e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := fun e he =>
    (T.tag4Loop_wordsR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order nb e
      he).2.2
  have legB : macroWord mL (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)] := by
    rw [← W.ends _ bB]; exact w₂
  have CW := T.chains4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
    step mL hF legB
  have CL := T.copy_legs4 M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order col' step
  have hubCopy : copyNode T.L (legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base) ∈
      M'.copies T.L (legs4 M legs root stem d base) :=
    (T.copies4_perm M M' col col' sh legs root stem d base w hub step).symm.subset
      (List.mem_append_right _ (List.mem_singleton_self _))
  intro x hx hold
  obtain ⟨v₀,hv₀,e⟩ := List.mem_map.mp hubCopy
  have e' := congrArg (fun v : MacroVertex => v.2.map Prod.fst) e
  simp only [copyNode,List.map_map,Function.comp_def,List.map_id'] at e'
  have hx' : x ∈ legs4 M legs root stem d base v₀ := by rw [e']; exact List.mem_cons_of_mem _ hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ((CL v₀ hv₀).subset hx')
  have kB : k ∈ M'.blackDarts := (List.mem_filter.mp hk).1
  have hw := (CW k kB).1 _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self)
  rw [hw] at hold
  exact T.strand_notOld _ (hold _ (List.mem_singleton_self _))

end ReplayTable

end SymPlGH.Record.Direct
