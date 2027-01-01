module

public import SymPlGH.Paper.Witnesses.PinnedIsingGadgets
public import SymPlGH.Paper.Witnesses.RankOneParse

/-!
# The four-weight Ising code of a pinned plane input

Section 48. From the multigraph code of a pinned plane
input, its pins with a bit for every colour, and a site bit for every vertex
degree, we write a planar graph code with four edge labels and site bits
(`faceGadgetCode`, `faceLabels`, `faceSites`). It is the star over the first
pin of each pinned vertex with every edge subdivided: an old edge gets the
labels `0, 1` (weights `κ, 0`), a spoke to a vertex pinned to `0` the labels
`1, 1` (weights `0, 0`), a spoke to a vertex pinned to `1` the labels `2, 3`
(weights `2, -1/2`). The free vertices carry their site bits, the centre the
parity of their number, and the new vertices none.

`faceGadget_value`: the code is planar, and the pinned Ising sum is
`1/2 · (2/3)^{#pins to 1}` times its labelled Ising sum with the weights
`![κ, 0, 2, -1/2]`. Planarity comes from the star over the pins of one face
(`starGraph_planar`) and from subdividing every edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open scoped BigOperators

/-! ### Invariance under isomorphism -/

theorem tableIsingSum_congr {K : Type} [Field K] {V E V' E' : Type} [Fintype V] [Fintype E]
    [Fintype V'] [Fintype E'] [DecidableEq V] [DecidableEq V']
    (G : MultiGraph V E) (G' : MultiGraph V' E') (ev : V ≃ V') (ee : E ≃ E')
    (hsrc : ∀ e, G'.src (ee e) = ev (G.src e)) (hdst : ∀ e, G'.dst (ee e) = ev (G.dst e))
    (table : E → Fin 2 → K) (table' : E' → Fin 2 → K) (htab : ∀ e, table' (ee e) = table e)
    (sites : V → Bool) (sites' : V' → Bool) (hs : ∀ v, sites' (ev v) = sites v) :
    tableIsingSum G' table' sites' = tableIsingSum G table sites := by
  unfold tableIsingSum
  symm
  refine Fintype.sum_equiv (ev.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
  congr 1
  · exact Fintype.prod_equiv ev _ _ fun v => by simp [Equiv.arrowCongr_apply, hs]
  · exact Fintype.prod_equiv ee _ _ fun e => by simp [Equiv.arrowCongr_apply, hsrc, hdst, htab]

/-! ### The code -/

section Code

variable (pinBit : ℕ → Bool) (siteBit : ℕ → ℕ → Bool)

/-- Equality of the first coordinates. -/
def keyTest (p : ℕ × ℕ) : Bool := decide (p.1 = p.2)

/-- The pins with the bit of their colour. -/
def faceBitPins (pins : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  pins.map fun p => (p.1, pinBit p.2)

/-- The first pin of every pinned vertex. -/
def faceSpokes (pins : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  PlanarHom.ListDedupMachines.dedupByFirst keyTest (faceBitPins pinBit pins)

/-- The endpoints of the edges of a code. -/
def faceEnds (g : MixedCode) : List (ℕ × ℕ) :=
  g.edges.map fun e => (e.1, e.2.1)

/-- The edges of the star: the old edges, then one spoke from the centre
`g.vertices` to every pinned vertex. -/
def faceStarEdges (g : MixedCode) (pins : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  faceEnds g ++ (faceSpokes pinBit pins).map fun s => (g.vertices, s.1)

/-- The halves of the subdivided star: first every edge from its source to
its new vertex, then every edge from its new vertex to its target. -/
def faceGadgetEdges (g : MixedCode) (pins : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (faceStarEdges pinBit g pins).zipIdx.map (fun x => (x.1.1, g.vertices + 1 + x.2)) ++
    (faceStarEdges pinBit g pins).zipIdx.map (fun x => (g.vertices + 1 + x.2, x.1.2))

/-- **The gadget code**: the star with every edge subdivided. -/
def faceGadgetCode (g : MixedCode) (pins : List (ℕ × ℕ)) : PlanarHom.Complexity.GraphCode :=
  ⟨g.vertices + 1 + (faceStarEdges pinBit g pins).length, faceGadgetEdges pinBit g pins⟩

/-- The labels of the halves, among the weights `![κ, 0, 2, -1/2]`. -/
def faceLabels (g : MixedCode) (pins : List (ℕ × ℕ)) : List ℕ :=
  (g.edges.map (fun _ => 0) ++ (faceSpokes pinBit pins).map fun s => if s.2 then 2 else 1) ++
    (g.edges.map (fun _ => 1) ++ (faceSpokes pinBit pins).map fun s => if s.2 then 3 else 1)

/-- The site bit of a free vertex. -/
def faceFree (g : MixedCode) (pins : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  siteBit i (PlanarHom.GraphDegreeMachines.degree g i) &&
    !decide (i ∈ (faceSpokes pinBit pins).map Prod.fst)

/-- The site bits of the free vertices, in vertex order. -/
def faceFreeList (g : MixedCode) (pins : List (ℕ × ℕ)) : List Bool :=
  (List.range g.vertices).map (faceFree pinBit siteBit g pins)

/-- The site bits of the gadget code: the free sites, the parity of their
number at the centre, and no site at the new vertices. -/
def faceSites (g : MixedCode) (pins : List (ℕ × ℕ)) : List Bool :=
  faceFreeList pinBit siteBit g pins ++
    [decide (Odd ((faceFreeList pinBit siteBit g pins).filter id).length)] ++
    (faceStarEdges pinBit g pins).map fun _ => false

/-- The scalar `1/2 · (2/3)^{#pins to 1}`. -/
def faceScale (K : Type) [Field K] (pins : List (ℕ × ℕ)) : K :=
  (1 / 2) * (2 / 3 : K) ^ ((faceSpokes pinBit pins).filter fun s => s.2).length

end Code

/-! ### The first pins -/

section Spokes

variable (pinBit : ℕ → Bool)

theorem keyTest_equivalence : Equivalence (PlanarHom.ListDedupMachines.Rel keyTest) :=
  ⟨fun _ => by simp [PlanarHom.ListDedupMachines.Rel, keyTest],
    fun h => by simp_all [PlanarHom.ListDedupMachines.Rel, keyTest],
    fun h₁ h₂ => by simp_all [PlanarHom.ListDedupMachines.Rel, keyTest]⟩

theorem faceSpokes_sublist (pins : List (ℕ × ℕ)) :
    (faceSpokes pinBit pins).Sublist (faceBitPins pinBit pins) :=
  PlanarHom.ListDedupMachines.dedupByFirst_sublist _ _

theorem faceSpokes_keys_nodup (pins : List (ℕ × ℕ)) :
    ((faceSpokes pinBit pins).map Prod.fst).Nodup := by
  have h := PlanarHom.ListDedupMachines.dedupByFirst_pairwise keyTest (keyTest_equivalence)
    (faceBitPins pinBit pins)
  rw [List.Nodup, List.pairwise_map]
  exact h.imp fun hr => by simpa [PlanarHom.ListDedupMachines.Rel, keyTest] using hr

theorem faceSpokes_cover (pins : List (ℕ × ℕ)) (p : ℕ × Bool) (hp : p ∈ faceBitPins pinBit pins) :
    ∃ s ∈ faceSpokes pinBit pins, s.1 = p.1 := by
  obtain ⟨s, hs, hr⟩ := PlanarHom.ListDedupMachines.dedupByFirst_coverage keyTest
    (keyTest_equivalence) _ p hp
  exact ⟨s, hs, by simpa [PlanarHom.ListDedupMachines.Rel, keyTest, eq_comm] using hr⟩

/-- A retained pin is the first pin of its vertex. -/
theorem faceSpokes_first (pins : List (ℕ × ℕ)) (s : ℕ × Bool) (hs : s ∈ faceSpokes pinBit pins) :
    (faceBitPins pinBit pins).find? (fun p => decide (p.1 = s.1)) = some s := by
  have hmem : s ∈ faceBitPins pinBit pins := (faceSpokes_sublist pinBit pins).subset hs
  obtain ⟨p0, hp0⟩ : ∃ p0, (faceBitPins pinBit pins).find? (fun p => decide (p.1 = s.1)) =
      some p0 := by
    cases h : (faceBitPins pinBit pins).find? (fun p => decide (p.1 = s.1)) with
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (h s hmem) (by simp)
    | some p0 => exact ⟨p0, rfl⟩
  obtain ⟨hkey, before, after, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hp0
  have hkey' : p0.1 = s.1 := by simpa using hkey
  have hp0mem : p0 ∈ faceSpokes pinBit pins := by
    unfold faceSpokes PlanarHom.ListDedupMachines.dedupByFirst
    rw [hsplit]
    apply PlanarHom.ListDedupMachines.first_representative_mem
    intro b hb hr
    have := hbefore b hb
    simp only [PlanarHom.ListDedupMachines.Rel, keyTest, decide_eq_true_eq] at hr
    simp_all
  have heq : p0 = s := List.inj_on_of_nodup_map (faceSpokes_keys_nodup pinBit pins)
    hp0mem hs hkey'
  rw [hp0, heq]

end Spokes

/-! ### The data of a pinned input -/

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q) (pinBit : ℕ → Bool) (siteBit : ℕ → ℕ → Bool)

/-- The mixed code of the input graph. -/
abbrev mixed : MixedCode := input.graph.toPlanarHomMixedCode

/-- The number of retained spokes. -/
abbrev spokeCount : ℕ := (faceSpokes pinBit input.pinPairs).length

theorem faceBitPins_eq :
    faceBitPins pinBit input.pinPairs = input.pins.map fun p => (p.1.val, pinBit p.2.val) := by
  simp [faceBitPins, PinnedFaceInput.pinPairs, List.map_map, Function.comp_def]

theorem spoke_lt (j : Fin (input.spokeCount pinBit)) :
    ((faceSpokes pinBit input.pinPairs)[j]).1 < input.graph.vertices := by
  have hmem : (faceSpokes pinBit input.pinPairs)[j] ∈ faceBitPins pinBit input.pinPairs :=
    (faceSpokes_sublist pinBit _).subset (List.getElem_mem _)
  rw [faceBitPins_eq] at hmem
  obtain ⟨p, -, hp⟩ := List.mem_map.mp hmem
  rw [← hp]
  exact p.1.isLt

/-- The pinned vertex of a spoke. -/
def spoke (j : Fin (input.spokeCount pinBit)) : Fin input.graph.vertices :=
  ⟨((faceSpokes pinBit input.pinPairs)[j]).1, input.spoke_lt pinBit j⟩

/-- The pinned bit of a spoke. -/
def spokeBit (j : Fin (input.spokeCount pinBit)) : Bool :=
  ((faceSpokes pinBit input.pinPairs)[j]).2

/-- The pins of the input as bits. -/
def pinBits (v : Fin input.graph.vertices) : Option Bool :=
  (pinOfList input.pins v).map fun x => pinBit x.val

theorem pinBits_eq (v : Fin input.graph.vertices) :
    input.pinBits pinBit v =
      ((faceBitPins pinBit input.pinPairs).find? fun p => decide (p.1 = v.val)).map Prod.snd := by
  unfold pinBits pinOfList
  rw [faceBitPins_eq, List.find?_map]
  have hc : ((fun p : ℕ × Bool => decide (p.1 = v.val)) ∘
      fun p : Fin input.graph.vertices × Fin q => (p.1.val, pinBit p.2.val)) =
        fun p => decide (p.1 = v) := by
    funext p
    simp [Fin.val_inj]
  rw [hc, Option.map_map, Option.map_map]
  rfl

/-- The first pins form a spoke family of the pins as bits. -/
def spokeFamily : SpokeFamily (input.pinBits pinBit) (Fin (input.spokeCount pinBit)) where
  spoke := input.spoke pinBit
  bit := input.spokeBit pinBit
  injective := by
    intro a b h
    have hv : ((faceSpokes pinBit input.pinPairs)[a]).1 =
        ((faceSpokes pinBit input.pinPairs)[b]).1 :=
      congrArg Fin.val h
    have hnd := faceSpokes_keys_nodup pinBit input.pinPairs
    rw [List.Nodup, List.pairwise_iff_getElem] at hnd
    by_contra hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact hnd a b (by simp) (by simp) hlt (by simpa using hv)
    · exact hnd b a (by simp) (by simp) hlt (by simpa using hv.symm)
  pinned := by
    intro j
    rw [pinBits_eq]
    have hfirst := faceSpokes_first pinBit input.pinPairs _
      (List.getElem_mem (l := faceSpokes pinBit input.pinPairs) j.isLt)
    show ((faceBitPins pinBit input.pinPairs).find?
      fun p => decide (p.1 = ((faceSpokes pinBit input.pinPairs)[j.val]).1)).map Prod.snd =
        some ((faceSpokes pinBit input.pinPairs)[j.val]).2
    rw [hfirst]
    rfl
  free := by
    intro v hv
    rw [pinBits_eq]
    cases h : (faceBitPins pinBit input.pinPairs).find? (fun p => decide (p.1 = v.val)) with
    | none => rfl
    | some p =>
      exfalso
      have hp := List.mem_of_find?_eq_some h
      have hkey : p.1 = v.val := by simpa using List.find?_some h
      obtain ⟨s, hs, hsk⟩ := faceSpokes_cover pinBit _ p hp
      obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hs
      apply hv ⟨j, hj⟩
      apply Fin.ext
      show ((faceSpokes pinBit input.pinPairs)[j]).1 = v.val
      rw [hjs, hsk, hkey]

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
