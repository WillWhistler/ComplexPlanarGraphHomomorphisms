module

public import SymPlGH.Paper.Witnesses.FaceSurgeryStarFaces
public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge

/-!
# The apex of the pinned vertices of one face

For a connected multigraph with a genus-zero rotation system, any family of
distinct vertices each having a corner on one face can be joined to one new
vertex, the apex, keeping the graph planar: sort the chosen corners along the
walk around the face and draw the spokes in that order (Section 48, pins on one face). For a pinned
plane input this gives the planar graph code of the input
plus an apex joined once to every pinned vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open Equiv

section Generic

variable {V E : Type} [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E]
variable {G : PlanarHom.MultiGraph V E}

omit [DecidableEq V] [Fintype V] in
theorem exists_walk_pos (R : RotationRows G) (b₀ a : Dart E) (h : R.faceOf a = R.faceOf b₀) :
    ∃ n, n < Star.period R b₀ ∧ Star.walk R b₀ n = a := by
  have hs : R.facePerm.SameCycle b₀ a := (Quotient.exact h).symm
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  exact ⟨n % Star.period R b₀, Nat.mod_lt _ (Star.period_pos R b₀), by rw [Star.walk_mod]; exact hn⟩

/-- Relabelling the spokes. -/
def starGraphRelabel {ι κ : Type} (spoke : ι → V) (σ : κ ≃ ι) :
    IncidenceEquiv (starGraph G (spoke ∘ σ)) (starGraph G spoke) where
  vertex := Equiv.refl _
  edge := Equiv.sumCongr (Equiv.refl E) σ
  src_eq := by rintro (e | j) <;> rfl
  dst_eq := by rintro (e | j) <;> rfl

/-- **The apex of one face.** Let `G` be a connected multigraph with a genus-zero
rotation system `R`, and let `spoke` be an injective family of vertices, each
the tail of a dart on the face of `b₀`. Then `G` plus one new vertex joined by
one edge to each `spoke i` is planar (Section 48, pins on one face). -/
theorem starGraph_planar {ι : Type} [Fintype ι] (R : RotationRows G)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler : Fintype.card V + count R.facePerm = Fintype.card E + 2)
    (b₀ : Dart E) (spoke : ι → V) (hinj : Function.Injective spoke)
    (hface : ∀ i, ∃ a : Dart E, (G.dartPair a).1 = spoke i ∧ R.faceOf a = R.faceOf b₀) :
    (starGraph G spoke).Planar := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- a subgraph of the star with one spoke
    have one : (starGraph G (Star.tail (G := G)
        (fun _ : Fin 1 => Star.walk R b₀ ((fun _ => 0) 0)))).Planar :=
      starGraph_planar_of_walk R connected euler b₀ Nat.one_pos (fun _ => 0)
        (fun a b h => absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl _))
        (fun _ => Star.period_pos R b₀) (fun a b _ => Subsingleton.elim a b)
    let emb : IncidenceEmbedding (starGraph G spoke)
        (starGraph G (Star.tail (G := G) (fun _ : Fin 1 => Star.walk R b₀ ((fun _ => 0) 0)))) :=
      { vertex := Function.Embedding.refl _
        edge := ⟨Sum.elim Sum.inl (fun i => isEmptyElim i), by
          rintro (e | i) (f | j) h
          · simpa using h
          · exact isEmptyElim j
          · exact isEmptyElim i
          · exact isEmptyElim i⟩
        src_eq := by rintro (e | i) <;> first | rfl | exact isEmptyElim i
        dst_eq := by rintro (e | i) <;> first | rfl | exact isEmptyElim i }
    exact emb.planar one
  · let corner : ι → Dart E := fun i => (hface i).choose
    have hcorner : ∀ i, (G.dartPair (corner i)).1 = spoke i ∧ R.faceOf (corner i) = R.faceOf b₀ :=
      fun i => (hface i).choose_spec
    let pos : ι → ℕ := fun i => (exists_walk_pos R b₀ (corner i) (hcorner i).2).choose
    have hpos : ∀ i, pos i < Star.period R b₀ ∧ Star.walk R b₀ (pos i) = corner i :=
      fun i => (exists_walk_pos R b₀ (corner i) (hcorner i).2).choose_spec
    have posInj : Function.Injective pos := by
      intro i j h
      apply hinj
      rw [← (hcorner i).1, ← (hcorner j).1, ← (hpos i).2, ← (hpos j).2, h]
    let P : Finset ℕ := Finset.univ.image pos
    have hP : P.card = Fintype.card ι := Finset.card_image_of_injective _ posInj
    let e := P.orderIsoOfFin hP
    let m : Fin (Fintype.card ι) → ℕ := fun j => (e j : ℕ)
    have hm : StrictMono m := fun a b h => e.strictMono h
    let pe : ι ≃ P := Equiv.ofBijective (fun i =>
        ⟨pos i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      ⟨fun i j h => posInj (congrArg Subtype.val h), by
        rintro ⟨x, hx⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, rfl⟩⟩
    let σ : Fin (Fintype.card ι) ≃ ι := e.toEquiv.trans pe.symm
    have hσ : ∀ j, pos (σ j) = m j := by
      intro j
      have : pe (σ j) = e j := by simp [σ]
      exact congrArg Subtype.val this
    have hlt : ∀ j, m j < Star.period R b₀ := fun j => by rw [← hσ]; exact (hpos _).1
    have htail : Star.tail (G := G) (fun j => Star.walk R b₀ (m j)) = spoke ∘ σ := by
      funext j
      show (G.dartPair (Star.walk R b₀ (m j))).1 = spoke (σ j)
      rw [← hσ, (hpos _).2, (hcorner _).1]
    have hd : Function.Injective (Star.tail (G := G) (fun j => Star.walk R b₀ (m j))) := by
      rw [htail]; exact hinj.comp σ.injective
    have hk : 0 < Fintype.card ι := Fintype.card_pos
    have plane := starGraph_planar_of_walk R connected euler b₀ hk m hm hlt hd
    rw [htail] at plane
    exact (starGraphRelabel spoke σ).planar_iff.mp plane

end Generic

/-! ### Pinned plane inputs -/

open PlanarCounting.Statement

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q)

/-- The pinned vertices, each listed once. -/
def pinnedVertices : List (Fin input.graph.vertices) := (input.pins.map Prod.fst).dedup

theorem pinnedVertices_nodup : input.pinnedVertices.Nodup := List.nodup_dedup _

theorem mem_pinnedVertices (v : Fin input.graph.vertices) :
    v ∈ input.pinnedVertices ↔ ∃ c, (v, c) ∈ input.pins := by
  simp [pinnedVertices]

/-- **The input plus an apex**: a new last vertex joined by one edge to each
pinned vertex, the new edges listed after the old ones in the order of
`pinnedVertices`. -/
def starCode : GraphCode where
  vertices := input.graph.vertices + 1
  edges := input.graph.edges ++
    input.pinnedVertices.map (fun v : Fin input.graph.vertices => (input.graph.vertices, v.val))

theorem starCode_valid : input.starCode.Valid := by
  intro e
  have hm : input.starCode.edges.get e ∈ input.starCode.edges := List.get_mem _ _
  change (input.starCode.edges.get e).1 < input.graph.vertices + 1 ∧
    (input.starCode.edges.get e).2 < input.graph.vertices + 1
  generalize input.starCode.edges.get e = p at hm ⊢
  simp only [starCode, List.mem_append, List.mem_map] at hm
  rcases hm with hm | ⟨v, -, rfl⟩
  · obtain ⟨i, hi⟩ := List.get_of_mem hm
    have := input.valid i
    rw [hi] at this
    omega
  · exact ⟨Nat.lt_succ_self _, by have := v.isLt; dsimp only; omega⟩

theorem starCode_length :
    input.graph.edges.length + input.pinnedVertices.length = input.starCode.edges.length := by
  simp [starCode]

/-- The vertices of the apex code: the old vertices and a new last vertex. -/
def starVertexEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun x := x.elim (Fin.last n) Fin.castSucc
  invFun i := if h : (i : ℕ) < n then some ⟨i, h⟩ else none
  left_inv := by
    rintro (_ | v)
    · simp [Option.elim]
    · simp [Option.elim, v.isLt]
  right_inv := by
    intro i
    have := i.isLt
    by_cases h : (i : ℕ) < n
    · simp only [dite_eq_left h, Option.elim]
      exact Fin.ext rfl
    · simp only [dite_eq_right h, Option.elim]
      exact Fin.ext (by simp; omega)

theorem starVertexEquiv_some (n : ℕ) (v : Fin n) : (starVertexEquiv n (some v) : ℕ) = v := rfl

theorem starVertexEquiv_none (n : ℕ) : (starVertexEquiv n none : ℕ) = n := rfl

theorem starCode_get_inl (e : Fin input.graph.edges.length)
    (h : (e : ℕ) < input.starCode.edges.length) :
    input.starCode.edges[(e : ℕ)]'h = input.graph.edges[(e : ℕ)] :=
  List.getElem_append_left e.isLt

theorem starCode_get_inr (j : Fin input.pinnedVertices.length)
    (h : input.graph.edges.length + (j : ℕ) < input.starCode.edges.length) :
    input.starCode.edges[input.graph.edges.length + (j : ℕ)]'h =
      (input.graph.vertices, (input.pinnedVertices[(j : ℕ)]).val) := by
  simp only [starCode]
  rw [List.getElem_append_right (by omega)]
  simp

/-- The graph of the apex code is the star of the pinned vertices. -/
def starCodeEquiv :
    IncidenceEquiv (starGraph (codeGraph input.graph input.valid) input.pinnedVertices.get)
      (codeGraph input.starCode input.starCode_valid) where
  vertex := starVertexEquiv input.graph.vertices
  edge := (finSumFinEquiv.trans (finCongr (starCode_length input)))
  src_eq := by
    rintro (e | j) <;> apply Fin.ext
    · change (input.starCode.edges[(e : ℕ)]'(by have := e.isLt; simp [starCode]; omega)).1 =
        (input.graph.edges[(e : ℕ)]).1
      rw [starCode_get_inl]
    · change (input.starCode.edges[input.graph.edges.length + (j : ℕ)]'(by
          have := j.isLt; simp [starCode])).1 = input.graph.vertices
      rw [starCode_get_inr]
  dst_eq := by
    rintro (e | j) <;> apply Fin.ext
    · change (input.starCode.edges[(e : ℕ)]'(by have := e.isLt; simp [starCode]; omega)).2 =
        (input.graph.edges[(e : ℕ)]).2
      rw [starCode_get_inl]
    · change (input.starCode.edges[input.graph.edges.length + (j : ℕ)]'(by
          have := j.isLt; simp [starCode])).2 = (input.pinnedVertices[(j : ℕ)]).val
      rw [starCode_get_inr]

/-- **The pinned vertices of one face take an apex** (Section 48, pins on one face).
For a pinned plane input, the graph plus a new vertex joined by one edge to each
pinned vertex is planar. -/
theorem starCode_planar : (codeGraph input.starCode input.starCode_valid).Planar := by
  apply input.starCodeEquiv.planar_iff.mp
  have euler := input.genusZero input.edges_pos
  apply starGraph_planar input.rotation input.connected (by
      rw [Fintype.card_fin, Fintype.card_fin]
      change _ + Nat.card _ = _
      rw [Nat.card_eq_fintype_card]
      exact euler)
    input.face input.pinnedVertices.get
    (List.nodup_iff_injective_get.mp input.pinnedVertices_nodup)
  intro j
  obtain ⟨c, hc⟩ := (input.mem_pinnedVertices _).mp (List.get_mem _ _)
  exact input.cofacial _ hc input.edges_pos

/-- The apex code as a plane graph of the public statement. -/
theorem starCode_isPlane : (input.starCode.toGraph input.starCode_valid).IsPlane :=
  fromPlanarHomGraph_isPlane input.starCode_planar

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
