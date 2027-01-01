module

public import SymPlGH.Even.Direct.Even.EvenRouteEntrance
public import SymPlGH.Even.Direct.Route.RouteMoveTable
public import SymPlGH.Even.Direct.Route.RouteRayFamily

/-!
# Finite type provides a wire system with base vectors, at the matrix of the datum

At an even datum `D` with a framed cyclic presentation of finite raw type and a conjugation with the
roots of the copy scales, the route has its entrance (`exists_evenRouteEntrance`), and the replay
table of the route at its typing (`routeTable`, `routeTyping`) is a wire system with base vectors
whose Hadamard matrix is the block of `D` itself, read in the field of the letters of the route
(`exists_routeWireSystem`).

The structure `RouteWireSystem` bundles what the table provides:

* the colours: the Hadamard matrix of the table is the block of the datum under the embedding `ι` of
  the field of the datum into the field of the letters; it is a Hadamard matrix, and its order is
  nonzero in the field;
* the wires: the passages of the two strands through the old letters (the wires) are magic arrays
  with the mate law, and every word of old letters has the source cube;
* the readouts: the decoders of each shore have their own and their opposite squares and are apart
  from the other labels and from the decoders of the other shore;
* the base vectors: the vacua of each bank are natural for the passage of the opposite strand, each
  vacuum is listed at its current and the closure of the chart of each vacuum at the dual current;
* for each shore an island completion of the table, with its equality candidates in the bank;
* for each shore the family of the messages of the placed branches, a family for the ray table
  (finitely many rays).

Lemma 14.13 and Section 14.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **A wire system with base vectors at the replay table of the route** (Lemma 14.13). The fields
are the laws of the replay table of the
route at its typing that the even evaluation reads: the Hadamard matrix is the block of the datum
read in the letters; the passages of the strands through the old letters (the wires) are magic
arrays with the mate law; every old word has the source cube; the decoders of the two shores (the
readouts) have their own and opposite squares and are apart; the vacua of the banks (the base
vectors) pass the opposite strand and are typed at their currents, the closures of their charts at
the dual currents; each shore has an island completion with its candidates; and the messages of the
placed branches of each shore form a family for the ray table, with finitely many rays. -/
structure RouteWireSystem where
  /-- The Hadamard matrix of the table is the block of the datum read in the letters. -/
  block : ∀ a b : Fin q, (𝕋).H a b = (routeLetters X).ι (D.presentation.block a b)
  hadamard : (𝕋).H.IsHadamard
  q_nonzero : ((𝕋).q : (routeLetters X).K.K) ≠ 0
  /-- The passages of the two strands are magic arrays of `q` colours. -/
  magic : ∀ s, MagicBlocks (𝕋).old.dim (𝕋).oldLetters (𝕋).q ((𝕋).pass s)
  /-- The mates of the dual letters. -/
  mate : ∀ s, ∀ x : Letter, x.1 ∈ (𝕋).oldLetters → ∀ j i a b,
    (𝕋).pass s (x.1, !x.2) j i a b = (𝕋).pass s x i j b a
  /-- Every word of old letters has the source cube. -/
  oldWordCubes : (𝕋).OldWordCubes
  /-- The own root square of a decoder. -/
  ownSquare : ∀ s, ∀ l ∈ (𝕋).decoders s, ∀ Z : Word, (∀ a ∈ Z, a.1 ∈ (𝕋).oldLetters) →
    ∀ i j, i < (𝕋).q →
    j < (𝕋).q → ∀ z, Valid (𝕋).old.dim Z z →
      sumOver (𝕋).old.dim Z (fun z' => wordBlock (𝕋).q ((𝕋).pass s) Z i j z z' *
        (𝕋).old.coupon l [] (Z ++ [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)])
          (z' ++ [j]) []) =
      if i = j then (𝕋).old.coupon l [] (Z ++
        [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)])
        (z ++ [j]) [] else 0
  /-- The opposite square of a decoder of the shore `R`. -/
  oppositeSquareR : ∀ l ∈ (𝕋).decoders true, ∀ W : Word, (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) → ∀ y f c,
    y < (𝕋).q → f < (𝕋).q → c < (𝕋).q → ∀ w, Valid (𝕋).old.dim W w →
      ∑ x : Fin (𝕋).q, star (crossingEntry (𝕋).H y x.val f c) *
          (𝕋).old.coupon l [] (W ++ [((𝕋).L.strandR, false)]) (w ++ [x.val]) [] =
        sumOver (𝕋).old.dim W (fun w' => wordBlock (𝕋).q ((𝕋).pass false) W y c w w' *
          (𝕋).old.coupon l [] (W ++ [((𝕋).L.strandR, false)]) (w' ++ [f]) [])
  /-- The opposite square of a decoder of the shore `L`. -/
  oppositeSquareL : ∀ l ∈ (𝕋).decoders false, ∀ Z : Word, (∀ a ∈ Z, a.1 ∈ (𝕋).oldLetters) → ∀ y f c,
    y < (𝕋).q → f < (𝕋).q → c < (𝕋).q → ∀ z, Valid (𝕋).old.dim Z z →
      ∑ x : Fin (𝕋).q, crossingEntry (𝕋).H f c y x.val *
          (𝕋).old.coupon l [] (Z ++ [((𝕋).L.strandL, false)]) (z ++ [x.val]) [] =
        sumOver (𝕋).old.dim Z (fun z' => wordBlock (𝕋).q ((𝕋).pass true) Z y c z z' *
          (𝕋).old.coupon l [] (Z ++ [((𝕋).L.strandL, false)]) (z' ++ [f]) [])
  /-- A decoder is no old label, no physical label and no strip. -/
  decodersApart : ∀ s, ∀ l ∈ (𝕋).decoders s, l ∉ (𝕋).oldLabels ∧ l ≠ (𝕋).L.copy ∧
    l ≠ (𝕋).L.cornerP ∧
    l ≠ (𝕋).L.cornerQ ∧ l ≠ (𝕋).strip false ∧ l ≠ (𝕋).strip true
  /-- The decoders of the two shores are apart. -/
  decodersShores : ∀ l ∈ (𝕋).decoders true, l ∉ (𝕋).decoders false
  /-- The vacuum of a current of the bank of a shore is natural for the passage of the other strand.
      -/
  vacuumNatural : ∀ s, ∀ l ∈ (𝕋).vacua s, ∀ W : Word, (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) →
    IsNaturalState (𝕋).old.dim (𝕋).q ((𝕋).pass (!s)) W (fun y => (𝕋).old.coupon l [] W y [])
  /-- A vacuum is listed at its current. -/
  vacuaTyped : ∀ b, ∀ ω ∈ (𝕋).vacua b, (routeTyping X).listOne ω = false →
    (([] : Word), [((routeExtraction X).vacLetter ω, true)]) ∈ (routeTyping X).types ω
  /-- The island completion of each shore. -/
  islands : ∀ b, (𝕋).IslandCompletion (routeExtraction X) b
  /-- The equality candidate of every island exists in the bank. -/
  islandCandidates : ∀ b, (𝕋).IslandCandidates (routeExtraction X) b (islands b)
  /-- The closure of the chart of a vacuum is listed at the dual current. -/
  closuresTyped : ∀ b, ∀ ω ∈ (𝕋).vacua b,
    ([((routeExtraction X).vacLetter ω, true)], [((𝕋).L.strand b, true), ((𝕋).L.strand b, false)]) ∈
      (routeTyping X).types ((𝕋).islandLabel (.cl ((𝕋).L.strand b) 0 ((islands b).chartRaw ω)))
  /-- The messages of the placed branches of each shore are a family for the ray table. -/
  rayFamily : ∀ [DecidableEq (routeLetters X).K.K] (s : Bool),
    (𝕋).RayFamily s ((𝕋).placedGrams D.residuePalette (routeLetters X).ι (routeLetters X).fine
      (routeLetters X).embed (routeLetters X).current s)

/-- **The Hadamard matrix of the replay table of the route is the block of the datum read in the
    letters.** -/
theorem routeTable_H (a b : Fin q) : (𝕋).H a b = (routeLetters X).ι (D.presentation.block a b) := by
  show (routeLetters X).ι (D.presentation.block a b) ^ 1 = _
  exact pow_one _

/-- **The replay table of the route is a wire system with base vectors** at a cyclic presentation of
finite raw type of the datum. -/
def routeWireSystem {n : ℕ} (Cp : FramedCyclicPresentation D n) (raw : Cp.HasFiniteRawType) :
    RouteWireSystem X where
  block := routeTable_H X
  hadamard := (𝕋).hadamard
  q_nonzero := (𝕋).q_nonzero
  magic := (𝕋).magic
  mate := (𝕋).mate
  oldWordCubes := routeOldWordCubes X
  ownSquare := (𝕋).ownSquare
  oppositeSquareR := (𝕋).oppositeSquareR
  oppositeSquareL := (𝕋).oppositeSquareL
  decodersApart := (𝕋).decodersApart
  decodersShores := routeDecoders_apart X
  vacuumNatural := (𝕋).vacuumNatural
  vacuaTyped := routeVacua_typed X
  islands := routeIslands X
  islandCandidates := routeIslandCandidates X
  closuresTyped := routeClosures_typed X
  rayFamily := fun s => routeTable_rayFamily X Cp raw (routeTyping X) s

end Route

/-- **Finite type provides a wire system with base vectors at the matrix of the datum** (14.15,
route form). For an even datum `D` with a framed cyclic presentation `Cy` of finite raw type and a
conjugation with the roots of the copy scales, the route has an entrance `E`, and the replay table
of the route at its typing is a wire system with base vectors (`RouteWireSystem`) whose Hadamard
matrix is the block of `D` read in the field of the letters. -/
theorem exists_routeWireSystem {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {n : ℕ} (Cy : FramedCyclicPresentation D n)
    (even : FramedCyclicPresentation.IsEvenDatum D n) (raw : Cy.HasFiniteRawType)
    (roots : D.ConjugationRoots) :
    ∃ E : EvenRouteEntrance D Cy, letI := E.nonempty; Nonempty (RouteWireSystem E.X) := by
  obtain ⟨-, ⟨E⟩⟩ := exists_evenRouteEntrance Cy even raw roots
  let _ : Nonempty (Fin q) := E.nonempty
  exact ⟨E, ⟨routeWireSystem E.X Cy raw⟩⟩

end SymPlGH.Paper.WireSystemRoute
