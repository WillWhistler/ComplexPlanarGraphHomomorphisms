module

public import SymPlGH.Paper.PrintedForms.LeftRightPathsPrinted
public import PlanarHom.RotationFaceCycleDuality
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge

/-!
# Lemma 50.9 in full: the left-right paths of every plane drawing

A plane drawing of a connected multigraph `G` is, combinatorially, a rotation system `R` of `G`
(a cyclic order of the edge ends at each vertex) whose faces satisfy Euler's formula
`V + F = E + 2`. Its corners are named by darts, and its left-right paths are the classes of
corners under opposition: the strands `MedialStrand R` of the medial graph of `R`, with the two
branches `firstBranch R e` and `secondBranch R e` through the middle of each edge `e`.

* `facePotential_of_euler`: on such a rotation system every mod-two cycle has a face potential
  (every closed walk is, modulo `2`, a sum of boundary walks of faces).
* `strandDescriptionOfRotation`: hence the left-right paths of `R` describe the harmonic vectors.
* `leftRightPaths_of_branches`: the four properties (i)–(iv) for every pair of branch maps
  describing the harmonic vectors.
* `leftRightPaths_printed_full`: Lemma 50.9 for the left-right paths of every plane drawing of
  every connected multigraph, together with the failure of (iv) at `k = 0` on the graph with
  one edge, for each of its rotation systems, of which there is one satisfying Euler's formula.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper.OrderEight Finset
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Paper.RealHadamard (FacePotential)

section Rotation

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
/-- A vector is harmonic exactly when its cut meets every vertex evenly. -/
theorem isHarmonic_iff_cut_cycle (G : MultiGraph V E) (y : V → ZMod 2) :
    IsHarmonic G y ↔
      ((toPlanarHomGraph G).coboundaryMatrix (ZMod 2)).transpose.mulVec (fun e => y ((toPlanarHomGraph G).src e) + y ((toPlanarHomGraph G).dst e)) = 0 := by
  have h : ((toPlanarHomGraph G).coboundaryMatrix (ZMod 2)).transpose.mulVec (fun e => y ((toPlanarHomGraph G).src e) + y ((toPlanarHomGraph G).dst e)) =
      laplacian G y := by
    funext v
    rw [coboundary_transpose_mulVec_apply]
    rfl
  rw [h]
  rfl

omit [DecidableEq V] in
/-- **Cycles are sums of faces on the sphere.** On a rotation system of a connected multigraph
satisfying Euler's formula `V + F = E + 2`, every mod-two cycle has a face potential. -/
theorem facePotential_of_euler (G : MultiGraph V E) (R : RotationRows (toPlanarHomGraph G))
    (hconn : ∀ u v, (toPlanarHomGraph G).componentSetoid Finset.univ u v)
    (heuler : Fintype.card V + Fintype.card R.Face = Fintype.card E + 2)
    (x : E → ZMod 2) (hx : ((toPlanarHomGraph G).coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0) :
    Nonempty (FacePotential R x) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨{ pot := fun _ => 0, face := fun _ => rfl, cross := fun e => isEmptyElim e }⟩
  · obtain ⟨e⟩ := hE
    obtain ⟨f, -, hf⟩ := R.exists_face_potential (e, true) hconn heuler x hx
    exact ⟨{ pot := fun a => f (R.faceOf a)
             face := fun a => by simp only [RotationRows.faceOf_facePerm]
             cross := hf }⟩

/-- **The left-right paths of a plane drawing.** For a rotation system of a connected
multigraph satisfying Euler's formula, the strands of its medial graph, with the two branches
through the middle of each edge, describe the harmonic vectors. -/
noncomputable def strandDescriptionOfRotation (G : MultiGraph V E) (R : RotationRows (toPlanarHomGraph G))
    (hconn : ∀ u v, (toPlanarHomGraph G).componentSetoid Finset.univ u v)
    (heuler : Fintype.card V + Fintype.card R.Face = Fintype.card E + 2) :
    StrandDescription G where
  Strand := MedialStrand R
  first := firstBranch R
  second := secondBranch R
  harmonic_iff y := (isHarmonic_iff_cut_cycle G y).trans
    (cycle_iff_exists_strandCut R (facePotential_of_euler G R hconn heuler) y)
  exists_cut T := exists_cut_eq_strandCut R (facePotential_of_euler G R hconn heuler) T

end Rotation

section Description

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The four properties (i)–(iv) of Lemma 50.9 for every assignment of two branches to the edges
that describes the harmonic vectors. -/
theorem leftRightPaths_of_branches {G : MultiGraph V E} {S : Type} [Fintype S] [DecidableEq S]
    (b₁ b₂ : E → S)
    (harm : ∀ y : V → ZMod 2, IsHarmonic G y ↔
      ∃ T : S → ZMod 2, ∀ e, cutVec G y e = T (b₁ e) + T (b₂ e))
    (cut : ∀ T : S → ZMod 2, ∃ y : V → ZMod 2, ∀ e, cutVec G y e = T (b₁ e) + T (b₂ e)) :
    (∀ Ps : Finset S, ∃ y : V → ZMod 2, IsHarmonic G y ∧
      ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut b₁ b₂ Ps) ∧
    (∀ y : V → ZMod 2, IsHarmonic G y → ∃ Ps : Finset S,
      ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut b₁ b₂ Ps) ∧
    (∀ P P' : S, P ≠ P' → Even (crossingNumber b₁ b₂ P P')) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ Ps : Fin k → Finset S,
      (univ.filter fun e => ∀ j, e ∈ branchCut b₁ b₂ (Ps j)).card =
        ∑ z ∈ (univ : Finset (Sym2 S)).filter (fun z => ¬ z.IsDiag),
          commonEdgeTermSym2 b₁ b₂ Ps z) := by
  let X : StrandDescription G :=
    { Strand := S, first := b₁, second := b₂, harmonic_iff := harm, exists_cut := cut }
  refine ⟨fun Ps => ?_, fun y hy => ?_, fun P P' h => ?_,
    fun k hk Ps => card_branchCut_all_fin hk b₁ b₂ Ps⟩
  · let T : S → ZMod 2 := fun s => if s ∈ Ps then 1 else 0
    have hT : ∀ s, T s = 1 ↔ s ∈ Ps := by
      intro s
      by_cases hs : s ∈ Ps
      · simp [T, hs]
      · simp only [T, hs, ite_false, iff_false]; decide
    obtain ⟨y, hy, hcut⟩ := X.exists_harmonic T
    refine ⟨y, hy, fun e => ?_⟩
    rw [hcut, indicator_add_eq_one_iff T Ps hT]
    simp [branchCut, X]
  · obtain ⟨T, hT⟩ := (harm y).mp hy
    refine ⟨univ.filter fun s => T s = 1, fun e => ?_⟩
    rw [hT, indicator_add_eq_one_iff T (univ.filter fun s => T s = 1) (fun s => by simp)]
    simp [branchCut]
  · have h := X.crossing_even P P' h
    unfold crossingNumber
    convert h

end Description

/-! ### The graph with one edge -/

open Classical in
/-- If the two branches of the one edge are one path, the identity (iv) fails for `k = 0`. -/
theorem kZero_fails_of_eq {S : Type} [Fintype S] (b₁ b₂ : Unit → S) (hb : b₁ () = b₂ ())
    (Ps : Fin 0 → Finset S) :
    (univ.filter fun e => ∀ j, e ∈ branchCut b₁ b₂ (Ps j)).card ≠
      ∑ z ∈ (univ : Finset (Sym2 S)).filter (fun z => ¬ z.IsDiag), commonEdgeTermSym2 b₁ b₂ Ps z := by
  have hlhs : (univ.filter fun e => ∀ j, e ∈ branchCut b₁ b₂ (Ps j)).card = 1 := by
    simp
  have hrhs : ∑ z ∈ (univ : Finset (Sym2 S)).filter (fun z => ¬ z.IsDiag),
      commonEdgeTermSym2 b₁ b₂ Ps z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    induction z using Sym2.ind with
    | _ P P' =>
    simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at hz
    have hpn : ∀ Q Q' : S, Q ≠ Q' → pairNumber b₁ b₂ (Q, Q') = 0 := by
      intro Q Q' hQ
      unfold pairNumber
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h
      rw [Prod.mk.injEq] at h
      apply hQ
      rw [← h.1, ← h.2]
      exact hb
    simp only [commonEdgeTermSym2, Sym2.lift_mk, commonEdgeTerm, crossingNumber,
      hpn P P' hz, hpn P' P (Ne.symm hz), add_zero, zero_mul]
  rw [hlhs, hrhs]
  exact one_ne_zero

/-- In every rotation system of the graph with one edge, the two branches of the edge are one
left-right path: each vertex has one edge end, so the rotation fixes every dart. -/
theorem firstBranch_eq_secondBranch_oneEdge (R : RotationRows (toPlanarHomGraph oneEdgeGraph)) :
    firstBranch R () = secondBranch R () := by
  have hhost := R.prev_host ((), true)
  set b := (R.row ((toPlanarHomGraph oneEdgeGraph).dartPair ((), true)).1).formPerm.symm ((), true) with hb
  have hb' : b = ((), true) := by
    obtain ⟨u, t⟩ := b
    cases t
    · exfalso
      simp [PlanarHom.MultiGraph.dartPair, toPlanarHomGraph, oneEdgeGraph] at hhost
    · rfl
  have hrot : R.rotation.symm ((), true) = ((), true) := hb'
  simp only [secondBranch, hrot]
  rfl

/-- The rotation system of the graph with one edge: one edge end at each vertex. -/
def oneEdgeRows : RotationRows (toPlanarHomGraph oneEdgeGraph) where
  row v := if v = 0 then [((), true)] else [((), false)]
  nodup v := by split_ifs <;> simp
  mem := by
    intro v a
    obtain ⟨u, t⟩ := a
    fin_cases v <;> cases t <;>
      simp [PlanarHom.MultiGraph.dartPair, toPlanarHomGraph, oneEdgeGraph]

theorem oneEdgeRows_euler :
    Fintype.card (Fin 2) + Fintype.card oneEdgeRows.Face = Fintype.card Unit + 2 := by
  have hrot : ∀ a, oneEdgeRows.rotation a = a := by
    intro a
    rw [RotationRows.rotation_apply]
    obtain ⟨u, t⟩ := a
    cases t <;> simp [oneEdgeRows, PlanarHom.MultiGraph.dartPair, toPlanarHomGraph, oneEdgeGraph]
  have hface : oneEdgeRows.faceOf ((), false) = oneEdgeRows.faceOf ((), true) := by
    have h := oneEdgeRows.faceOf_facePerm ((), true)
    have hp : oneEdgeRows.facePerm ((), true) = ((), false) := by
      simp only [RotationRows.facePerm, Equiv.trans_apply, hrot]
      rfl
    rw [hp] at h
    exact h
  have hcard : Fintype.card oneEdgeRows.Face = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨oneEdgeRows.faceOf ((), true), fun F => ?_⟩
    induction F using Quotient.inductionOn with
    | h a =>
      obtain ⟨u, t⟩ := a
      cases t
      · exact hface
      · rfl
  rw [hcard]
  rfl

open Classical in
/-- **Lemma 50.9 (left-right paths), for every plane drawing.** Let `G` be a connected
multigraph (loops allowed, possibly without edges) and `R` a rotation system of `G` with
`V + F = E + 2`, a plane drawing of `G`; its left-right paths are the strands `MedialStrand R`,
with the branches `firstBranch R e`, `secondBranch R e` through each edge. Then (i) for every set
`𝒫` of paths there is a harmonic vector `y` whose cut is `X_𝒫`; (ii) the cut of every harmonic
vector is `X_𝒫` for some `𝒫`; (iii) for distinct paths `P`, `P'` the number `cr(P, P')` is even;
(iv) for every `k ≥ 1` and all sets `𝒫₁, …, 𝒫_k` of paths,
`|X_{𝒫₁} ∩ ⋯ ∩ X_{𝒫_k}| = ∑_{{P,P'}} cr(P,P') ∏_j [exactly one of P, P' is in 𝒫_j]`, the sum
over the unordered pairs of distinct paths. For `k = 0`, with the intersection of no sets read as
the set of all edges, the identity fails on the graph with two vertices and one edge, in every
rotation system of it, and it has one satisfying Euler's formula. -/
theorem leftRightPaths_printed_full :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : MultiGraph V E), (∀ u v, (toPlanarHomGraph G).componentSetoid Finset.univ u v) →
      ∀ R : RotationRows (toPlanarHomGraph G), Fintype.card V + Fintype.card R.Face = Fintype.card E + 2 →
      (∀ Ps : Finset (MedialStrand R), ∃ y : V → ZMod 2, IsHarmonic G y ∧
        ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut (firstBranch R) (secondBranch R) Ps) ∧
      (∀ y : V → ZMod 2, IsHarmonic G y → ∃ Ps : Finset (MedialStrand R),
        ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut (firstBranch R) (secondBranch R) Ps) ∧
      (∀ P P' : MedialStrand R, P ≠ P' →
        Even (crossingNumber (firstBranch R) (secondBranch R) P P')) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ Ps : Fin k → Finset (MedialStrand R),
        (univ.filter fun e => ∀ j, e ∈ branchCut (firstBranch R) (secondBranch R) (Ps j)).card =
          ∑ z ∈ (univ : Finset (Sym2 (MedialStrand R))).filter (fun z => ¬ z.IsDiag),
            commonEdgeTermSym2 (firstBranch R) (secondBranch R) Ps z)) ∧
    (∀ R : RotationRows (toPlanarHomGraph oneEdgeGraph), ∀ Ps : Fin 0 → Finset (MedialStrand R),
      (univ.filter fun e => ∀ j, e ∈ branchCut (firstBranch R) (secondBranch R) (Ps j)).card ≠
        ∑ z ∈ (univ : Finset (Sym2 (MedialStrand R))).filter (fun z => ¬ z.IsDiag),
          commonEdgeTermSym2 (firstBranch R) (secondBranch R) Ps z) ∧
    ∃ R : RotationRows (toPlanarHomGraph oneEdgeGraph),
      Fintype.card (Fin 2) + Fintype.card R.Face = Fintype.card Unit + 2 := by
  refine ⟨fun G hconn R heuler => ?_, fun R Ps => ?_, oneEdgeRows, oneEdgeRows_euler⟩
  · let X := strandDescriptionOfRotation G R hconn heuler
    exact leftRightPaths_of_branches (firstBranch R) (secondBranch R) X.harmonic_iff X.exists_cut
  · convert kZero_fails_of_eq _ _ (firstBranch_eq_secondBranch_oneEdge R) Ps

/-- **Lemma 50.9 (left–right paths).** The printed statement: `leftRightPaths_printed_full`. -/
alias leftRightPaths_printed := leftRightPaths_printed_full

end SymPlGH.Paper.PrintedForms
