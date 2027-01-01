module

public import SymPlGH.Decision.ReplicaDatum.MixedCyclic

/-!
# The value of a gadget of the replica is the power of its value (Section 42.1)

The gadgets of the replica are the gadgets of `𝒲` with every weight `f` of a list replaced by `pw(f)`, and the value
of a gadget of the replica is the power `pw` of its value for `𝒲` (Section 42.1, the proof of Lemma 41.4(a)).

For a mixed replica `D` of a datum `D₀` at the digit exponents `λ` (`MixedReplicaOver`), every gadget `H` of `D` has
the *origin* `rep.origin H`: the same plane graph and the same ordered terminals, every weight of a list replaced by the
weight of `D₀` whose power it is.

* `MixedReplicaOver.origin_graph`, `origin_ports`, `origin_portDegree`: the origin has the graph, the terminals and
  the degrees of the terminals of `H`; `origin_unmarkedTerminals`: a terminal that carries no weight in `H` carries
  none in the origin.
* `MixedReplicaOver.originTable`: the value of the origin at two terminals, read in `ℚ(ζ_N)`.
* `MixedReplicaOver.twoPort_origin`: the value of `H` at two left colours `x, y` of the replica, read in `ℂ`, is the
  mixed replica `pw(f)` of the value `f` of the origin, at the digits of `x` and `y`.
* `FramedCyclicPresentation.twoPort_rootReplica`: the same for the replica at roots, the frame of the certificates
  of the even case (digit maps `rootDigits`, read by `rootDigits_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators

namespace MixedReplicaOver

variable {q₀ d : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {P₀ : Presentation (q₀ ^ d) (q₀ ^ d)}
  {R₀ : ResiduePalette P₀} {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀}
  {lam : Fin d → ℕ} (rep : MixedReplicaOver D₀ D lam rfl)

/-- **The origin of a gadget of the replica**: the same plane graph and ordered terminals, every weight of a list
replaced by the weight of `D₀` whose power it is. -/
def origin {n : ℕ} {word : Fin n → Bool} (H : ResidueBoundaryGadget D.residuePalette word) :
    ResidueBoundaryGadget D₀.residuePalette word :=
  originGadget rep.σL rep.σR rep.orderL rep.orderR rep.gradeL rep.gradeR H

variable {n : ℕ} {word : Fin n → Bool} (H : ResidueBoundaryGadget D.residuePalette word)

/-- The origin has the plane graph of the gadget. -/
theorem origin_graph : (rep.origin H).input.graph = H.input.graph := rfl

/-- The origin has the ordered terminals of the gadget. -/
theorem origin_ports : (rep.origin H).ports = H.ports := rfl

/-- The terminals of the origin have the degrees of the terminals of the gadget. -/
theorem origin_portDegree (i : Fin n) :
    boundaryVertexDegree (rep.origin H).input.graph.val ((rep.origin H).ports i) =
      boundaryVertexDegree H.input.graph.val (H.ports i) := rfl

/-- A terminal without weights in the gadget has none in the origin. -/
theorem origin_unmarkedTerminals (hH : H.UnmarkedTerminals) : (rep.origin H).UnmarkedTerminals :=
  originGadget_unmarked rep.σL rep.σR rep.orderL rep.orderR rep.gradeL rep.gradeR hH

variable {N : ℕ}

/-- **The value of the origin at two terminals**, read in `ℚ(ζ_N)`. -/
def originTable (hP : RootsAt D₀.presentation N) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) : Fin q₀ × Fin q₀ → cycField N :=
  fun p => fieldTensor D₀.presentation.field.complexEmbedding hP (rep.origin H) ![.inl p.1, .inl p.2]

theorem coe_originTable (hP : RootsAt D₀.presentation N) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) (a b : Fin q₀) :
    (rep.originTable hP H (a, b) : ℂ) =
      D₀.presentation.field.complexEmbedding ((rep.origin H).tensor ![.inl a, .inl b]) := rfl

/-- **The value of a gadget of the replica is the power of the value of its origin** (Section 42.1): at two left
colours `x, y` of the replica, the value read in `ℂ` is the mixed replica `pw(f)` of the value `f` of the origin, at
the digits of `x` and `y`. -/
theorem twoPort_origin (hP : RootsAt D₀.presentation N) (hcop : ∀ i, (lam i).Coprime N)
    (hpos : ∀ i, 0 < lam i) (hd : 0 < d) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) (x y : Fin (q₀ ^ d)) :
    D.presentation.field.complexEmbedding (H.tensor ![.inl x, .inl y]) =
      mixedReplica N lam (rep.originTable hP H) (fun i => (digits q₀ d x i, digits q₀ d y i)) := by
  rw [tensor_originGadgetBy rep.ψ D₀.presentation.field.complexEmbedding D.presentation.field.complexEmbedding hP
    lam rep.read hcop hpos hd rep.block rep.σL rep.σR rep.fieldL rep.fieldR rep.orderL rep.orderR rep.gradeL
    rep.gradeR H, mixedReplica_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  funext j
  fin_cases j <;> rfl

/-- The same at the digit tuples of the colours. -/
theorem twoPort_origin_tuples (hP : RootsAt D₀.presentation N) (hcop : ∀ i, (lam i).Coprime N)
    (hpos : ∀ i, 0 < lam i) (hd : 0 < d) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) (X Y : Fin d → Fin q₀) :
    D.presentation.field.complexEmbedding
        (H.tensor ![.inl (finFunctionFinEquiv X), .inl (finFunctionFinEquiv Y)]) =
      mixedReplica N lam (rep.originTable hP H) (fun i => (X i, Y i)) := by
  rw [rep.twoPort_origin hP hcop hpos hd H]
  congr 1
  funext i
  simp [digits]

end MixedReplicaOver

end SymPlGH.Decision.ReplicaDatum

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}

/-- **The replica at roots as a mixed replica** of the datum: the digit maps `rootDigits`, read as the powers of the
complex reading (`rootDigits_read`), on the frame `D.replicaBy (rootDigits λ)` (`replicaBy_presentation_block_apply`). -/
def rootReplicaOver (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ) (hpos : ∀ i, lam i ≠ 0) :
    MixedReplicaOver D (D.replicaBy (C.rootDigits lam hpos)) lam rfl :=
  mixedReplicaOver D (C.rootDigits lam hpos) lam (C.rootDigits_read lam hpos)

/-- **The value of a gadget of the replica at roots is the power of the value of its origin** (Section 42.1): for
digit exponents prime to the tag period `N`, the value at two left colours `x, y` of the replica, read in `ℂ`, is
`pw(f)` at the digits of `x` and `y`, for the value `f` in `ℚ(ζ_N)` of the origin, a gadget of `D` with the same graph
and terminals. -/
theorem twoPort_rootReplica (C : FramedCyclicPresentation D period) {d : ℕ} (hd : 0 < d) (lam : Fin d → ℕ)
    (hcop : ∀ i, (lam i).Coprime C.tagPeriod) (hpos : ∀ i, lam i ≠ 0) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget (D.replicaBy (C.rootDigits lam hpos)).residuePalette word) (x y : Fin (q ^ d)) :
    (C.rootField d).complexEmbedding (H.tensor ![.inl x, .inl y]) =
      mixedReplica C.tagPeriod lam ((C.rootReplicaOver lam hpos).originTable C.rootsAt H)
        (fun i => (digits q d x i, digits q d y i)) :=
  (C.rootReplicaOver lam hpos).twoPort_origin C.rootsAt hcop (fun i => Nat.pos_of_ne_zero (hpos i)) hd H x y

end SymPlGH.TwoSorted.FramedCyclicPresentation
