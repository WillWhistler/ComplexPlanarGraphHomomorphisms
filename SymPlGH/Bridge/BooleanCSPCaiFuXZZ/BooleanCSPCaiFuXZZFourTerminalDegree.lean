module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalOrientation
public import PlanarHom.RankOne

/-!
# Incidence degrees in XZZ four-terminal series graphs

The paper's device is joined at two vertices per step. These lemmas
record literal incidence degrees, counting a loop twice. In particular,
the seam degree is the sum of the two joined terminal degrees. Concrete
cubic preservation can then be read from the device's four terminal
degree laws.
-/

@[expose] public section

namespace SymPlGH.Bridge

noncomputable section

open PlanarHom
open PlanarHom.MultiGraph

local instance (priority := 10000) xzzClassicalDecidableEq
    (α : Type*) : DecidableEq α := Classical.decEq α

private theorem xzzGraphDegree_eq_sum {W E : Type*}
    [Fintype E] (graph : MultiGraph W E) (vertex : W) :
    graph.degree vertex =
      ∑ edge : E,
        ((if graph.src edge = vertex then 1 else 0) +
          (if graph.dst edge = vertex then 1 else 0)) := by
  classical
  rw [MultiGraph.degree, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_add_distrib).symm

private theorem xzzFourLeftEmbed_left_iff {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ I) (port : Fin 2) :
    xzzFourLeftEmbed (I := I) (J := J) vertex = .inl (false, port) ↔
      vertex = .inl (false, port) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourLeftEmbed]
  | inr vertex => simp [xzzFourLeftEmbed]

private theorem xzzFourRightEmbed_ne_left {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ J) (port : Fin 2) :
    xzzFourRightEmbed (I := I) (J := J) vertex ≠ .inl (false, port) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourRightEmbed]
  | inr vertex => simp [xzzFourRightEmbed]

private theorem xzzFourRightEmbed_right_iff {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ J) (port : Fin 2) :
    xzzFourRightEmbed (I := I) (J := J) vertex = .inl (true, port) ↔
      vertex = .inl (true, port) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourRightEmbed]
  | inr vertex => simp [xzzFourRightEmbed]

private theorem xzzFourLeftEmbed_ne_right {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ I) (port : Fin 2) :
    xzzFourLeftEmbed (I := I) (J := J) vertex ≠ .inl (true, port) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourLeftEmbed]
  | inr vertex => simp [xzzFourLeftEmbed]

private theorem xzzFourLeftEmbed_seam_iff {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ I) (port : Fin 2) :
    xzzFourLeftEmbed (I := I) (J := J) vertex = .inr (.inl port) ↔
      vertex = .inl (true, port) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourLeftEmbed]
  | inr vertex => simp [xzzFourLeftEmbed]

private theorem xzzFourRightEmbed_seam_iff {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ J) (port : Fin 2) :
    xzzFourRightEmbed (I := I) (J := J) vertex = .inr (.inl port) ↔
      vertex = .inl (false, port) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourRightEmbed]
  | inr vertex => simp [xzzFourRightEmbed]

private theorem xzzFourLeftEmbed_internal_iff {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ I) (index : I) :
    xzzFourLeftEmbed (I := I) (J := J) vertex =
        .inr (.inr (.inl index)) ↔ vertex = .inr index := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourLeftEmbed]
  | inr vertex => simp [xzzFourLeftEmbed]

private theorem xzzFourRightEmbed_ne_leftInternal {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ J) (index : I) :
    xzzFourRightEmbed (I := I) (J := J) vertex ≠
      .inr (.inr (.inl index)) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourRightEmbed]
  | inr vertex => simp [xzzFourRightEmbed]

private theorem xzzFourRightEmbed_internal_iff {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ J) (index : J) :
    xzzFourRightEmbed (I := I) (J := J) vertex =
        .inr (.inr (.inr index)) ↔ vertex = .inr index := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourRightEmbed]
  | inr vertex => simp [xzzFourRightEmbed]

private theorem xzzFourLeftEmbed_ne_rightInternal {I J : Type*}
    (vertex : (Bool × Fin 2) ⊕ I) (index : J) :
    xzzFourLeftEmbed (I := I) (J := J) vertex ≠
      .inr (.inr (.inr index)) := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, p⟩
      cases side <;> simp [xzzFourLeftEmbed]
  | inr vertex => simp [xzzFourLeftEmbed]

/-- In a series composition, a left terminal has its degree in the first block. -/
theorem xzzFourSeries_degree_left {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (port : Fin 2) :
    (xzzFourSeries first second).degree (.inl (false, port)) =
      first.degree (.inl (false, port)) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  simp only [xzzFourSeries, xzzFourLeftEmbed_left_iff,
    xzzFourRightEmbed_ne_left, ↓reduceIte,
    Finset.sum_const_zero, add_zero]

/-- In a series composition, each right terminal has its degree in the second block. -/
theorem xzzFourSeries_degree_right {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (port : Fin 2) :
    (xzzFourSeries first second).degree (.inl (true, port)) =
      second.degree (.inl (true, port)) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  simp only [xzzFourSeries, xzzFourLeftEmbed_ne_right,
    xzzFourRightEmbed_right_iff, ↓reduceIte,
    Finset.sum_const_zero, zero_add]

/-- In a series composition, the seam vertex at a port has degree equal to the first block's
    right-terminal degree plus the second block's left-terminal degree at that port. -/
theorem xzzFourSeries_degree_seam {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (port : Fin 2) :
    (xzzFourSeries first second).degree (.inr (.inl port)) =
      first.degree (.inl (true, port)) +
        second.degree (.inl (false, port)) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    xzzGraphDegree_eq_sum, Fintype.sum_sum_type]
  simp only [xzzFourSeries, xzzFourLeftEmbed_seam_iff,
    xzzFourRightEmbed_seam_iff]

/-- In a series composition, an internal vertex of the first block keeps its degree in that block. -/
theorem xzzFourSeries_degree_firstInternal {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (index : I) :
    (xzzFourSeries first second).degree
        (.inr (.inr (.inl index))) = first.degree (.inr index) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  simp only [xzzFourSeries, xzzFourLeftEmbed_internal_iff,
    xzzFourRightEmbed_ne_leftInternal, ↓reduceIte,
    Finset.sum_const_zero, add_zero]

/-- In a series composition, an internal vertex of the second block keeps its degree in that block. -/
theorem xzzFourSeries_degree_secondInternal {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (index : J) :
    (xzzFourSeries first second).degree
        (.inr (.inr (.inr index))) = second.degree (.inr index) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  simp only [xzzFourSeries, xzzFourLeftEmbed_ne_rightInternal,
    xzzFourRightEmbed_internal_iff, ↓reduceIte,
    Finset.sum_const_zero, zero_add]

/-- Anchoring a device raises the degree of each left terminal by one. -/
theorem xzzFourAnchoredDevice_degree_left {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) (port : Fin 2) :
    (xzzFourAnchoredDevice device).degree (.inl (false, port)) =
      device.degree (.inl (false, port)) + 1 := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  fin_cases port <;> simp [xzzFourAnchoredDevice, Nat.add_comm] <;> rfl

/-- Anchoring a device keeps the degree of each right terminal. -/
theorem xzzFourAnchoredDevice_degree_right {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) (port : Fin 2) :
    (xzzFourAnchoredDevice device).degree (.inl (true, port)) =
      device.degree (.inl (true, port)) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  simp [xzzFourAnchoredDevice]
  rfl

/-- Anchoring a device does not change the degree of an internal vertex. -/
theorem xzzFourAnchoredDevice_degree_internal {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) (index : I) :
    (xzzFourAnchoredDevice device).degree (.inr index) =
      device.degree (.inr index) := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum,
    Fintype.sum_sum_type]
  simp [xzzFourAnchoredDevice]
  rfl

/-- A forward-oriented four-terminal device has two incoming degree-two
ports and two outgoing degree-one ports. Once a prior block is glued at
the incoming ports, every seam vertex has degree three. -/
def XZZFourForwardDeviceDegreeProfile {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) : Prop :=
  (∀ port : Fin 2, device.degree (.inl (false, port)) = 2) ∧
  (∀ port : Fin 2, device.degree (.inl (true, port)) = 1) ∧
  (∀ index : I, device.degree (.inr index) = 3)

/-- All vertices of the partially built block except its two exposed
right ports are cubic. The exposed right ports each have degree one. -/
def XZZFourChainDegreeProfile {I F : Type*}
    [Fintype F] (block : XZZFourBlock I F) : Prop :=
  (∀ port : Fin 2, block.degree (.inl (false, port)) = 3) ∧
  (∀ port : Fin 2, block.degree (.inl (true, port)) = 1) ∧
  (∀ index : I, block.degree (.inr index) = 3)

/-- Anchoring a forward device gives a chain with the chain degree profile. -/
theorem XZZFourForwardDeviceDegreeProfile.anchored {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F)
    (hdevice : XZZFourForwardDeviceDegreeProfile device) :
    XZZFourChainDegreeProfile (xzzFourAnchoredDevice device) := by
  rcases hdevice with ⟨hleft, hright, hinternal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro port
    rw [xzzFourAnchoredDevice_degree_left, hleft port]
  · intro port
    rw [xzzFourAnchoredDevice_degree_right, hright port]
  · intro index
    rw [xzzFourAnchoredDevice_degree_internal, hinternal index]

/-- Joining a forward device in series to a chain keeps the chain degree profile. -/
theorem XZZFourChainDegreeProfile.series {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (device : XZZFourBlock J H)
    (hfirst : XZZFourChainDegreeProfile first)
    (hdevice : XZZFourForwardDeviceDegreeProfile device) :
    XZZFourChainDegreeProfile (xzzFourSeries first device) := by
  rcases hfirst with ⟨hfirstLeft, hfirstRight, hfirstInternal⟩
  rcases hdevice with ⟨hdeviceLeft, hdeviceRight, hdeviceInternal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro port
    rw [xzzFourSeries_degree_left, hfirstLeft port]
  · intro port
    rw [xzzFourSeries_degree_right, hdeviceRight port]
  · intro index
    cases index with
    | inl port =>
        rw [xzzFourSeries_degree_seam, hfirstRight port,
          hdeviceLeft port]
    | inr side =>
        cases side with
        | inl index =>
            rw [xzzFourSeries_degree_firstInternal,
              hfirstInternal index]
        | inr index =>
            rw [xzzFourSeries_degree_secondInternal,
              hdeviceInternal index]

universe uEdge

/-- `XZZIteratedEdges F H n` is finite. -/
instance XZZIteratedEdges.fintype {F H : Type uEdge}
    [Fintype F] [Fintype H] :
    ∀ n, Fintype (XZZIteratedEdges F H n)
  | 0 => inferInstanceAs (Fintype F)
  | n + 1 => by
      letI : Fintype (XZZIteratedEdges F H n) :=
        XZZIteratedEdges.fintype n
      change Fintype (XZZIteratedEdges F H n ⊕ H)
      infer_instance

/-- Every iterated anchored series of a forward device has the chain degree profile. -/
theorem XZZFourForwardDeviceDegreeProfile.iteratedAnchored
    {I F : Type*} [Fintype I] [Fintype F]
    (device : XZZFourBlock I F)
    (hdevice : XZZFourForwardDeviceDegreeProfile device)
    (n : ℕ) :
    XZZFourChainDegreeProfile
      (xzzFourIteratedGraph (xzzFourAnchoredDevice device) device n) := by
  induction n with
  | zero => exact hdevice.anchored device
  | succ n ih =>
      exact ih.series _ device hdevice

/-- Swapping the sides of a four-terminal device is an involution on vertices. -/
theorem xzzFourSwapVertex_involutive {I : Type*} :
    Function.Involutive (xzzFourSwapVertex (I := I)) := by
  intro vertex
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side <;> rfl
  | inr index => rfl

/-- Swapping vertices is injective. -/
theorem xzzFourSwapVertex_eq_iff {I : Type*}
    (first second : (Bool × Fin 2) ⊕ I) :
    xzzFourSwapVertex first = xzzFourSwapVertex second ↔
      first = second := by
  constructor
  · intro h
    have hh := congrArg xzzFourSwapVertex h
    calc
      first = xzzFourSwapVertex (xzzFourSwapVertex first) :=
        (xzzFourSwapVertex_involutive first).symm
      _ = xzzFourSwapVertex (xzzFourSwapVertex second) := hh
      _ = second := xzzFourSwapVertex_involutive second
  · exact congrArg xzzFourSwapVertex

/-- Swapping the sides of a device keeps the degrees. -/
theorem xzzFourSwapDevice_degree {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F)
    (vertex : (Bool × Fin 2) ⊕ I) :
    (xzzFourSwapDevice device).degree (xzzFourSwapVertex vertex) =
      device.degree vertex := by
  classical
  rw [xzzGraphDegree_eq_sum, xzzGraphDegree_eq_sum]
  apply Finset.sum_congr rfl
  intro edge _
  simp only [xzzFourSwapDevice, Function.comp_apply,
    xzzFourSwapVertex_eq_iff]

/-- An abstract degree-one/degree-two terminal profile. Physical
terminal reversal turns it into the forward series profile above.
The printed XZZ table does not establish that Fig. 3 has this profile. -/
def XZZFourOneTwoDegreeProfile {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) : Prop :=
  (∀ port : Fin 2, device.degree (.inl (false, port)) = 1) ∧
  (∀ port : Fin 2, device.degree (.inl (true, port)) = 2) ∧
  (∀ index : I, device.degree (.inr index) = 3)

/-- Swapping the terminals of a device with the one-two profile gives a forward device. -/
theorem XZZFourOneTwoDegreeProfile.swapped {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F)
    (hdevice : XZZFourOneTwoDegreeProfile device) :
    XZZFourForwardDeviceDegreeProfile (xzzFourSwapDevice device) := by
  rcases hdevice with ⟨hnew, hseam, hinternal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro port
    have h := xzzFourSwapDevice_degree device (.inl (true, port))
    simpa [xzzFourSwapVertex] using h.trans (hseam port)
  · intro port
    have h := xzzFourSwapDevice_degree device (.inl (false, port))
    simpa [xzzFourSwapVertex] using h.trans (hnew port)
  · intro index
    have h := xzzFourSwapDevice_degree device (.inr index)
    simpa only [xzzFourSwapVertex] using h.trans (hinternal index)

/-- If a four-terminal device has this explicit local profile, its
anchored chain is cubic at every finished vertex. This is conditional:
it has not been shown that the XZZ Fig. 3 device has this profile. -/
theorem XZZFourOneTwoDegreeProfile.iteratedAnchored
    {I F : Type*} [Fintype I] [Fintype F]
    (device : XZZFourBlock I F)
    (hdevice : XZZFourOneTwoDegreeProfile device)
    (n : ℕ) :
    XZZFourChainDegreeProfile
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice device))
        (xzzFourSwapDevice device) n) := by
  exact (hdevice.swapped device).iteratedAnchored _ n

/-- The `n`-fold iterated device has `card I + n * (2 + card J)` internal vertices. -/
theorem xzzFourIteratedInternal_card {I J : Type uEdge}
    [Fintype I] [Fintype J] (n : ℕ) :
    Fintype.card (XZZIteratedInternal I J n) =
      Fintype.card I + n * (2 + Fintype.card J) := by
  induction n with
  | zero => simp [XZZIteratedInternal]; rfl
  | succ n ih =>
      change Fintype.card
          (XZZSeriesInternal (XZZIteratedInternal I J n) J) = _
      simp only [XZZSeriesInternal, Fintype.card_sum,
        Fintype.card_fin, ih, Nat.succ_mul]
      ring

/-- The `n`-fold iterated device has `card F + n * card H` edges. -/
theorem xzzFourIteratedEdges_card {F H : Type uEdge}
    [Fintype F] [Fintype H] (n : ℕ) :
    Fintype.card (XZZIteratedEdges F H n) =
      Fintype.card F + n * Fintype.card H := by
  induction n with
  | zero => simp [XZZIteratedEdges]; rfl
  | succ n ih =>
      change Fintype.card (XZZIteratedEdges F H n ⊕ H) = _
      rw [Fintype.card_sum, ih, Nat.succ_mul]
      ring

end

end SymPlGH.Bridge
