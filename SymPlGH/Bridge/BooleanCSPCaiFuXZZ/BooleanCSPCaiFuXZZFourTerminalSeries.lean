module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockReplacementValue

/-!
# XZZ four-terminal series value

Each four-terminal block has two ordered vertices on its left and two
on its right. Series composition identifies the right pair of the
first block with the left pair of the second. Those two vertices are
summed as internal cover bits exactly once. This is the graph-level
origin of the four-by-four transfer matrix and its sixteen-state
vector recurrence. The concrete XZZ device graph is a separate input.
-/

@[expose] public section

namespace SymPlGH.Bridge

noncomputable section

open PlanarHom
open PlanarHom.MultiGraph

/-- The bits at a pair of terminals. -/
abbrev XZZPairState := Fin 2 → Bool
/-- A four-terminal block: a multigraph on two terminal pairs and internal vertices. -/
abbrev XZZFourBlock (I F : Type*) := MultiGraph ((Bool × Fin 2) ⊕ I) F

/-- The colouring of a block from its left and right terminal bits and internal colouring. -/
def xzzFourColor {I : Type*}
    (left right : XZZPairState) (internal : I → Bool) :
    (Bool × Fin 2) ⊕ I → Bool
  | .inl (false, port) => left port
  | .inl (true, port) => right port
  | .inr i => internal i

/-- The colouring of the block is a vertex cover. -/
def XzzFourCover {I F : Type*} (block : XZZFourBlock I F)
    (left right : XZZPairState) (internal : I → Bool) : Prop :=
  XzzGraphCover block (xzzFourColor left right internal)

/-- The number of internal colourings making the block a cover with the given terminal bits. -/
def xzzFourCoverCount {I F : Type*} (block : XZZFourBlock I F)
    (left right : XZZPairState) : ℕ :=
  Nat.card {internal : I → Bool // XzzFourCover block left right internal}

/-- The internal vertices of a series composition: the seam pair and both parts' internal vertices. -/
abbrev XZZSeriesInternal (I J : Type*) := (Fin 2) ⊕ (I ⊕ J)

/-- The vertices of the first part in the series composition. -/
def xzzFourLeftEmbed {I J : Type*} :
    (Bool × Fin 2) ⊕ I → (Bool × Fin 2) ⊕ XZZSeriesInternal I J
  | .inl (false, port) => .inl (false, port)
  | .inl (true, port) => .inr (.inl port)
  | .inr i => .inr (.inr (.inl i))

/-- The vertices of the second part in the series composition. -/
def xzzFourRightEmbed {I J : Type*} :
    (Bool × Fin 2) ⊕ J → (Bool × Fin 2) ⊕ XZZSeriesInternal I J
  | .inl (false, port) => .inr (.inl port)
  | .inl (true, port) => .inl (true, port)
  | .inr j => .inr (.inr (.inr j))

/-- Literal series graph. The two seam vertices occur once in the
vertex roster; block edges retain their original occurrence labels. -/
def xzzFourSeries {I J F H : Type*}
    (first : XZZFourBlock I F) (second : XZZFourBlock J H) :
    XZZFourBlock (XZZSeriesInternal I J) (F ⊕ H) where
  src
    | .inl e => xzzFourLeftEmbed (I := I) (J := J) (first.src e)
    | .inr e => xzzFourRightEmbed (I := I) (J := J) (second.src e)
  dst
    | .inl e => xzzFourLeftEmbed (I := I) (J := J) (first.dst e)
    | .inr e => xzzFourRightEmbed (I := I) (J := J) (second.dst e)

/-- The selection on the left part of a series composition is read through the left colouring. -/
theorem xzzFourLeftEmbed_readout {I J : Type*}
    (selected : (Bool × Fin 2) ⊕ XZZSeriesInternal I J → Bool)
    (left : XZZPairState) (vertex : (Bool × Fin 2) ⊕ I)
    (hleft : ∀ port, selected (.inl (false, port)) = left port) :
    selected (xzzFourLeftEmbed vertex) =
      xzzFourColor left (fun port => selected (.inr (.inl port)))
        (fun i => selected (.inr (.inr (.inl i)))) vertex := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side with
      | false => exact hleft port
      | true => rfl
  | inr i => rfl

/-- The selection on the right part of a series composition is read through the right colouring. -/
theorem xzzFourRightEmbed_readout {I J : Type*}
    (selected : (Bool × Fin 2) ⊕ XZZSeriesInternal I J → Bool)
    (right : XZZPairState) (vertex : (Bool × Fin 2) ⊕ J)
    (hright : ∀ port, selected (.inl (true, port)) = right port) :
    selected (xzzFourRightEmbed vertex) =
      xzzFourColor (fun port => selected (.inr (.inl port))) right
        (fun j => selected (.inr (.inr (.inr j)))) vertex := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side with
      | false => rfl
      | true => exact hright port
  | inr j => rfl

/-- On a vertex of the first device, the series colouring agrees with the first device's colouring
    with the shared ports as its right state. -/
theorem xzzFourSeries_leftColor {I J : Type*}
    (left right : XZZPairState)
    (internal : XZZSeriesInternal I J → Bool)
    (vertex : (Bool × Fin 2) ⊕ I) :
    xzzFourColor left right internal (xzzFourLeftEmbed vertex) =
      xzzFourColor left (fun port => internal (.inl port))
        (fun i => internal (.inr (.inl i))) vertex := by
  exact xzzFourLeftEmbed_readout (xzzFourColor left right internal)
    left vertex (fun _ => rfl)

/-- On a vertex of the second device, the series colouring agrees with the second device's
    colouring with the shared ports as its left state. -/
theorem xzzFourSeries_rightColor {I J : Type*}
    (left right : XZZPairState)
    (internal : XZZSeriesInternal I J → Bool)
    (vertex : (Bool × Fin 2) ⊕ J) :
    xzzFourColor left right internal (xzzFourRightEmbed vertex) =
      xzzFourColor (fun port => internal (.inl port)) right
        (fun j => internal (.inr (.inr j))) vertex := by
  exact xzzFourRightEmbed_readout (xzzFourColor left right internal)
    right vertex (fun _ => rfl)

/-- A colouring covers the series composition of two four-terminal devices if and only if its
    restrictions cover the first device (from `left` to the shared ports) and the second device
    (from the shared ports to `right`). -/
theorem xzzFourSeries_cover_iff {I J F H : Type*}
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (left right : XZZPairState)
    (internal : XZZSeriesInternal I J → Bool) :
    XzzFourCover (xzzFourSeries first second) left right internal ↔
      XzzFourCover first left
        (fun port => internal (.inl port))
        (fun i => internal (.inr (.inl i))) ∧
      XzzFourCover second
        (fun port => internal (.inl port)) right
        (fun j => internal (.inr (.inr j))) := by
  constructor
  · intro h
    constructor
    · intro edge
      have he := h (.inl edge)
      simpa only [XzzFourCover, XzzGraphCover, xzzFourSeries,
        xzzFourSeries_leftColor] using he
    · intro edge
      have he := h (.inr edge)
      simpa only [XzzFourCover, XzzGraphCover, xzzFourSeries,
        xzzFourSeries_rightColor] using he
  · rintro ⟨hfirst, hsecond⟩ edge
    cases edge with
    | inl e =>
        have he := hfirst e
        simpa only [XzzFourCover, XzzGraphCover, xzzFourSeries,
          xzzFourSeries_leftColor] using he
    | inr e =>
        have he := hsecond e
        simpa only [XzzFourCover, XzzGraphCover, xzzFourSeries,
          xzzFourSeries_rightColor] using he

/-- The internal colouring of a series composition from the seam bits and the two internal
    colourings. -/
def xzzFourSeriesCombine {I J : Type*}
    (seam : XZZPairState) (first : I → Bool) (second : J → Bool) :
    XZZSeriesInternal I J → Bool
  | .inl port => seam port
  | .inr (.inl i) => first i
  | .inr (.inr j) => second j

/-- Exact cover-assignment bijection for two glued four-terminal
graphs, retaining the seam bits as a sigma index. -/
noncomputable def xzzFourSeriesCoverEquiv {I J F H : Type*}
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (left right : XZZPairState) :
    {internal : XZZSeriesInternal I J → Bool //
      XzzFourCover (xzzFourSeries first second) left right internal} ≃
    Σ seam : XZZPairState,
      {a : I → Bool // XzzFourCover first left seam a} ×
      {b : J → Bool // XzzFourCover second seam right b} := by
  classical
  refine
    { toFun := fun internal =>
        ⟨(fun port => internal.1 (.inl port)),
          ⟨⟨(fun i => internal.1 (.inr (.inl i))),
              (xzzFourSeries_cover_iff first second left right internal.1).mp internal.2 |>.1⟩,
           ⟨(fun j => internal.1 (.inr (.inr j))),
              (xzzFourSeries_cover_iff first second left right internal.1).mp internal.2 |>.2⟩⟩⟩
      invFun := fun pair =>
        ⟨xzzFourSeriesCombine pair.1 pair.2.1.1 pair.2.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (xzzFourSeries_cover_iff first second left right _).mpr
    simpa [xzzFourSeriesCombine] using
      (And.intro pair.2.1.2 pair.2.2.2)
  · intro internal
    apply Subtype.ext
    funext vertex
    cases vertex with
    | inl port => rfl
    | inr side =>
        cases side with
        | inl i => rfl
        | inr j => rfl
  · rintro ⟨seam, ⟨a, b⟩⟩
    rfl

/-- Four-terminal series composition is matrix multiplication of
the two pinned cover tables. Each seam selection is counted once. -/
theorem xzzFourCoverCount_series {I J F H : Type*}
    [Fintype I] [Fintype J]
    (first : XZZFourBlock I F) (second : XZZFourBlock J H)
    (left right : XZZPairState) :
    xzzFourCoverCount (xzzFourSeries first second) left right =
      ∑ seam : XZZPairState,
        xzzFourCoverCount first left seam *
          xzzFourCoverCount second seam right := by
  classical
  unfold xzzFourCoverCount
  rw [Nat.card_congr (xzzFourSeriesCoverEquiv first second left right)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod]

/-- The transfer matrix of a block: its cover counts indexed by left and right pair states. -/
def xzzFourTransfer {I F : Type*}
    (block : XZZFourBlock I F) : Matrix XZZPairState XZZPairState ℕ :=
  fun left right => xzzFourCoverCount block left right

/-- The bits at all four terminals. -/
abbrev XZZFourBoundaryState := XZZPairState × XZZPairState

/-- The cover counts of a block indexed by boundary states. -/
def xzzFourBoundaryVector {I F : Type*}
    (block : XZZFourBlock I F) : XZZFourBoundaryState → ℕ :=
  fun state => xzzFourCoverCount block state.1 state.2

/-- The paper's `B₀` has only two physical vertices: its nominal left
and right terminal pairs coincide. This vector records that degenerate
edge graph without pretending that it is a four-distinct-terminal block. -/
def xzzFourInitialVector : XZZFourBoundaryState → ℕ :=
  fun state =>
    if state.1 = state.2 then
      if state.1 0 = true ∨ state.1 1 = true then 1 else 0
    else 0

/-- Add the first `B₀` edge between the two left terminals of a
four-terminal device. It makes `A_B x₀` a literal graph cover vector. -/
def xzzFourAnchoredDevice {I F : Type*}
    (device : XZZFourBlock I F) : XZZFourBlock I (PUnit ⊕ F) where
  src
    | .inl _ => .inl (false, 0)
    | .inr e => device.src e
  dst
    | .inl _ => .inl (false, 1)
    | .inr e => device.dst e

/-- A colouring covers the anchored device exactly when a left terminal is selected and it covers
    the device. -/
theorem xzzFourAnchoredDevice_cover_iff {I F : Type*}
    (device : XZZFourBlock I F) (left right : XZZPairState)
    (internal : I → Bool) :
    XzzFourCover (xzzFourAnchoredDevice device) left right internal ↔
      (left 0 = true ∨ left 1 = true) ∧
        XzzFourCover device left right internal := by
  constructor
  · intro h
    constructor
    · have he := h (.inl PUnit.unit)
      simpa only [XzzFourCover, XzzGraphCover, xzzFourAnchoredDevice,
        xzzFourColor] using he
    · intro e
      have he := h (.inr e)
      simpa only [XzzFourCover, XzzGraphCover, xzzFourAnchoredDevice]
        using he
  · rintro ⟨hleft, hdevice⟩ e
    cases e with
    | inl _ => simpa only [XzzFourCover, XzzGraphCover,
        xzzFourAnchoredDevice, xzzFourColor] using hleft
    | inr edge => simpa only [XzzFourCover, XzzGraphCover,
        xzzFourAnchoredDevice] using hdevice edge

/-- The cover count of an anchored device is that of the device when a left terminal is selected,
    and zero otherwise. -/
theorem xzzFourAnchoredDevice_coverCount {I F : Type*}
    [Fintype I] (device : XZZFourBlock I F)
    (left right : XZZPairState) :
    xzzFourCoverCount (xzzFourAnchoredDevice device) left right =
      if left 0 = true ∨ left 1 = true then
        xzzFourCoverCount device left right else 0 := by
  classical
  by_cases hleft : left 0 = true ∨ left 1 = true
  · simp only [ite_eq_left hleft]
    unfold xzzFourCoverCount
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun internal => by
      simp only [xzzFourAnchoredDevice_cover_iff, hleft, true_and])
  · simp only [ite_eq_right hleft]
    unfold xzzFourCoverCount
    have hempty : IsEmpty {internal : I → Bool //
        XzzFourCover (xzzFourAnchoredDevice device) left right internal} :=
      ⟨fun internal =>
      hleft ((xzzFourAnchoredDevice_cover_iff device left right internal.1).mp
        internal.2).1⟩
    simp only [Nat.card_eq_fintype_card]
    exact (Fintype.card_eq_zero_iff).2 hempty

universe uI uF

/-- The internal vertices of a base block followed by `n` devices in series. -/
def XZZIteratedInternal (I J : Type uI) : ℕ → Type uI
  | 0 => I
  | n + 1 => XZZSeriesInternal (XZZIteratedInternal I J n) J

/-- The edges of a base block followed by `n` devices in series. -/
def XZZIteratedEdges (F H : Type uF) : ℕ → Type uF
  | 0 => F
  | n + 1 => XZZIteratedEdges F H n ⊕ H

/-- `XZZIteratedInternal I J n` is finite. -/
instance XZZIteratedInternal.fintype {I J : Type uI}
    [Fintype I] [Fintype J] :
    ∀ n, Fintype (XZZIteratedInternal I J n)
  | 0 => inferInstanceAs (Fintype I)
  | n + 1 => by
      letI : Fintype (XZZIteratedInternal I J n) :=
        XZZIteratedInternal.fintype n
      change Fintype (XZZSeriesInternal (XZZIteratedInternal I J n) J)
      infer_instance

/-- A base block followed by `n` devices in series. -/
def xzzFourIteratedGraph {I J : Type uI} {F H : Type uF}
    (base : XZZFourBlock I F) (device : XZZFourBlock J H) :
    (n : ℕ) →
      XZZFourBlock (XZZIteratedInternal I J n) (XZZIteratedEdges F H n)
  | 0 => base
  | n + 1 => xzzFourSeries (xzzFourIteratedGraph base device n) device

end

end SymPlGH.Bridge
