module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalDegree

/-!
# Degree profile of an uncapped XZZ four-corner block

The printed device table has a first-pair `00` zero row and asymmetric
nonzero rows. The first terminal pair has degree two and the second
pair degree one in the literal Fig. 3 graph checked in
`BooleanCSPCaiFuXZZFig3Device`.

Under this premise, the literal anchored series has degree two at all
four exposed corners and degree three at every internal vertex. Thus
the graph called `B_s` in the paper is a partially built block: its
four corners still need the final s-block cap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

noncomputable section

/-- The paper-ordered first terminal pair is degree two and the second
pair degree one. This is an explicit hypothesis about a concrete graph,
not a consequence of its cover table. -/
def XZZFourTwoOneDegreeProfile {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) : Prop :=
  (∀ port : Fin 2, device.degree (.inl (false, port)) = 2) ∧
  (∀ port : Fin 2, device.degree (.inl (true, port)) = 1) ∧
  (∀ index : I, device.degree (.inr index) = 3)

/-- The uncapped main part has four degree-two corners and cubic
internal vertices. -/
def XZZFourPartDegreeProfile {I F : Type*}
    [Fintype F] (block : XZZFourBlock I F) : Prop :=
  (∀ port : Fin 2, block.degree (.inl (false, port)) = 2) ∧
  (∀ port : Fin 2, block.degree (.inl (true, port)) = 2) ∧
  (∀ index : I, block.degree (.inr index) = 3)

/-- Forward orientation: incoming terminals degree one, outgoing
terminals degree two. -/
def XZZFourIncomingOneDegreeProfile {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F) : Prop :=
  (∀ port : Fin 2, device.degree (.inl (false, port)) = 1) ∧
  (∀ port : Fin 2, device.degree (.inl (true, port)) = 2) ∧
  (∀ index : I, device.degree (.inr index) = 3)

/-- Swapping a device with the two-one profile gives the incoming one-degree profile. -/
theorem XZZFourTwoOneDegreeProfile.swapped_forward {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F)
    (hdevice : XZZFourTwoOneDegreeProfile device) :
    XZZFourIncomingOneDegreeProfile (xzzFourSwapDevice device) := by
  rcases hdevice with ⟨hfirst, hsecond, hinternal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro port
    have h := xzzFourSwapDevice_degree device (.inl (true, port))
    simpa [xzzFourSwapVertex] using h.trans (hsecond port)
  · intro port
    have h := xzzFourSwapDevice_degree device (.inl (false, port))
    simpa [xzzFourSwapVertex] using h.trans (hfirst port)
  · intro index
    have h := xzzFourSwapDevice_degree device (.inr index)
    simpa [xzzFourSwapVertex] using h.trans (hinternal index)

/-- Anchoring a device with the incoming-one profile gives a block with the part degree profile. -/
theorem XZZFourIncomingOneDegreeProfile.anchored {I F : Type*}
    [Fintype F] (device : XZZFourBlock I F)
    (hdevice : XZZFourIncomingOneDegreeProfile device) :
    XZZFourPartDegreeProfile (xzzFourAnchoredDevice device) := by
  rcases hdevice with ⟨hleft, hright, hinternal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro port
    rw [xzzFourAnchoredDevice_degree_left, hleft port]
  · intro port
    rw [xzzFourAnchoredDevice_degree_right, hright port]
  · intro index
    rw [xzzFourAnchoredDevice_degree_internal, hinternal index]

/-- Joining a device in series to a block keeps the part degree profile. -/
theorem XZZFourPartDegreeProfile.series {I J F H : Type*}
    [Fintype F] [Fintype H]
    (first : XZZFourBlock I F) (device : XZZFourBlock J H)
    (hfirst : XZZFourPartDegreeProfile first)
    (hdevice : XZZFourIncomingOneDegreeProfile device) :
    XZZFourPartDegreeProfile (xzzFourSeries first device) := by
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
        | inl old =>
            rw [xzzFourSeries_degree_firstInternal,
              hfirstInternal old]
        | inr new =>
            rw [xzzFourSeries_degree_secondInternal,
              hdeviceInternal new]

/-- Each uncapped `B_s` has four degree-two corners and cubic inner
vertices, provided the concrete device has the stated local profile.
No s-block endpoint cap or plane embedding is inferred here. -/
theorem XZZFourTwoOneDegreeProfile.iteratedAnchored
    {I F : Type*} [Fintype I] [Fintype F]
    (device : XZZFourBlock I F)
    (hdevice : XZZFourTwoOneDegreeProfile device)
    (n : ℕ) :
    XZZFourPartDegreeProfile
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice device))
        (xzzFourSwapDevice device) n) := by
  have hforward := hdevice.swapped_forward device
  induction n with
  | zero => exact hforward.anchored _
  | succ n ih => exact ih.series _ _ hforward

end

end SymPlGH.Bridge
