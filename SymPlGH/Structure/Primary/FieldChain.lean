module

public import SymPlGH.Structure.Primary.FieldNetworkGadget
public import PlanarHom.ColoredSeriesComposition
public import PlanarHom.ColoredParallelConjugate

/-!
# Chains of the four-cycle

Lemma 10.6 (the pair `L∘L̄=E/b` has zero signed degrees) and Lemma 10.5 (the parallel powers of
`L`). The step is one edge of `L` in parallel with one edge of its conjugate; the chain of length
`k + 1` is the series composition of `k + 1` steps (`chain`). It is a planar edge gadget
(`chain_plane`), every vertex meets an edge (`chain_incident`), its edges are connected through
shared ends (`chain_connected`), and its value with the matrices `X` on the edges of `L` and `Y` on
the conjugate edges is the `(k+1)`-st power of the entrywise product of `X` and `Y`
(`chain_signature`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal

/-- The end of an edge of a two-terminal graph: its source (`false`) or target (`true`). -/
def gadgetEnd {I E : Type} (H : TwoTerminal I E) (p : E × Bool) : Bool ⊕ I :=
  if p.2 then H.dst p.1 else H.src p.1

/-- Every vertex of the gadget meets an edge. -/
def GadgetIncident {I E : Type} (H : TwoTerminal I E) : Prop :=
  ∀ w : Bool ⊕ I, ∃ p : E × Bool, gadgetEnd H p = w

/-- Two edges sharing an end. -/
def ShareEnd {I E : Type} (H : TwoTerminal I E) (e e' : E) : Prop :=
  ∃ b b', gadgetEnd H (e, b) = gadgetEnd H (e', b')

/-- The edges of the gadget are connected through shared ends. -/
def GadgetConnected {I E : Type} (H : TwoTerminal I E) : Prop :=
  ∀ e e', Relation.EqvGen (ShareEnd H) e e'

/-- A two-terminal graph with conjugation marks on its edges. -/
structure Chain where
  I : Type
  E : Type
  [finI : Fintype I]
  [finE : Fintype E]
  [decI : DecidableEq I]
  [decE : DecidableEq E]
  H : TwoTerminal I E
  conj : E → Bool

attribute [instance] Chain.finI Chain.finE Chain.decI Chain.decE

/-- One edge of `L` in parallel with one conjugate edge. -/
abbrev stepGadget : TwoTerminal (Empty ⊕ Empty) (Unit ⊕ Unit) := singleEdge.parallel singleEdge

/-- The conjugation marks of the step. -/
def stepConj : Unit ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- **The chain of `k + 1` steps.** -/
def chain : ℕ → Chain
  | 0 => ⟨Empty ⊕ Empty, Unit ⊕ Unit, stepGadget, stepConj⟩
  | k + 1 =>
    let C := chain k
    ⟨Unit ⊕ (C.I ⊕ (Empty ⊕ Empty)), C.E ⊕ (Unit ⊕ Unit), C.H.series stepGadget,
      Sum.elim C.conj stepConj⟩

/-- The step gadget is a planar edge gadget. -/
theorem stepGadget_plane : PlanarEdgeGadget stepGadget :=
  PlanarEdgeGadget.parallel StripDrawing.singleEdge_planarEdgeGadget
    StripDrawing.singleEdge_planarEdgeGadget

/-- Every chain gadget is planar. -/
theorem chain_plane (k : ℕ) : PlanarEdgeGadget (chain k).H := by
  induction k with
  | zero => exact stepGadget_plane
  | succ k ih => exact PlanarEdgeGadget.series ih stepGadget_plane

/-- The step gadget ends at its boundary. -/
theorem stepGadget_end (u : Unit ⊕ Unit) (b : Bool) : gadgetEnd stepGadget (u, b) = .inl b := by
  rcases u with _ | _ <;> cases b <;> rfl

/-- The step gadget is incident. -/
theorem stepGadget_incident : GadgetIncident stepGadget := by
  rintro (b | (x | x))
  · exact ⟨(.inl (), b), stepGadget_end _ _⟩
  · exact x.elim
  · exact x.elim

/-- The step gadget is connected. -/
theorem stepGadget_connected : GadgetConnected stepGadget := fun e e' =>
  .rel _ _ ⟨false, false, by rw [stepGadget_end, stepGadget_end]⟩

section Series

variable {I E : Type} (G : TwoTerminal I E)

/-- Series ends from the first gadget are left ends. -/
theorem series_end_left (p : E × Bool) :
    gadgetEnd (G.series stepGadget) (.inl p.1, p.2) = seriesLeft (gadgetEnd G p) := by
  unfold gadgetEnd
  cases p.2 <;> rfl

/-- Series ends from the step gadget are right ends. -/
theorem series_end_right (u : Unit ⊕ Unit) (b : Bool) :
    gadgetEnd (G.series stepGadget) (.inr u, b) = seriesRight (Sum.inl b) := by
  have := stepGadget_end u b
  unfold gadgetEnd at this ⊢
  cases b <;> rcases u with _ | _ <;> simp_all [TwoTerminal.series]

/-- The left series embedding is injective. -/
theorem seriesLeft_injective {J : Type} : Function.Injective (seriesLeft (I := I) (J := J)) := by
  rintro ((_ | _) | a) ((_ | _) | b) h <;> cases h <;> rfl

/-- Series with the step gadget is incident. -/
theorem series_incident (inc : GadgetIncident G) : GadgetIncident (G.series stepGadget) := by
  rintro (b | (_ | (x | (y | y))))
  · cases b
    · obtain ⟨p, hp⟩ := inc (.inl false)
      exact ⟨(.inl p.1, p.2), by rw [series_end_left, hp]; rfl⟩
    · exact ⟨(.inr (.inl ()), true), by rw [series_end_right]; rfl⟩
  · exact ⟨(.inr (.inl ()), false), by rw [series_end_right]; rfl⟩
  · obtain ⟨p, hp⟩ := inc (.inr x)
    exact ⟨(.inl p.1, p.2), by rw [series_end_left, hp]; rfl⟩
  · exact y.elim
  · exact y.elim

/-- Series with the step gadget is connected. -/
theorem series_connected (inc : GadgetIncident G) (conn : GadgetConnected G) :
    GadgetConnected (G.series stepGadget) := by
  -- edges of `G` stay connected
  have left (e e' : E) : Relation.EqvGen (ShareEnd (G.series stepGadget)) (.inl e) (.inl e') := by
    have := conn e e'
    induction this with
    | rel a c h =>
      obtain ⟨b, b', hb⟩ := h
      refine .rel _ _ ⟨b, b', ?_⟩
      rw [series_end_left G (a, b), series_end_left G (c, b'), hb]
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  -- the step meets the last edge of `G` at the junction
  obtain ⟨p, hp⟩ := inc (.inl true)
  have cross (u : Unit ⊕ Unit) :
      Relation.EqvGen (ShareEnd (G.series stepGadget)) (.inl p.1) (.inr u) :=
    .rel _ _ ⟨p.2, false, by rw [series_end_left G p, hp, series_end_right]; rfl⟩
  have toBase (e : E ⊕ (Unit ⊕ Unit)) :
      Relation.EqvGen (ShareEnd (G.series stepGadget)) (.inl p.1) e := by
    rcases e with e | u
    · exact left _ _
    · exact cross u
  exact fun e e' => .trans _ _ _ (.symm _ _ (toBase e)) (toBase e')

end Series

/-- Every vertex of a chain gadget is incident to an edge. -/
theorem chain_incident (k : ℕ) : GadgetIncident (chain k).H := by
  induction k with
  | zero => exact stepGadget_incident
  | succ k ih => exact series_incident _ ih

/-- Every chain gadget is connected. -/
theorem chain_connected (k : ℕ) : GadgetConnected (chain k).H := by
  induction k with
  | zero => exact stepGadget_connected
  | succ k ih => exact series_connected _ (chain_incident k) ih

/-- The edges of the chain come in pairs with the same ends and opposite conjugation. -/
def Chain.partner : (k : ℕ) → (chain k).E → (chain k).E
  | 0 => Sum.swap
  | k + 1 => Sum.map (Chain.partner k) Sum.swap

/-- The chain partner map is an involution. -/
theorem chain_partner_involutive (k : ℕ) : Function.Involutive (Chain.partner k) := by
  induction k with
  | zero => exact Sum.swap_swap
  | succ k ih =>
    rintro (e | u)
    · exact congrArg Sum.inl (ih e)
    · exact congrArg Sum.inr (Sum.swap_swap u)

/-- Partner edges have the same ends. -/
theorem chain_partner_end (k : ℕ) (e : (chain k).E) (b : Bool) :
    gadgetEnd (chain k).H (Chain.partner k e, b) = gadgetEnd (chain k).H (e, b) := by
  induction k with
  | zero => rw [show Chain.partner 0 e = e.swap from rfl]; exact (stepGadget_end _ b).trans (stepGadget_end e b).symm
  | succ k ih =>
    rcases e with e | u
    · exact (series_end_left (chain k).H (Chain.partner k e, b)).trans
        ((congrArg seriesLeft (ih e)).trans (series_end_left (chain k).H (e, b)).symm)
    · exact (series_end_right (chain k).H u.swap b).trans (series_end_right (chain k).H u b).symm

/-- Partner edges have opposite conjugation flags. -/
theorem chain_partner_conj (k : ℕ) (e : (chain k).E) :
    (chain k).conj (Chain.partner k e) = !(chain k).conj e := by
  induction k with
  | zero => rcases e with _ | _ <;> rfl
  | succ k ih =>
    rcases e with e | (_ | _)
    · exact ih e
    · rfl
    · rfl

/-- **The value of the chain** with `X` on the edges of `L` and `Y` on the conjugate edges. -/
theorem chain_signature {C R : Type} [Fintype C] [DecidableEq C] [CommSemiring R] (X Y : Matrix C C R) (k : ℕ) :
    coloredSignature (chain k).H (fun e => if (chain k).conj e then Y else X) (fun _ => 1) =
      (Matrix.of fun i j => X i j * Y i j) ^ (k + 1) := by
  have step : (fun e : Unit ⊕ Unit => if stepConj e then Y else X) = Sum.elim (fun _ => X) (fun _ => Y) := by
    funext e
    rcases e with _ | _ <;> rfl
  have stepValue : coloredSignature stepGadget (fun e => if stepConj e then Y else X) (fun _ => 1) =
      Matrix.of fun i j => X i j * Y i j := by
    funext i j
    rw [step, coloredSignature_parallel, coloredSignature_const, coloredSignature_const,
      signature_singleEdge, signature_singleEdge]
    rfl
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact stepValue
  | succ k ih =>
    have split : (fun e => if (chain (k + 1)).conj e then Y else X) =
        Sum.elim (fun e => if (chain k).conj e then Y else X) (fun e => if stepConj e then Y else X) := by
      funext e
      rcases e with _ | _ <;> rfl
    funext i j
    change coloredSignature ((chain k).H.series stepGadget) _ (fun _ => 1) i j = _
    rw [split, coloredSignature_series, pow_succ, Matrix.mul_apply, ih, stepValue]
    simp only [mul_one]

end SymPlGH.Structure.Primary
