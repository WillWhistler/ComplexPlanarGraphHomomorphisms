module

public import PlanarHom.TwoTerminalParallelDegree

/-!
# Incidence degrees of series composition

The terminal identification adds the two degrees at the junction. All
other incidences are preserved, including multiplicities.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

local instance (priority := 10000) seriesDecidableEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

variable {I J E F : Type*} [Fintype E] [Fintype F]

private theorem seriesLeft_injective : Function.Injective (seriesLeft (I := I) (J := J)) := by
  rintro (a | i) (b | j) h
  · cases a <;> cases b <;> simp_all [seriesLeft]
  · cases a <;> simp [seriesLeft] at h
  · cases b <;> simp [seriesLeft] at h
  · simpa only [seriesLeft, Sum.inr.injEq, Sum.inl.injEq] using h

private theorem seriesRight_injective : Function.Injective (seriesRight (I := I) (J := J)) := by
  rintro (a | i) (b | j) h
  · cases a <;> cases b <;> simp_all [seriesRight]
  · cases a <;> simp [seriesRight] at h
  · cases b <;> simp [seriesRight] at h
  · simpa only [seriesRight, Sum.inr.injEq] using h

private theorem seriesLeft_eq_seriesRight_iff (v : Bool ⊕ I) (w : Bool ⊕ J) :
    seriesLeft v = seriesRight w ↔ v = .inl true ∧ w = .inl false := by
  rcases v with (v | v) <;> rcases w with (w | w)
  · cases v <;> cases w <;> simp [seriesLeft, seriesRight]
  · cases v <;> simp [seriesLeft, seriesRight]
  · cases w <;> simp [seriesLeft, seriesRight]
  · simp [seriesLeft, seriesRight]

private theorem seriesRight_eq_seriesLeft_iff (v : Bool ⊕ I) (w : Bool ⊕ J) :
    seriesRight w = seriesLeft v ↔ v = .inl true ∧ w = .inl false :=
  eq_comm.trans (seriesLeft_eq_seriesRight_iff v w)

private theorem degree_series_at (G : TwoTerminal I E) (H : TwoTerminal J F)
    (v : Bool ⊕ (PUnit ⊕ (I ⊕ J))) :
    (G.series H).degree v =
      ((Finset.univ.filter (fun e : E => seriesLeft (G.src e) = v)).card +
        (Finset.univ.filter (fun e : F => seriesRight (H.src e) = v)).card) +
      ((Finset.univ.filter (fun e : E => seriesLeft (G.dst e) = v)).card +
        (Finset.univ.filter (fun e : F => seriesRight (H.dst e) = v)).card) := by
  classical
  unfold MultiGraph.degree
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  rfl

/-- The first gadget retains every incidence. Its joined terminal gains
the incidence degree of the second gadget's joined terminal. -/
theorem degree_seriesLeft (G : TwoTerminal I E) (H : TwoTerminal J F) (v : Bool ⊕ I) :
    (G.series H).degree (seriesLeft v) =
      G.degree v + if v = .inl true then H.degree (.inl false) else 0 := by
  rw [degree_series_at]
  by_cases hv : v = .inl true <;>
    simp [seriesLeft_injective.eq_iff, seriesRight_eq_seriesLeft_iff, hv,
      MultiGraph.degree, Nat.add_assoc, Nat.add_left_comm]

/-- The second gadget retains every incidence. Its joined terminal gains
the incidence degree of the first gadget's joined terminal. -/
theorem degree_seriesRight (G : TwoTerminal I E) (H : TwoTerminal J F) (w : Bool ⊕ J) :
    (G.series H).degree (seriesRight w) =
      H.degree w + if w = .inl false then G.degree (.inl true) else 0 := by
  rw [degree_series_at]
  by_cases hw : w = .inl false <;>
    simp [seriesRight_injective.eq_iff, seriesLeft_eq_seriesRight_iff, hw,
      MultiGraph.degree, Nat.add_assoc, Nat.add_left_comm]
  ac_rfl

@[simp] theorem degree_parallelEdges_terminal (n : ℕ) (b : Bool) :
    (parallelEdges n).degree (Sum.inl b) = n := by
  cases b <;> simp [MultiGraph.degree, parallelEdges]

end PlanarHom.TwoTerminal
