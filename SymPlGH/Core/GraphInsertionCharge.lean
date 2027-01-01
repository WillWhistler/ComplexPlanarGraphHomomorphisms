module

public import PlanarHom.PlanarHeterogeneousGadgetInsertion

/-!
# Charge at the vertices of a substituted graph

Each directed occurrence contributes one outgoing and one incoming
term. A two-terminal template carries the charge of the replaced
edge at its two terminals and is balanced at its private vertices.
The insertion balances the two terminal contributions of a loop at
the same original vertex.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open scoped Classical BigOperators

variable {V E : Type*} [Fintype E]

def GraphInsertionCharge.chargeAt (x v : V) (n : ℤ) : ℤ :=
  if x = v then n else 0
open GraphInsertionCharge

/-- Outgoing charge minus incoming charge at a physical vertex. -/
def chargeDivergence (G : MultiGraph V E) (charge : E → ℤ) (v : V) : ℤ :=
  ∑ e, (chargeAt (G.src e) v (charge e) - chargeAt (G.dst e) v (charge e))

/-- The charge divergence at a vertex is the outgoing charge minus the incoming charge. -/
theorem chargeDivergence_eq_sub (G : MultiGraph V E) (charge : E → ℤ) (v : V) :
    chargeDivergence G charge v =
      (∑ e, if G.src e = v then charge e else 0) -
        (∑ e, if G.dst e = v then charge e else 0) := by
  simp only [chargeDivergence, chargeAt, Finset.sum_sub_distrib]

private theorem sum_chargeAt_image {X Y : Type*} [Fintype X] (f : X → Y)
    (x : X) (y : Y) (n : ℤ) :
    (∑ w : X, if f w = y then chargeAt x w n else 0) = chargeAt (f x) y n := by
  rw [Finset.sum_eq_single x]
  · simp [chargeAt]
  · intro w _ distinct
    simp [chargeAt, Ne.symm distinct]
  · simp

/-- Identifying vertices sums their outgoing-minus-incoming charge contributions. -/
theorem chargeDivergence_map {W : Type*} [Fintype V]
    (G : MultiGraph V E) (charge : E → ℤ) (f : V → W) (w : W) :
    chargeDivergence (⟨f ∘ G.src, f ∘ G.dst⟩ : MultiGraph W E) charge w =
      ∑ v : V, if f v = w then chargeDivergence G charge v else 0 := by
  unfold chargeDivergence
  simp only [Function.comp_apply]
  calc
    _ = ∑ e : E, ∑ v : V,
        if f v = w then chargeAt (G.src e) v (charge e) -
          chargeAt (G.dst e) v (charge e) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have split (a b : ℤ) (v : V) :
          (if f v = w then a - b else 0) =
            (if f v = w then a else 0) - (if f v = w then b else 0) := by
        by_cases same : f v = w <;> simp [same]
      simp_rw [split, Finset.sum_sub_distrib, sum_chargeAt_image]
    _ = ∑ v : V, ∑ e : E,
        if f v = w then chargeAt (G.src e) v (charge e) -
          chargeAt (G.dst e) v (charge e) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases same : f v = w <;> simp [same]

/-- The two opposing contributions of the replaced directed edge. -/
def terminalCharge {W : Type*} (q : ℤ) : Bool ⊕ W → ℤ :=
  Sum.elim (fun b => Bool.rec q (-q) b) (fun _ => 0)

/-- If every inserted gadget has terminal charges matching the edge charge, the charge divergence
    of the inserted graph is the original divergence at old vertices and `0` at gadget vertices. -/
theorem chargeDivergence_insertFamily {W F : E → Type*} [∀ e, Fintype (W e)]
    [∀ e, Fintype (F e)] (G : MultiGraph V E) (K : ∀ e, TwoTerminal (W e) (F e))
    (charge : E → ℤ) (inside : ∀ e, F e → ℤ)
    (boundary : ∀ e (v : Bool ⊕ W e),
      chargeDivergence (K e) (inside e) v = terminalCharge (charge e) v)
    (w : V ⊕ Σ e, W e) :
    chargeDivergence (G.insertFamily K) (fun e => inside e.1 e.2) w =
      w.elim (chargeDivergence G charge) (fun _ => 0) := by
  have occurrence (e : E) :
      (∑ f : F e,
        (chargeAt (G.insertFamilyVertex e ((K e).src f)) w (inside e f) -
         chargeAt (G.insertFamilyVertex e ((K e).dst f)) w (inside e f))) =
      chargeAt (Sum.inl (G.src e)) w (charge e) -
        chargeAt (Sum.inl (G.dst e)) w (charge e) := by
    have expanded :=
      chargeDivergence_map (K e) (inside e) (G.insertFamilyVertex e) w
    conv_lhs at expanded => simp only [chargeDivergence, Function.comp_apply]
    rw [expanded, Fintype.sum_sum_type]
    simp only [boundary, insertFamilyVertex, Fintype.sum_bool, ite_self,
      Finset.sum_const_zero, add_zero, chargeAt, terminalCharge, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> omega
  unfold chargeDivergence
  rw [Fintype.sum_sigma]
  simp only [insertFamily, occurrence]
  cases w <;> simp [chargeAt]

/-- An incidence equivalence that matches the charges preserves the charge divergence. -/
theorem chargeDivergence_incidenceEquiv {V' E' : Type*} [Fintype E']
    {G : MultiGraph V E} {H : MultiGraph V' E'} (e : IncidenceEquiv G H)
    (charge : E → ℤ) (charge' : E' → ℤ) (read : ∀ i, charge' (e.edge i) = charge i)
    (v : V) : chargeDivergence H charge' (e.vertex v) = chargeDivergence G charge v := by
  unfold chargeDivergence
  symm
  apply Fintype.sum_equiv e.edge
  intro i
  simp only [e.src_eq, e.dst_eq, e.vertex.apply_eq_iff_eq, read, chargeAt]

end PlanarHom.MultiGraph
