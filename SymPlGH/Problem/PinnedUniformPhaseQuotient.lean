module

public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead

/-!
# The pinned quotient of a phased block of uniform fibres

The source and target ends of an edge read opposite gauges. Each
interior degree kills the corresponding phase. At a boundary pin
the chosen physical representative has phase one. Summing a private
quotient colour therefore gives precisely one common fibre count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators Matrix

variable {n : ℕ} {V E C Q K : Type} [Fintype V] [Fintype E]
    [Fintype C] [Fintype Q] [Field K]

/-- Restricting an inserted strip to fixed phase-one representatives
preserves the quotient tensor times a constant independent of the pins. -/
theorem weightedPinnedGraphValue_of_uniformPhaseFibres
    (G : MultiGraph (Fin n ⊕ V) E)
    (side : Fin n ⊕ V → Bool)
    (source : ∀ e, side (G.src e) = false) (target : ∀ e, side (G.dst e) = true)
    (B : C → C → K) (A : Q → Q → K)
    (classOf : C → Q) (phase : C → K) (scale : K)
    (edge : ∀ x y, B x y = scale * (phase x * A (classOf x) (classOf y) * (phase y)⁻¹))
    (period : ℕ) (roots : ∀ x, phase x ^ period = 1)
    (inner : ∀ v : V, period ∣ G.degree (.inr v))
    (width : ℕ) (fibres : ∀ x : Q, Fintype.card {c : C // classOf c = x} = width)
    (pins : Fin n → C) (pinPhase : ∀ i, phase (pins i) = 1) :
    weightedPinnedGraphValue G B (fun _ _ => 1) Sum.inl pins =
      (scale ^ Fintype.card E * (width : K) ^ Fintype.card V) *
        weightedPinnedGraphValue G A (fun _ _ => 1) Sum.inl (classOf ∘ pins) := by
  rw [weightedPinnedGraphValue_inl,weightedPinnedGraphValue_inl]
  simp only [Finset.prod_const_one,one_mul]
  let Eterm (a : (Fin n ⊕ V) → Q) := ∏ e, A (a (G.src e)) (a (G.dst e))
  let extend (f : V → C) := Sum.elim pins f
  let extended (f : V → Q) := Sum.elim (classOf ∘ pins) f
  let gauge (a : (Fin n ⊕ V) → C) (v : Fin n ⊕ V) :=
    if side v then (phase (a v))⁻¹ else phase (a v)
  have common (x : C) {d : ℕ} (multiple : period ∣ d) : phase x ^ d = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (roots x)).trans multiple)
  have gaugePow (f : V → C) (v : Fin n ⊕ V) :
      (gauge (extend f) v) ^ G.degree v = 1 := by
    rcases v with i | v
    · change (if side (.inl i) then (phase (pins i))⁻¹ else phase (pins i)) ^ _ = 1
      cases side (.inl i) <;> simp [pinPhase]
    · change (if side (.inr v) then (phase (f v))⁻¹ else phase (f v)) ^ _ = 1
      cases side (.inr v) <;> simp [inv_pow,common (f v) (inner v)]
  have endProducts (f : V → C) :
      (∏ e, gauge (extend f) (G.src e) * gauge (extend f) (G.dst e)) = 1 := by
    have group := PlanarCounting.Statement.MultiGraph.prod_pow_degree
      (⟨G.src,G.dst⟩ : PlanarCounting.Statement.MultiGraph (Fin n ⊕ V) E) (gauge (extend f))
    change (∏ v, gauge (extend f) v ^ G.degree v) =
      ∏ e, gauge (extend f) (G.src e) * gauge (extend f) (G.dst e) at group
    rw [← group]
    exact Finset.prod_eq_one (fun v _ => gaugePow f v)
  have edgeRead (f : V → C) :
      (∏ e, B (extend f (G.src e)) (extend f (G.dst e))) =
        scale ^ Fintype.card E * Eterm (extended (classOf ∘ f)) := by
    have coord : classOf ∘ extend f = extended (classOf ∘ f) := by
      funext v
      cases v <;> rfl
    have each (e : E) :
        B (extend f (G.src e)) (extend f (G.dst e)) =
          scale * (gauge (extend f) (G.src e) * gauge (extend f) (G.dst e) *
            A (extended (classOf ∘ f) (G.src e)) (extended (classOf ∘ f) (G.dst e))) := by
      rw [edge,← coord]
      simp only [gauge,source,target,Bool.false_eq_true,ite_false,ite_true,Function.comp_apply]
      ring
    simp only [each,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    unfold Eterm
    have ends := endProducts f
    rw [Finset.prod_mul_distrib] at ends
    rw [← mul_assoc,ends,mul_one]
  change (∑ f : V → C, ∏ e, B (extend f (G.src e)) (extend f (G.dst e))) =
    (scale ^ Fintype.card E * (width : K) ^ Fintype.card V) * ∑ f, Eterm (extended f)
  simp only [edgeRead,← Finset.mul_sum]
  rw [mul_assoc]
  apply congrArg (fun x => scale ^ Fintype.card E * x)
  let weight (_ : V) (_ : C) : K := 1
  let outer (f : V → Q) := Eterm (extended f)
  have oneFibre (x : Q) : (∑ c : C, if classOf c = x then (1 : K) else 0) = (width : K) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    exact (Fintype.card_subtype (fun c => classOf c = x)).symm.trans (fibres x)
  calc
    (∑ f : V → C, outer (classOf ∘ f)) =
        ∑ f : V → C, outer (classOf ∘ f) * ∏ v, weight v (f v) := by
      simp [weight]
    _ = ∑ b : V → Q, outer b * ∏ v : V,
        ∑ c : C, if classOf c = b v then weight v c else 0 :=
      TwoSorted.sum_class_fibres classOf weight outer
    _ = _ := by
      simp only [weight,oneFibre,Finset.prod_const,Finset.card_univ,← Finset.sum_mul]
      rw [mul_comm]

end SymPlGH
