module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordFamily
public import SymPlGH.Evaluation.Odd.Overlap.Programs.SiteKronLaws
public import SymPlGH.Core.MalTsevCompactness

/-!
# Supports and powers of pin-evaluation functions

Theorem 15.22 (the code closure of the finite list for this level has the
hypotheses of Lemma 12.1, also for the auxiliary supports below. In particular one fixed
coordinatewise Mal'tsev operation works simultaneously (Lemma 12.1); the norm, the Gram kernel and the next
squared norm are code tensors, by taking two independently controlled copies for the kernel) and
Lemmas 13.1 and 15.21.

* `preserves_of_mulConj`: an operation preserving the supports of all pin-evaluation functions
  preserves the support of a function whose products with its conjugate entries are such functions.
* `pointEq_mem`: equality of the points of two labels at one type is a pin evaluation (the trace of
  the product of the two pins, `Tr(q_d q_e) = δ_{de} τ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {m : Fin S.types → ℕ}
  {q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]} {P : ActualCollection L S conj}

/-- **The support of a function with pin-evaluation products is preserved.** -/
theorem preserves_of_mulConj (op : Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m))
    (hop : ∀ n (f : (Fin n → Fin (labelCount m)) → L.K), f ∈ pinFunctions P q n →
      PreservesRelation op (fun a => f a ≠ 0))
    {n : ℕ} (F : (Fin n → Fin (labelCount m)) → L.K)
    (h : ∀ z₀, (fun z => F z * conj (F z₀)) ∈ pinFunctions P q n) :
    PreservesRelation op (fun a => F a ≠ 0) := by
  intro a b c ha _ _
  have hc : conj (F a) ≠ 0 := (map_ne_zero conj).mpr ha
  have key : ∀ z, F z ≠ 0 ↔ F z * conj (F a) ≠ 0 := fun z =>
    ⟨fun h => mul_ne_zero h hc, fun h h0 => h (by rw [h0, zero_mul])⟩
  have := hop n _ (h a)
  simp only [key] at *
  exact this _ _ _ ‹_› ‹_› ‹_›

/-- Pin functions are closed under scalar multiplication. -/
theorem pinFunctions_smul {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K} (hf : f ∈ pinFunctions P q n)
    (c : L.K) : (fun z => c * f z) ∈ pinFunctions P q n := by
  obtain ⟨ts, pos, hlen, hrep⟩ := Rep.of_mem_pinFunctions hf
  exact (hrep.smul c).mem_pinFunctions hlen

/-- Pin functions are closed under products. -/
theorem pinFunctions_mul (hq : PinHyp q P) {n : ℕ} {f g : (Fin n → Fin (labelCount m)) → L.K}
    (hf : f ∈ pinFunctions P q n) (hg : g ∈ pinFunctions P q n) :
    (fun z => f z * g z) ∈ pinFunctions P q n :=
  (recordFamily hq).mul hf hg

/-- Pin functions are closed under reindexing the labels. -/
theorem pinFunctions_reindex (hq : PinHyp q P) {n n' : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K}
    (hf : f ∈ pinFunctions P q n) (index : Fin n → Fin n') :
    (fun a => f (a ∘ index)) ∈ pinFunctions P q n' :=
  (recordFamily hq).reindex hf index

/-- Pin functions are closed under positive powers. -/
theorem pinFunctions_pow (hq : PinHyp q P) {n : ℕ} {f : (Fin n → Fin (labelCount m)) → L.K}
    (hf : f ∈ pinFunctions P q n) (k : ℕ) : (fun z => f z ^ (k + 1)) ∈ pinFunctions P q n := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := pinFunctions_mul hq ih hf
    simpa [pow_succ] using this

/-! ### Equality of points as a pin evaluation -/

/-- Evaluating two resolution points at one site by trace and product gives their trace if equal
    and zero otherwise. -/
theorem pair_eval (hq : PinHyp q P) {t : Fin S.types} (d e : Fin (m t)) :
    evalAt (ts := [t, t]) (siteTrace t * siteMul t)
      (siteKron (q t d) (siteKron (q t e) (1 : SiteTensor L S [] []))) =
      if d = e then Pins.tr (q t e) else 0 := by
  unfold evalAt
  have h1 : siteKron (q t e) (1 : SiteTensor L S [] []) = q t e := Pins.kron_one_nil _
  have h2 : siteKron (q t d) (q t e) =
      siteKron (q t d) (1 : SiteTensor L S [t] [t]) * siteKron (1 : SiteTensor L S [] []) (q t e) := by
    rw [KronLaws.siteKron_mul_siteKron, Pins.t_mul_one, Pins.t_one_mul]
  rw [h1, h2, KronLaws.siteKron_nil_left, ← Matrix.mul_assoc]
  erw [Pins.pair_mul (hq.res t)]
  have := Pins.adj_mul_pin (C := P) (hq.res t) d e
  unfold mulT at this
  erw [this]
  split_ifs <;> simp

/-- **Equality of the points of two labels** at a resolved type is a pin evaluation. -/
theorem pointEq_mem (hq : PinHyp q P) {t : Fin S.types} (ht : 0 < m t) {n : ℕ} (i₁ i₂ : Fin n) :
    (fun z : Fin n → Fin (labelCount m) =>
      if pointOf m (z i₁) t ht = pointOf m (z i₂) t ht then (1 : L.K) else 0) ∈ pinFunctions P q n := by
  obtain ⟨τ, hτ⟩ := hq.trc t
  have hτ0 : τ ≠ 0 := by rw [← hτ ⟨0, ht⟩]; exact Pins.tr_ne_zero (hq.res t) _
  refine ⟨[t, t], [i₁, i₂], rfl, siteTrace t * siteMul t, P.comp_mem _ _ (P.mul_mem t) (P.trace_mem t),
    τ⁻¹, fun z => ?_⟩
  change _ = τ⁻¹ * evalAt (ts := [t, t]) (siteTrace t * siteMul t)
    (siteKron (pinVal q t (z i₁)) (siteKron (pinVal q t (z i₂)) (1 : SiteTensor L S [] [])))
  rw [pinVal_live t ht, pinVal_live t ht]
  erw [pair_eval hq]
  rw [hτ]
  dsimp only
  split_ifs
  · field_simp
  · simp

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
