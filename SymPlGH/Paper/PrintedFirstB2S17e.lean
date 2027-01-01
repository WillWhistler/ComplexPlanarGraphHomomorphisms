module

public import SymPlGH.Paper.PrintedFirstB2Typed
public import SymPlGH.Paper.PrintedFirstB2OddChart
public import SymPlGH.Paper.PrintedFirstB2OddPassage

/-!
# Lemma 17.7 (the odd wire) as printed

On an ordinary sheet with unit diagonal, scale one and finite type, with an odd residue `r₀` below the
period at which a moment does not vanish, the odd wire is presented on two colour wires by
`ι(e_a) = e_a ⊗ ψ_a` (`probeRefChart`, `ψ_a(a') = S̄(a, a') u(a')` with `u = S W̄(r₀) / (√m ‖W(r₀)‖)`).

* `readFactor`: the entry of `ι` (on a leg of class `1`) or of its conjugate with its factors exchanged
  (on a reversed leg) at the old and the new leg.
* `lemma_17_7_printed`: Lemma 17.7 as printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedFirstB2

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Frames Matrix
open scoped BigOperators Matrix Kronecker

section OddWire

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)

/-- The entry of the odd wire read on a leg of degree class `cls`: `ι(e_a)` at `(a, a')` on a leg of
class `1`, the conjugate of `ι` with its factors exchanged at `(a', a)` on a reversed leg, and `1` on a
neutral leg. -/
def readFactor (r₀ cls : ℕ) (a a' : Fin L.order) : ℂ :=
  if cls = 1 then probeRefChart L hdiag r₀ (a, a') a
  else if cls = L.period - 1 then oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) (a', a) a
  else 1

/-- The scale `√m ‖W(r₀)‖` between the factors of the legs and the entries of the odd wire. -/
abbrev readScale (r₀ : ℕ) : ℂ := (Real.sqrt L.order : ℂ) * probeRefNorm L r₀

theorem star_readScale (r₀ : ℕ) : star (readScale L r₀) = readScale L r₀ := by
  simp only [readScale, probeRefNorm, chartNorm, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem oddFactor_eq (r₀ : ℕ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (a a' : Fin L.order) :
    oddFactor L r₀ a a' = readScale L r₀ * probeRefChart L hdiag r₀ (a, a') a := by
  have hc := probeRefNorm_ne_zero L hW₀
  have hs := sqrt_order_ne_zero L
  simp only [oddFactor, probeRefChart, oddIso, ite_true, probeRefPhi, liftPhi, readScale,
    triangleDataOfLift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

theorem revFactor_eq (r₀ : ℕ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (a a' : Fin L.order) :
    revFactor L r₀ a a' =
      readScale L r₀ * oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) (a', a) a := by
  rw [revFactor, oddFactor_eq L hdiag r₀ hW₀, star_mul', star_readScale]
  simp only [probeRefChart, oddIso, oddDualIso, ite_true, star_mul', star_star]

theorem legFactor_eq (r₀ : ℕ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (cls : ℕ) (a a' : Fin L.order) :
    legFactor L r₀ cls a a' =
      (if cls = 1 ∨ cls = L.period - 1 then readScale L r₀ else 1) * readFactor L hdiag r₀ cls a a' := by
  unfold legFactor readFactor
  by_cases h1 : cls = 1
  · simp only [if_pos h1, if_pos (Or.inl h1 : cls = 1 ∨ cls = L.period - 1), oddFactor_eq L hdiag r₀ hW₀]
  · by_cases h2 : cls = L.period - 1
    · simp only [if_neg h1, if_pos h2, if_pos (Or.inr h2 : cls = 1 ∨ cls = L.period - 1),
        revFactor_eq L hdiag r₀ hW₀]
    · have h3 : ¬ (cls = 1 ∨ cls = L.period - 1) := fun h => h.elim h1 h2
      simp only [if_neg h1, if_neg h2, if_neg h3, one_mul]

/-- The chart of the odd wire is the chart `oddChart` of the moment vector `W(r₀)`. -/
theorem probeRefChart_eq_oddChart (r₀ : ℕ) :
    probeRefChart L hdiag r₀ = oddChart (triangleDataOfLift L hdiag) (fun a => liftMoment L a r₀)
      (chartNorm fun a => liftMoment L a r₀) := by
  ext p x
  simp only [probeRefChart, oddIso, oddChart, Matrix.of_apply, probeRefPhi, liftPhi, chartVec]
  split_ifs
  · congr 1
    change (chartNorm fun a => liftMoment L a r₀)⁻¹ *
        ∑ y, ((Real.sqrt L.order : ℂ))⁻¹ * L.core p.2 y * star (liftMoment L y r₀) =
      ((Real.sqrt L.order : ℂ) * chartNorm fun a => liftMoment L a r₀)⁻¹ *
        ∑ y, L.core p.2 y * star (liftMoment L y r₀)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_inv]
    ring
  · rfl

variable (scale : L.scale = 1) (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

include scale hr₀ hrh₀ hW₀ in
/-- **Lemma 17.7 (the odd wire)**, as printed, on an ordinary sheet with unit diagonal, scale one and
finite type, with an odd residue `r₀` below the period at which a moment does not vanish; `ι` is the
chart of the odd wire on two colour wires.

* `ι` is an isometry.
* Applying `ι` to every leg of class `1` of a typed tensor (a realized class network whose marks have
  degrees of class `0`, `1` or `-1`), and its conjugate to every reversed leg, at new legs `p n` (distinct
  and new), gives a nonzero multiple of a class tensor.
* The projection `ι ι*` is a class map: a multiple of the reading of a diagram of the class library.
* The passage `c` of two colour wires through two colour wires commutes with `ι ι*` on `vec(𝒜′)`
  (`c (E ⊗ ι ι*) = (ι ι* ⊗ E) c`) and restricts to the label wire `K` (`c (P_K ⊗ 1) = (1 ⊗ P_K) c`), so
  that `R = (ι* ⊗ P_K) c (P_K ⊗ ι)` is a passage of `K` through the odd wire, unitary from `K ⊗ X` onto
  `X ⊗ K` (`R* R = P_K ⊗ 1`, `R R* = 1 ⊗ P_K`), which the vector `k₀` passes unchanged:
  `R (k₀ ⊗ y) = y ⊗ k₀`. -/
theorem lemma_17_7_printed_core :
    -- `ι` is an isometry
    (probeRefChart L hdiag r₀)ᴴ * probeRefChart L hdiag r₀ = 1 ∧
    -- typed tensors read through `ι` are nonzero multiples of class tensors
    (∀ (w : List ℕ) (d : ℕ → ℕ) (g : (ℕ → Fin L.order) → ℂ), ClassNet ι L w d g →
      (∀ n ∈ w, d n % L.period = 0 ∨ d n % L.period = 1 ∨ d n % L.period = L.period - 1) →
      ∃ (w' : List ℕ) (p : ℕ → ℕ) (c : ℂ), c ≠ 0 ∧ (∀ n ∈ w, n ∈ w') ∧ (∀ n ∈ w, p n ∉ w) ∧
        (∀ n ∈ w, ∀ m ∈ w, p n = p m → n = m) ∧ (∀ n ∈ w, d n % L.period ≠ 0 → p n ∈ w') ∧
        (fun y => c * (g (namesOf L w' y) *
          (w.map fun n => readFactor L hdiag r₀ (d n % L.period) (namesOf L w' y n)
            (namesOf L w' y (p n))).prod)) ∈ (classLibrary L).values w'.length) ∧
    -- `ι ι*` is a class map
    (∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (.tensor (.letter ()) (.letter ()))
        (.tensor (.letter ()) (.letter ()))) (c : ℂ),
      probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ = c • (libAlphabet (classLibrary L)).read' F) ∧
    -- the passage commutes with `ι ι*` on `vec(𝒜′)` and restricts to the label wire
    (cPP L hdiag frt *
        (pinchChannel (liftAtoms L frt) ⊗ₖ (probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ)) =
      ((probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ) ⊗ₖ pinchChannel (liftAtoms L frt)) *
        cPP L hdiag frt) ∧
    (cPP L hdiag frt * (codePK (liftAtoms L frt) ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order)
        (Fin L.order × Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
          codePK (liftAtoms L frt)) * cPP L hdiag frt) ∧
    -- the restriction: a unitary passage of `K` through the odd wire, which `k₀` passes unchanged
    ((oddLabelPassage L hdiag frt (r₀ := r₀))ᴴ * oddLabelPassage L hdiag frt (r₀ := r₀) =
        codePK (liftAtoms L frt) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ∧
      oddLabelPassage L hdiag frt (r₀ := r₀) * (oddLabelPassage L hdiag frt (r₀ := r₀))ᴴ =
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK (liftAtoms L frt) ∧
      ∀ y : Fin L.order → ℂ, oddLabelPassage L hdiag frt (r₀ := r₀) *ᵥ
          tensorVec (vacVec (liftAtoms L frt)) y = tensorVec y (vacVec (liftAtoms L frt))) := by
  refine ⟨oddIso_isometry _ (probeRefPhi_norm L hW₀), fun w d g H htyped => ?_, ?_,
    odd_label_pass_commutes L hdiag scale frt hr₀ hrh₀ hW₀, odd_label_pass_restricts L hdiag scale frt,
    oddLabelPassage_laws L hdiag scale frt hr₀ hrh₀ hW₀⟩
  · obtain ⟨w', d', p, -, hsub, hnew, hinj, hmem, -, hlib⟩ := ClassNet.typed_reading hdiag hr₀ hrh₀ H htyped
    set e : ℕ → ℂ := fun n => if d n % L.period = 1 ∨ d n % L.period = L.period - 1 then readScale L r₀
      else 1 with he
    have hne : (w.map e).prod ≠ 0 := by
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨n, -, hn⟩ := List.mem_map.mp h0
      simp only [he] at hn
      split_ifs at hn
      · exact mul_ne_zero (sqrt_order_ne_zero L) (probeRefNorm_ne_zero L hW₀) hn
      · exact one_ne_zero hn
    refine ⟨w', p, (w.map e).prod, hne, hsub, hnew, hinj, hmem, ?_⟩
    convert hlib using 1
    funext y
    simp only [legFactor_eq L hdiag r₀ hW₀, List.prod_map_mul]
    ring
  · obtain ⟨F, c, hF⟩ := oddChart_range_placed L hdiag scale hr₀ hrh₀ hW₀
    exact ⟨F, c, by rw [probeRefChart_eq_oddChart]; exact hF⟩

end OddWire

end SymPlGH.Paper.PrintedFirstB2
