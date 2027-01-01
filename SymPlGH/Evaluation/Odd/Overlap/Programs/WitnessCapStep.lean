module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessStepCaps

/-!
# The cap steps are positive cap steps

The proof of Theorem 15.22 (at step `j` the next two legs are permuted to the front and the
positive reduced operator `M_z` is taken there, which verifies the trace condition of the cap rule
(Lemmas 12.7 and 12.8) with the ordinary trace in the permuted coordinates; the norm, the Gram kernel and
the next squared norm are code tensors, by two independently controlled copies for the kernel and the
positive pairing for every closure; the cap rule then gives the next witness, Section 15), and Lemma 15.21.

* `capMat_oneNonzeroValue`: the trace kernel of the reduced operators has one nonzero value. It is the
  kernel test with equal corners, a pin evaluation up to a scalar; its powers are pin evaluations, so
  its diagonal operator has finitely many rays of powers, and the powers rule applies
  (`Matching.oneNonzeroValue_of_powers`).
* `capStep`: the cap at the site `j` is a positive cap step. Equality of reduced operators of supported
  tuples is the support of the kernel test (`positiveTest_iff`), so it is preserved with that support.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved CapBlocks Matrix
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.States
open SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-- The trace of the product of two cap matrices is the complex image of the kernel function. -/
theorem trace_capMat_eq_kernFn (hK : KernelIdentityStatement) (hC : CommutationStatement)
    (homog : Doubling.Homogeneous (compSp K spinors)) {j : ℕ} (hj : j < x.val.1.length)
    (a b : Fin x.val.1.length → Fin (labelCount m)) :
    (capMat K spinors c0 x j a * capMat K spinors c0 x j b).trace =
      K.E.complexEmbedding (kernFn K spinors c0 x hj (Fin.append a b)) := by
  rw [trace_capMat K spinors c0 x hK hC homog hj, kernFn_append]
  split_ifs <;> simp

/-- **(R1) for the reduced operators of a cap.** -/
theorem capMat_oneNonzeroValue (hK : KernelIdentityStatement) (hC : CommutationStatement)
    (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hsp : C.SpinorsActual spinors) {j : ℕ} (hj : j < x.val.1.length) :
    OneNonzeroValue fun a b => (capMat K spinors c0 x j a * capMat K spinors c0 x j b).trace := by
  classical
  have homog := compSp_homogeneous K spinors hres hpin hsp
  let G : (Fin x.val.1.length → Fin (labelCount m)) × (Fin x.val.1.length → Fin (labelCount m)) → K.E.K :=
    fun zw => kernFn K spinors c0 x hj (Fin.append zw.1 zw.2)
  let app : (Fin x.val.1.length → Fin (labelCount m)) × (Fin x.val.1.length → Fin (labelCount m)) →
      (Fin (x.val.1.length + x.val.1.length) → Fin (labelCount m)) := fun zw => Fin.append zw.1 zw.2
  have hfin : Frames.FinitePowerRays (diagonal fun zw : (Fin x.val.1.length → Fin (labelCount m)) ×
      (Fin x.val.1.length → Fin (labelCount m)) =>
        (capMat K spinors c0 x j zw.1 * capMat K spinors c0 x j zw.2).trace) := by
    have e : (fun zw : (Fin x.val.1.length → Fin (labelCount m)) × (Fin x.val.1.length → Fin (labelCount m)) =>
        (capMat K spinors c0 x j zw.1 * capMat K spinors c0 x j zw.2).trace) =
        fun zw => K.E.complexEmbedding (G zw) := by
      funext zw
      exact trace_capMat_eq_kernFn K spinors c0 x hK hC homog hj zw.1 zw.2
    rw [e]
    refine finitePowerRays_of_family K.E.complexEmbedding G
      ((fun f => f ∘ app) '' pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι)
        (x.val.1.length + x.val.1.length))
      (rays_comp_finite app _ (recordFamily_finite hq _)) fun k => ?_
    by_cases h0 : ∀ v, kernFn K spinors c0 x hj v = 0
    · refine ⟨1, one_ne_zero, fun _ => 0 * 1, pinFunctions_smul ((recordFamily hq).one _) 0, ?_⟩
      funext zw
      simp [G, h0]
    · push Not at h0
      obtain ⟨v₀, hv₀⟩ := h0
      refine ⟨K.conjE (kernFn K spinors c0 x hj v₀) ^ (k + 1), pow_ne_zero _ ((map_ne_zero _).mpr hv₀),
        fun v => (kernFn K spinors c0 x hj v * K.conjE (kernFn K spinors c0 x hj v₀)) ^ (k + 1),
        pinFunctions_pow hq (kernFn_mem K spinors c0 x hres hpin hq hsp hj v₀) k, ?_⟩
      funext zw
      simp only [Function.comp, G, app, mul_pow]
      ring
  obtain ⟨c, hc⟩ := Matching.oneNonzeroValue_of_powers
    (fun a b => (capMat K spinors c0 x j a * capMat K spinors c0 x j b).trace)
    (fun a b => (capMat_isGram K spinors c0 x j a).trace_mul_nonneg (capMat_isGram K spinors c0 x j b)) hfin
  exact ⟨c, hc⟩

/-- A ternary operation applied to appended tuples is the append of the tuplewise operations. -/
theorem append_tupleTernary {n : ℕ} {D : Type} (op : D → D → D → D) (a b c a' b' c' : Fin n → D) :
    (fun i => op (Fin.append a a' i) (Fin.append b b' i) (Fin.append c c' i)) =
      Fin.append (tupleTernaryOperation op a b c) (tupleTernaryOperation op a' b' c') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, tupleTernaryOperation]
  · simp only [Fin.append_right, tupleTernaryOperation]

/-- **A cap step is a positive cap step.** -/
theorem capStep {E : Type} (ebits : BitEncoding E)
    (same : Program (E × (List (Fin (labelCount m)) × List (Fin (labelCount m)))) Bool
      (prodBitEncoding ebits (prodBitEncoding (wordBits (labelCount m)) (wordBits (labelCount m))))
      boolBitEncoding)
    (keep : Program (E × List (Fin (labelCount m))) Bool (prodBitEncoding ebits (wordBits (labelCount m)))
      boolBitEncoding)
    (rr : ℕ) (hrr : Fintype.card (BIdx K.S'.spin) ≤ rr)
    (hK : KernelIdentityStatement) (hC : CommutationStatement)
    (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hsp : C.SpinorsActual spinors)
    {op : Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m)}
    (hmal : IsMalTsev op) (hop : PinPreserving K op) (c : E) {j : ℕ} (hj : j < x.val.1.length)
    (hsame : ∀ a b : Fin x.val.1.length → Fin (labelCount m),
      same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ Same K spinors c0 x (x.val.2.2.length + j) a b)
    (hkeep : ∀ a : Fin x.val.1.length → Fin (labelCount m),
      keep.run (c, List.ofFn a) = true ↔ Pass K spinors c0 x (x.val.2.2.length + j) a) :
    PositiveCapStep ebits same keep rr op c (wSupp K spinors c0 x (x.val.2.2.length + j))
      (Pass K spinors c0 x (x.val.2.2.length + j)) := by
  classical
  have homog := compSp_homogeneous K spinors hres hpin hsp
  have hsupp : ∀ z, wSupp K spinors c0 x (x.val.2.2.length + j) z ↔ capMat K spinors c0 x j z ≠ 0 := fun z =>
    (wSupp_cap K spinors c0 x hC homog hj.le z).trans (capMat_ne_zero_iff K spinors c0 x hj z).symm
  have hpass : ∀ z, Pass K spinors c0 x (x.val.2.2.length + j) z ↔
      K.E.complexEmbedding (normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) (j + 1)) ≠ 0 := by
    intro z
    rw [pass_cap, normLive_iff K spinors c0 x hC homog hj, Ne, Ne, map_eq_zero_iff _ K.E.complexEmbedding.injective]
  have R1 := capMat_oneNonzeroValue K spinors c0 x hK hC hres hpin hq hsp hj
  have hpres : PreservesRelation op (wSupp K spinors c0 x (x.val.2.2.length + j)) :=
    preserves_congr (fun z => (wSupp_cap K spinors c0 x hC homog hj.le z).symm)
      (pres_normSq K spinors c0 x hres hpin hq hsp hC homog hop hj.le)
  have key : ∀ u u', wSupp K spinors c0 x (x.val.2.2.length + j) u →
      wSupp K spinors c0 x (x.val.2.2.length + j) u' →
      (capMat K spinors c0 x j u = capMat K spinors c0 x j u' ↔ kernFn K spinors c0 x hj (Fin.append u u') ≠ 0) := by
    intro u u' hu hu'
    rw [← positiveTest_iff (capMat K spinors c0 x j) (capMat_isGram K spinors c0 x j) R1 ((hsupp u).mp hu)
      ((hsupp u').mp hu'), trace_capMat_eq_kernFn K spinors c0 x hK hC homog hj, Ne, Ne,
      map_eq_zero_iff _ K.E.complexEmbedding.injective]
  refine ⟨BIdx K.S'.spin, inferInstance, inferInstance, capMat K spinors c0 x j, capMat_isGram K spinors c0 x j,
    R1, hsupp, ?passC, hrr, hmal, hpres, ?pres', ?cong, ?cmp, fun a _ => hkeep a⟩
  · intro a b _ _ e
    rw [hpass, hpass, ← diag_capMat K spinors c0 x hj a, ← diag_capMat K spinors c0 x hj b, e]
  · show PreservesRelation op (wSupp K spinors c0 x (x.val.2.2.length + (j + 1)))
    exact preserves_congr (fun z => (wSupp_cap K spinors c0 x hC homog (j := j + 1) hj z).symm)
      (pres_normSq K spinors c0 x hres hpin hq hsp hC homog hop (j := j + 1) hj)
  · intro a b c' a' b' c'' ha hb hc ha' hb' hc' ea eb ec
    have hk := pres_kernFn K spinors c0 x hres hpin hq hsp hop hj _ _ _ ((key a a' ha ha').mp ea)
      ((key b b' hb hb').mp eb) ((key c' c'' hc hc').mp ec)
    rw [append_tupleTernary] at hk
    exact (key _ _ (hpres a b c' ha hb hc) (hpres a' b' c'' ha' hb' hc')).mpr hk
  · intro a b ha hb
    rw [hsame]
    have h1 : ¬ (x.val.2.2.length + j < x.val.2.2.length) := by omega
    simp only [Same, h1, ↓reduceDIte, show x.val.2.2.length + j - x.val.2.2.length = j by omega]
    rw [trace_capMat K spinors c0 x hK hC homog hj]
    unfold KernLive
    constructor
    · rintro ⟨_, hpt, _, hne⟩
      rw [ite_eq_left ((cornerAt_eq_iff_pointAgree K spinors c0 x hj a b).mpr hpt)]
      exact fun h => hne ((map_eq_zero_iff _ K.E.complexEmbedding.injective).mp h)
    · intro h
      split_ifs at h with hab
      · exact ⟨hj, (cornerAt_eq_iff_pointAgree K spinors c0 x hj a b).mp hab, kern_valid spinors K.ι x j hj,
          fun h0 => h (by rw [h0, map_zero])⟩
      · exact absurd rfl h

end Tests

end SymPlGH.Evaluation.Odd.Overlap
