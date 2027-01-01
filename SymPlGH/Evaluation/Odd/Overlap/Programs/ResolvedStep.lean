module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedLevel
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Recursion

/-!
# Steps 2–3 of (Section 15)

See Section 15.

`resolvedStep_of`: `ResolvedStep` from
* maximal resolutions after a pin chain and the transfer of available resolutions between chains
  (`HypMaximal`, `HypTransfer`),
* the transport of resolutions to an overfield (`HypResMap`),
* equal traces of the points and fullness after conditioning (`HypTrace`, `HypCond`),
* the records as pin evaluations and their support witness (`HypMember`, `HypWitness`).
Every resolved type is resolved at once; the pins of all resolutions are adjoined (`exists_pinAll`);
the corner sites (`ResCorners.exists_corners`) have smaller measure; the compressed spinors are actual
with full marginals; the next level is computed by the hypothesis of the induction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- A resolution in a collection is a resolution in every larger collection. -/
theorem isResolution_of_subset {C D : ActualCollection L S conj} (hCD : ∀ X Y, C.actual X Y ⊆ D.actual X Y)
    {t : Fin S.types} {m : ℕ} {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) :
    IsResolution D t m r where
  ne_zero := hr.ne_zero
  idem := hr.idem
  orth := hr.orth
  sum := hr.sum
  selfAdj := hr.selfAdj
  even := hr.even
  spider := by
    obtain ⟨c, hc, h⟩ := hr.spider
    exact ⟨c, hc, hCD _ _ h⟩

/-- **The pins of all resolutions** adjoined to a collection. -/
theorem exists_pinAll (C : ActualCollection L S conj) {m : Fin S.types → ℕ}
    {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]} (hres : ∀ t, IsResolution C t (m t) (r t)) :
    ∃ D : ActualCollection L S conj, (∀ X Y, C.actual X Y ⊆ D.actual X Y) ∧
      ∀ t d, r t d ∈ D.actual [] [t] := by
  have key : ∀ ts : List (Fin S.types), ∃ D : ActualCollection L S conj,
      (∀ X Y, C.actual X Y ⊆ D.actual X Y) ∧ ∀ t ∈ ts, ∀ d, r t d ∈ D.actual [] [t] := by
    intro ts
    induction ts with
    | nil => exact ⟨C, fun _ _ => le_rfl, by simp⟩
    | cons t ts ih =>
      obtain ⟨D, hCD, hD⟩ := ih
      have hrt := isResolution_of_subset hCD (hres t)
      refine ⟨Pins.resolutionCollection hrt, fun X Y f hf =>
        Pins.resolutionCollection_of_mem hrt (hCD X Y hf), fun t' ht' d => ?_⟩
      rcases List.mem_cons.mp ht' with rfl | h
      · exact Pins.pin_mem hrt d
      · exact Pins.resolutionCollection_of_mem hrt (hD t' h d)
  obtain ⟨D, hCD, hD⟩ := key (List.finRange S.types)
  exact ⟨D, hCD, fun t d => hD t (List.mem_finRange t) d⟩

/-- A pin chain map is compatible with the conjugations. -/
theorem chain_conj {C : ActualCollection L S conj} {L' : ExactFieldPresentation} {conj' : L'.K →+* L'.K}
    {ι : L.K →+* L'.K} {C' : ActualCollection L' S conj'} (h : PinChain C ι C') :
    ∀ z, ι (conj z) = conj' (ι z) := by
  induction h with
  | refl C => intro z; rfl
  | map C ι conj' hι hconj' hemb => exact hι
  | pin hr => intro z; rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    intro z
    simp only [RingHom.comp_apply]
    rw [ih₁, ih₂]

/-- Along a pin chain, every actual map becomes actual up to a nonzero scalar. -/
theorem chain_mem {C : ActualCollection L S conj} {L' : ExactFieldPresentation} {conj' : L'.K →+* L'.K}
    {ι : L.K →+* L'.K} {C' : ActualCollection L' S conj'} (h : PinChain C ι C') :
    ∀ {X Y : List (Fin S.types)} (f : SiteTensor L S X Y), f ∈ C.actual X Y →
      ∃ c : L'.K, c ≠ 0 ∧ c • f.map ι ∈ C'.actual X Y := by
  induction h with
  | refl C =>
    intro X Y f hf
    exact ⟨1, one_ne_zero, by simpa using hf⟩
  | map C ι conj' hι hconj' hemb =>
    intro X Y f hf
    exact ⟨1, one_ne_zero, 1, one_ne_zero, f, hf, rfl⟩
  | pin hr =>
    intro X Y f hf
    exact ⟨1, one_ne_zero, by simpa using Pins.resolutionCollection_of_mem hr hf⟩
  | @trans L₀ conj₀ C₀ L₁ conj₁ ι₁ C₁ L₂ conj₂ κ C₂ h₁ h₂ ih₁ ih₂ =>
    intro X Y f hf
    obtain ⟨c₁, hc₁, h1⟩ := ih₁ f hf
    obtain ⟨c₂, hc₂, h2⟩ := ih₂ _ h1
    refine ⟨c₂ * κ c₁, mul_ne_zero hc₂ ((map_ne_zero κ).mpr hc₁), ?_⟩
    have e : c₂ • (c₁ • f.map ι₁).map κ = (c₂ * κ c₁) • f.map (κ.comp ι₁) := by
      ext y x
      simp [Matrix.map_apply, Matrix.smul_apply, mul_assoc]
    rw [← e]
    exact h2

/-- Full marginals are preserved by mapping coefficients along a compatible ring map. -/
theorem fullMarginals_map {L' : ExactFieldPresentation} (spinors : SpinorList L S) (ι : L.K →+* L'.K)
    (conj' : L'.K →+* L'.K) (hι : ∀ z, ι (conj z) = conj' (ι z)) (h : FullMarginals spinors conj) :
    FullMarginals (spinors.map ι) conj' := by
  intro k j
  obtain ⟨c, hc⟩ := h k j
  refine ⟨ι c, ?_⟩
  have e : blockMarginal (spinors.map ι) conj' k j (S.spin (spinors.sites k)[j]) =
      (blockMarginal spinors conj k j (S.spin (spinors.sites k)[j])).map ι := by
    ext s s'
    unfold blockMarginal
    simp only [Matrix.of_apply, Matrix.map_apply, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun ℓ' _ => ?_
    split_ifs <;> simp [hι]
  change blockMarginal (spinors.map ι) conj' k j (S.spin (spinors.sites k)[j]) = _
  rw [e, hc]
  ext a b
  simp [Matrix.one_apply]
  split_ifs <;> simp

/-! ### The inputs from the pin-chain, fullness and test units -/

/-- Maximal resolutions of every type after a pin chain. -/
def HypMaximal : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} (C : ActualCollection L S conj),
    ∃ (L' : ExactFieldPresentation) (conj' : L'.K →+* L'.K) (ι : L.K →+* L'.K)
      (C' : ActualCollection L' S conj') (_ : PinChain C ι C') (m : Fin S.types → ℕ)
      (r : (t : Fin S.types) → Fin (m t) → SiteTensor L' S [] [t]), MaximalResolutions C' m r

/-- Resolutions available from a collection stay available after a pin chain. -/
def HypTransfer : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {L' : ExactFieldPresentation} {conj' : L'.K →+* L'.K} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} {t : Fin S.types} {k : ℕ},
    PinChain C ι C' → Available C t k → Available C' t k

/-- Resolutions read over an overfield. -/
def HypResMap : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {L' : ExactFieldPresentation} (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (hι : ∀ z, ι (conj z) = conj' (ι z))
    (hconj' : ∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z))
    {t : Fin S.types} {m : ℕ} {r : Fin m → SiteTensor L S [] [t]},
    IsResolution C t m r → IsResolution (C.map ι conj' hι hconj') t m (fun d => (r d).map ι)

/-- The points of a resolution have equal traces (Lemma 15.21). -/
def HypTrace : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {m : Fin S.types → ℕ} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]},
    (∀ t, IsResolution C t (m t) (r t)) → ∀ t, ∃ τ : L.K, ∀ d, Pins.tr (r t d) = τ

/-- Fullness after conditioning. -/
def HypCond : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {m : Fin S.types → ℕ} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]},
    MaximalResolutions C m r → ∀ spinors : SpinorList L S, C.SpinorsActual spinors →
      FullMarginals spinors conj → ∀ (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
        (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])), ∃ c : L.K,
          condMarginal spinors conj r k i z = c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val

/-- The records are pin evaluations. -/
def HypMember : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {m : Fin S.types → ℕ} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
    (K : ResCorners.Corners C m r), (∀ t, IsResolution C t (m t) (r t)) → (∀ t d, r t d ∈ C.actual [] [t]) →
    ∀ (spinors : SpinorList L S), C.SpinorsActual spinors → ∀ (c0 : Fin K.S'.types)
      (x : OverlapInstance (spinors.map K.ι)) (z₀ : Fin x.val.1.length → Fin (labelCount m)),
      (fun z => record K spinors c0 x z * K.conjE (record K spinors c0 x z₀)) ∈
        pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι) x.val.1.length

/-- The support witness of the records. -/
def HypWitness : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {m : Fin S.types → ℕ} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
    (K : ResCorners.Corners C m r) (hres : ∀ t, IsResolution C t (m t) (r t))
    (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (_hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj →
    (∀ (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
      (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])), ∃ c : L.K,
        condMarginal spinors conj r k i z = c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val) →
    ∀ (c0 : Fin K.S'.types),
    (∀ spinors' : SpinorList K.E K.S',
      (ActualCollection.withZero (Corner.cornerCollection (C.map K.ι K.conjE K.hι K.hconjE) K.laws
        (ResCorners.projActual K hres hpin))).SpinorsActual spinors' →
      FullMarginals spinors' K.conjE → Nonempty (OverlapProgram spinors' K.conjE)) →
    ∃ witness : Program (OverlapInstance (spinors.map K.ι)) (List Unit × List (List (Fin (labelCount m))))
        (overlapInstanceBits (spinors.map K.ι)) (physicalTypeSearchSourceEncoding (labelCount m)),
      ∀ x, IsSupportWitness K.E (record K spinors c0 x) (witness.run x)

/-- **The resolution step of Theorem 15.22** from its inputs. -/
theorem resolvedStep_of (hmaxl : HypMaximal) (htr : HypTransfer) (hmap : HypResMap) (htrace : HypTrace)
    (hcondl : HypCond) (hmem : HypMember) (hwit : HypWitness) : ResolvedStep := by
  intro n hbelow L S conj C spinors hsp hfull hn hres0
  obtain ⟨t0, ht0⟩ := hres0
  obtain ⟨L', conj', ι, C', hch, m, r, hmax⟩ := hmaxl C
  have hι := chain_conj hch
  have hsp' : C'.SpinorsActual (spinors.map ι) := by
    intro k
    obtain ⟨c, hc, hm⟩ := hsp k
    obtain ⟨c', hc', hm'⟩ := chain_mem hch _ hm
    refine ⟨c' * ι c, mul_ne_zero hc' ((map_ne_zero ι).mpr hc), ?_⟩
    rw [ActualCollection.densityVector_map spinors ι conj' hι k]
    have e : (c' * ι c) • (densityVector spinors conj k).map ι = c' • (c • densityVector spinors conj k).map ι := by
      ext y x
      simp [Matrix.map_apply, Matrix.smul_apply, mul_assoc]
    rw [e]
    exact hm'
  have hfull' := fullMarginals_map spinors ι conj' hι hfull
  obtain ⟨D, hCD, hpin⟩ := exists_pinAll C' hmax.res
  have hresD : ∀ t, IsResolution D t (m t) (r t) := fun t => isResolution_of_subset hCD (hmax.res t)
  have hspD : D.SpinorsActual (spinors.map ι) := by
    intro k
    obtain ⟨c, hc, hm⟩ := hsp' k
    exact ⟨c, hc, hCD _ _ hm⟩
  obtain ⟨K⟩ := ResCorners.exists_corners D m r hresD
  have hm2 : 2 ≤ m t0 := by
    unfold PinUnresolved at ht0
    obtain ⟨k, hk, hk1⟩ : ∃ k, Available C t0 k ∧ ¬ k ≤ 1 := by
      by_contra hall
      apply ht0
      intro k hk
      by_contra h
      exact hall ⟨k, hk, h⟩
    have := hmax.max t0 k (htr hch hk)
    omega
  let c0 : Fin K.S'.types := K.corner t0 ⟨0, by omega⟩
  have hcond := hcondl hmax (spinors.map ι) hsp' hfull'
  have hlt : siteMeasure K.S' < n := hn ▸ ResCorners.siteMeasure_lt K ⟨t0, hm2⟩
  have hnext : ∀ spinors' : SpinorList K.E K.S',
      (ActualCollection.withZero (Corner.cornerCollection (D.map K.ι K.conjE K.hι K.hconjE) K.laws
        (ResCorners.projActual K hresD hpin))).SpinorsActual spinors' →
      FullMarginals spinors' K.conjE → Nonempty (OverlapProgram spinors' K.conjE) :=
    fun spinors' h1 h2 => hbelow K.conjE _ spinors' h1 h2 hlt
  have next := hnext _ (Compress.compressed_spinorsActual _ K.laws (ResCorners.projActual K hresD hpin) _
      (ActualCollection.spinorsActual_map D (spinors.map ι) hspD K.ι K.conjE K.hι K.hconjE))
    (ResCorners.fullMarginals_compressed K (spinors.map ι) hcond)
  have hq : PinHyp (fun t d => (r t d).map K.ι) (D.map K.ι K.conjE K.hι K.hconjE) :=
    { res := fun t => hmap K.ι K.conjE K.hι K.hconjE (hresD t)
      mem := fun t d => ⟨1, one_ne_zero, r t d, hpin t d, by simp⟩
      trc := htrace fun t => hmap K.ι K.conjE K.hι K.hconjE (hresD t) }
  obtain ⟨w, hw⟩ := hwit K hresD hpin hq (spinors.map ι) hspD hfull' hcond c0 hnext
  obtain ⟨P⟩ := overlapProgram_of_level K hresD (spinors.map ι) c0 hq
    (hmem K hresD hpin (spinors.map ι) hspD c0) w hw next.some
  exact ⟨overlapProgramOfMap spinors conj ι conj' hι P⟩

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
