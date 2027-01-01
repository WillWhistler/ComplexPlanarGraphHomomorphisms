module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinChains
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolutionMono
public import SymPlGH.Evaluation.Parity.EvenField

/-!
# Laws of pin chains

Theorem 15.22 (pin convention: for every site an available
resolution in the pin convention with the largest number of terms, at most `dim S`; a finite number
of such chains can be combined).

* `IsResolution.transport`, `IsResolution.map`: resolutions under a change of field along which the
  members are actual up to nonzero scalars.
* `PinChain.emb`, `PinChain.conj_comm`, `PinChain.mem`, `PinChain.resolution`: a pin chain preserves
  the complex embeddings and the conjugations and carries members and resolutions.
* `PinChain.replay`, `PinChain.amalgamate`, `Available.of_chain`, `Available.transfer`: two pin
  chains from one collection combine into one.
* `Available.le`: an available resolution of `t` has at most `(dim S_t)²` terms.
* `isResolution_one`, `exists_maximalResolutions`: simultaneous maximal resolutions after one pin
  chain.
* `PinUnresolved.unresolved_map`: a site unresolved in the pin convention is unresolved in every
  overfield whose complex embedding extends that of the record field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix ActualCollection
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S : SiteAlphabet}

section Transport

variable {L L₁ : ExactFieldPresentation}

/-- Mapping the coefficients of site tensors along a ring map commutes with finite sums. -/
theorem siteTensor_map_sum {X Y : List (Fin S.types)} (j : L.K →+* L₁.K) {ι : Type} (s : Finset ι)
    (F : ι → SiteTensor L S X Y) : (∑ d ∈ s, F d).map j = ∑ d ∈ s, (F d).map j := by
  ext y x
  simp [Matrix.sum_apply]

/-- Mapping the coefficients of a site tensor along a ring map maps scalar multiples. -/
theorem siteTensor_map_smul {X Y : List (Fin S.types)} (j : L.K →+* L₁.K) (c : L.K)
    (F : SiteTensor L S X Y) : (c • F).map j = j c • F.map j := by
  ext y x
  simp

/-- Mapping coefficients along a ring map compatible with the conjugations commutes with the site
    adjoint. -/
theorem siteTensor_map_siteAdj {X Y : List (Fin S.types)} {conj : L.K →+* L.K}
    {conj₁ : L₁.K →+* L₁.K} (j : L.K →+* L₁.K) (hj : ∀ z, j (conj z) = conj₁ (j z))
    (F : SiteTensor L S X Y) : (siteAdj conj F).map j = siteAdj conj₁ (F.map j) := by
  ext y x
  simp [siteAdj, hj]

/-- Mapping coefficients along a ring map commutes with composition of site tensors. -/
theorem siteTensor_map_mul {X Y Z : List (Fin S.types)} (j : L.K →+* L₁.K)
    (M : SiteTensor L S Y Z) (N : SiteTensor L S X Y) : (M * N).map j = M.map j * N.map j :=
  Matrix.map_mul

/-- Mapping coefficients along a ring map commutes with matrix multiplication. -/
theorem siteTensor_map_mulT {A B C : Type} [Fintype B] (j : L.K →+* L₁.K)
    (M : Matrix A B L.K) (N : Matrix B C L.K) :
    (mulT (L := L) M N).map j = mulT (L := L₁) (M.map j) (N.map j) :=
  Matrix.map_mul

/-- Mapping coefficients along a field map is injective on site tensors. -/
theorem siteTensor_map_injective {X Y : List (Fin S.types)} (j : L.K →+* L₁.K) :
    Function.Injective (fun F : SiteTensor L S X Y => F.map j) := by
  intro F G h
  ext y x
  exact j.injective (congrFun (congrFun h y) x)

/-- **Transport of a resolution** along a field map under which the members of `C` are actual in
`D` up to nonzero scalars. -/
theorem IsResolution.transport {conj : L.K →+* L.K} {conj₁ : L₁.K →+* L₁.K}
    {C : ActualCollection L S conj} {D : ActualCollection L₁ S conj₁} (j : L.K →+* L₁.K)
    (hj : ∀ z, j (conj z) = conj₁ (j z))
    (hCD : ∀ (X Y : List (Fin S.types)) (f : SiteTensor L S X Y), f ∈ C.actual X Y →
      ∃ a : L₁.K, a ≠ 0 ∧ a • f.map j ∈ D.actual X Y)
    {t : Fin S.types} {m : ℕ} {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) :
    IsResolution D t m (fun d => (r d).map j) where
  ne_zero d h := hr.ne_zero d (siteTensor_map_injective j (by simpa using h))
  idem d := by
    have h := congrArg (fun F : SiteTensor L S [] [t] => F.map j) (hr.idem d)
    rw [siteTensor_map_mulT, map_siteMul, map_siteKron] at h
    exact h
  orth d e hde := by
    have h := congrArg (fun F : SiteTensor L S [] [t] => F.map j) (hr.orth d e hde)
    rw [siteTensor_map_mulT, map_siteMul, map_siteKron, Matrix.map_zero _ (map_zero j)] at h
    exact h
  sum := by
    have h := congrArg (fun F : SiteTensor L S [] [t] => F.map j) hr.sum
    rw [siteTensor_map_sum, map_siteUnit] at h
    exact h
  selfAdj d a b := by
    change j _ = conj₁ (j _)
    rw [hr.selfAdj d a b, hj]
  even d := by
    refine even_of_entry _ fun y x => ?_
    have h := congrArg j (even_entry (r d) (hr.even d) y x)
    simp only [map_mul, sgn_map] at h
    exact h
  spider := by
    obtain ⟨c, hc, h⟩ := hr.spider
    obtain ⟨a, ha, h'⟩ := hCD _ _ _ h
    refine ⟨a * j c, mul_ne_zero ha ((map_ne_zero j).mpr hc), ?_⟩
    have E : (a * j c) • ∑ d, mulT (B := Unit) (siteKron ((r d).map j) ((r d).map j))
        (siteAdj conj₁ ((r d).map j)) =
        a • (c • ∑ d, mulT (B := Unit) (siteKron (r d) (r d)) (siteAdj conj (r d))).map j := by
      rw [siteTensor_map_smul, siteTensor_map_sum, smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [siteTensor_map_mulT, map_siteKron, siteTensor_map_siteAdj j hj]
    rw [E]
    exact h'

/-- **A resolution read in an overfield** is a resolution of the collection read there. -/
theorem IsResolution.map {L' : ExactFieldPresentation} {conj : L.K →+* L.K}
    {C : ActualCollection L S conj} (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (hι : ∀ z, ι (conj z) = conj' (ι z))
    (hconj' : ∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z))
    {t : Fin S.types} {m : ℕ} {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) :
    IsResolution (C.map ι conj' hι hconj') t m (fun d => (r d).map ι) :=
  hr.transport (D := C.map ι conj' hι hconj') ι hι fun _ _ f hf =>
    ⟨1, one_ne_zero, 1, one_ne_zero, f, hf, rfl⟩

/-- A field map preserving the complex embeddings commutes with conjugations compatible with
them. -/
theorem conj_comm_of_emb {conj : L.K →+* L.K} {conj₁ : L₁.K →+* L₁.K} (j : L.K →+* L₁.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    (hconj₁ : ∀ z, L₁.complexEmbedding (conj₁ z) = starRingEnd ℂ (L₁.complexEmbedding z))
    (hj : ∀ z, L₁.complexEmbedding (j z) = L.complexEmbedding z) (z : L.K) :
    j (conj z) = conj₁ (j z) := by
  apply L₁.complexEmbedding.injective
  rw [hj, hconj, hconj₁, hj]

/-- Two field maps preserving the complex embeddings agree. -/
theorem ringHom_eq_of_emb (j j' : L.K →+* L₁.K)
    (hj : ∀ z, L₁.complexEmbedding (j z) = L.complexEmbedding z)
    (hj' : ∀ z, L₁.complexEmbedding (j' z) = L.complexEmbedding z) : j = j' := by
  ext z
  apply L₁.complexEmbedding.injective
  rw [hj, hj']

end Transport

/-! ### Pinned collections under inclusions and changes of field -/

namespace Pins

section PinTransport

variable {L L₁ : ExactFieldPresentation} {conj : L.K →+* L.K} {conj₁ : L₁.K →+* L₁.K}

/-- Mapping coefficients commutes with inserting a pin vector. -/
theorem iota_map (j : L.K →+* L₁.K) {P : List (Fin S.types)} (V : SiteTensor L S [] P)
    (X : List (Fin S.types)) : (iota V X).map j = iota (V.map j) X := by
  unfold iota
  rw [map_siteKron, Matrix.map_one _ (map_zero j) (map_one j)]

/-- **Pinning commutes with a change of field**, up to nonzero scalars. -/
theorem pinned_transport {C : ActualCollection L S conj} {D : ActualCollection L₁ S conj₁}
    (j : L.K →+* L₁.K)
    (hCD : ∀ (X Y : List (Fin S.types)) (f : SiteTensor L S X Y), f ∈ C.actual X Y →
      ∃ a : L₁.K, a ≠ 0 ∧ a • f.map j ∈ D.actual X Y)
    {P : List (Fin S.types)} {V : SiteTensor L S [] P} {V' : SiteTensor L₁ S [] P}
    (h_vv : V.map j = V') (hV : PinData C P V) (hV' : PinData D P V')
    (X Y : List (Fin S.types)) (g : SiteTensor L S X Y) (hg : g ∈ (pinned C hV).actual X Y) :
    ∃ a : L₁.K, a ≠ 0 ∧ a • g.map j ∈ (pinned D hV').actual X Y := by
  obtain ⟨h, hh, rfl⟩ := hg
  obtain ⟨a, ha, hD⟩ := hCD _ _ h hh
  refine ⟨a, ha, a • h.map j, hD, ?_⟩
  rw [siteTensor_map_mul, iota_map, h_vv, Matrix.smul_mul]

/-- Mapping coefficients commutes with forming pin vectors. -/
theorem pinVec_map (j : L.K →+* L₁.K) {t : Fin S.types} {m : ℕ} (r : Fin m → SiteTensor L S [] [t]) :
    ∀ ds : List (Fin m), (pinVec r ds).map j = pinVec (fun d => (r d).map j) ds
  | [] => Matrix.map_one _ (map_zero j) (map_one j)
  | d :: ds => by
    change (siteKron (r d) (pinVec r ds)).map j = siteKron ((r d).map j) (pinVec _ ds)
    rw [map_siteKron, pinVec_map j r ds]

/-- **The collection of a resolution under a change of field**, up to nonzero scalars. -/
theorem resolutionCollection_transport {C : ActualCollection L S conj}
    {D : ActualCollection L₁ S conj₁} (j : L.K →+* L₁.K)
    (hCD : ∀ (X Y : List (Fin S.types)) (f : SiteTensor L S X Y), f ∈ C.actual X Y →
      ∃ a : L₁.K, a ≠ 0 ∧ a • f.map j ∈ D.actual X Y)
    {t : Fin S.types} {m : ℕ} {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r)
    (hr' : IsResolution D t m (fun d => (r d).map j))
    (X Y : List (Fin S.types)) (g : SiteTensor L S X Y)
    (hg : g ∈ (resolutionCollection hr).actual X Y) :
    ∃ a : L₁.K, a ≠ 0 ∧ a • g.map j ∈ (resolutionCollection hr').actual X Y :=
  pinned_transport j hCD (pinVec_map j r _) _ _ X Y g hg

end PinTransport

end Pins

/-! ### Pin chains -/

section Chains

variable {L L' : ExactFieldPresentation} {conj : L.K →+* L.K} {conj' : L'.K →+* L'.K}

/-- **A pin chain preserves the complex embeddings.** -/
theorem PinChain.emb {C : ActualCollection L S conj} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} (h : PinChain C ι C') :
    ∀ z, L'.complexEmbedding (ι z) = L.complexEmbedding z := by
  induction h with
  | refl => exact fun _ => rfl
  | map _ _ _ _ _ hemb => exact hemb
  | pin => exact fun _ => rfl
  | trans _ _ ih₁ ih₂ =>
    intro z
    rw [RingHom.comp_apply, ih₂, ih₁]

/-- **A pin chain commutes with the conjugations.** -/
theorem PinChain.conj_comm {C : ActualCollection L S conj} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} (h : PinChain C ι C') : ∀ z, ι (conj z) = conj' (ι z) :=
  conj_comm_of_emb ι C.conj_embedding C'.conj_embedding h.emb

/-- **A pin chain carries the members**, up to nonzero scalars. -/
theorem PinChain.mem {C : ActualCollection L S conj} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} (h : PinChain C ι C') :
    ∀ (X Y : List (Fin S.types)) (f : SiteTensor L S X Y), f ∈ C.actual X Y →
      ∃ c : L'.K, c ≠ 0 ∧ c • f.map ι ∈ C'.actual X Y := by
  induction h with
  | refl C =>
    intro X Y f hf
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    convert hf
    ext y x
    rfl
  | map C ι conj' hι hconj' _ =>
    intro X Y f hf
    exact ⟨1, one_ne_zero, 1, one_ne_zero, f, hf, rfl⟩
  | pin hr =>
    intro X Y f hf
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    convert Pins.resolutionCollection_of_mem hr hf
    ext y x
    rfl
  | @trans _ _ _ _ _ _ _ _ _ κ _ _ _ ih₁ ih₂ =>
    intro X Y f hf
    obtain ⟨c₁, hc₁, h₁⟩ := ih₁ X Y f hf
    obtain ⟨c₂, hc₂, h₂⟩ := ih₂ X Y _ h₁
    refine ⟨c₂ * κ c₁, mul_ne_zero hc₂ ((map_ne_zero κ).mpr hc₁), ?_⟩
    convert h₂ using 1
    rw [siteTensor_map_smul, smul_smul, Matrix.map_map]
    rfl

/-- **Resolutions are carried along pin chains.** -/
theorem PinChain.resolution {C : ActualCollection L S conj} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} (h : PinChain C ι C') {t : Fin S.types} {m : ℕ}
    {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) :
    IsResolution C' t m (fun d => (r d).map ι) :=
  hr.transport ι h.conj_comm h.mem

/-- **Replaying a pin chain** after a change of field (Theorem 15.22): if the members of `C` are actual in `D` along
`j`, up to nonzero scalars, then a further pin chain from `D` carries the members of the end of
any pin chain from `C`. -/
theorem PinChain.replay {C : ActualCollection L S conj} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} (h : PinChain C ι C') :
    ∀ {L₁ : ExactFieldPresentation} {conj₁ : L₁.K →+* L₁.K} (D : ActualCollection L₁ S conj₁)
      (j : L.K →+* L₁.K), (∀ z, L₁.complexEmbedding (j z) = L.complexEmbedding z) →
      (∀ (X Y : List (Fin S.types)) (f : SiteTensor L S X Y), f ∈ C.actual X Y →
        ∃ a : L₁.K, a ≠ 0 ∧ a • f.map j ∈ D.actual X Y) →
      ∃ (L₃ : ExactFieldPresentation) (conj₃ : L₃.K →+* L₃.K) (D₃ : ActualCollection L₃ S conj₃)
        (μ : L₁.K →+* L₃.K) (κ : L'.K →+* L₃.K),
        PinChain D μ D₃ ∧ (∀ z, L₃.complexEmbedding (κ z) = L'.complexEmbedding z) ∧
        ∀ (X Y : List (Fin S.types)) (f : SiteTensor L' S X Y), f ∈ C'.actual X Y →
          ∃ a : L₃.K, a ≠ 0 ∧ a • f.map κ ∈ D₃.actual X Y := by
  induction h with
  | refl C =>
    intro L₁ conj₁ D j hj hCD
    exact ⟨L₁, conj₁, D, RingHom.id _, j, PinChain.refl D, hj, hCD⟩
  | @map L₀ conj₀ C L₂ ι conj₂ hι hconj₂ hemb =>
    intro L₁ conj₁ D j hj hCD
    obtain ⟨E, ι₁, ι₂, -, conjE, h₁, h₂, -, hcE⟩ :=
      Parity.exists_commonConjugateField L₁ L₂ (A := Empty) Empty.elim (fun a => a.elim)
    have hcE' : ∀ z, E.complexEmbedding (conjE z) = starRingEnd ℂ (E.complexEmbedding z) :=
      fun z => (hcE z).trans (starRingEnd_apply _).symm
    have hι₁ : ∀ z, ι₁.toRingHom (conj₁ z) = conjE (ι₁.toRingHom z) :=
      conj_comm_of_emb ι₁.toRingHom D.conj_embedding hcE' h₁
    have hcomm : ι₂.toRingHom.comp ι = ι₁.toRingHom.comp j :=
      ringHom_eq_of_emb _ _ (fun z => by
        change E.complexEmbedding (ι₂ (ι z)) = _
        rw [h₂, hemb]) (fun z => by
        change E.complexEmbedding (ι₁ (j z)) = _
        rw [h₁, hj])
    refine ⟨E, conjE, D.map ι₁.toRingHom conjE hι₁ hcE', ι₁.toRingHom, ι₂.toRingHom,
      PinChain.map D ι₁.toRingHom conjE hι₁ hcE' h₁, h₂, ?_⟩
    rintro X Y _ ⟨c, hc, f, hf, rfl⟩
    obtain ⟨a, ha, hD⟩ := hCD X Y f hf
    refine ⟨ι₁.toRingHom a, (map_ne_zero _).mpr ha, ι₂.toRingHom c, (map_ne_zero _).mpr hc,
      a • f.map j, hD, ?_⟩
    rw [siteTensor_map_smul, siteTensor_map_smul, smul_smul, smul_smul, Matrix.map_map,
      Matrix.map_map, mul_comm]
    congr 2
    exact congrArg (fun φ : L₀.K →+* E.K => (φ : L₀.K → E.K)) hcomm
  | @pin L₀ conj₀ C t m r hr =>
    intro L₁ conj₁ D j hj hCD
    have hjc := conj_comm_of_emb j C.conj_embedding D.conj_embedding hj
    have hr' := hr.transport j hjc hCD
    exact ⟨L₁, conj₁, Pins.resolutionCollection hr', RingHom.id _, j, PinChain.pin hr', hj,
      Pins.resolutionCollection_transport j hCD hr hr'⟩
  | trans _ _ ih₁ ih₂ =>
    intro L₁ conj₁ D j hj hCD
    obtain ⟨L₃, conj₃, D₃, μ₁, κ₁, ch₁, emb₁, mem₁⟩ := ih₁ D j hj hCD
    obtain ⟨L₄, conj₄, D₄, μ₂, κ₂, ch₂, emb₂, mem₂⟩ := ih₂ D₃ κ₁ emb₁ mem₁
    exact ⟨L₄, conj₄, D₄, μ₂.comp μ₁, κ₂, ch₁.trans ch₂, emb₂, mem₂⟩

/-- **Amalgamation of two pin chains** (Lemma 12.7): the end of the second is carried, up to
nonzero scalars, into a further pin chain from the end of the first, compatibly with the field
maps. -/
theorem PinChain.amalgamate {L₁ L₂ : ExactFieldPresentation} {conj₁ : L₁.K →+* L₁.K}
    {conj₂ : L₂.K →+* L₂.K} {C : ActualCollection L S conj} {ι₁ : L.K →+* L₁.K}
    {ι₂ : L.K →+* L₂.K} {C₁ : ActualCollection L₁ S conj₁} {C₂ : ActualCollection L₂ S conj₂}
    (h₁ : PinChain C ι₁ C₁) (h₂ : PinChain C ι₂ C₂) :
    ∃ (L₃ : ExactFieldPresentation) (conj₃ : L₃.K →+* L₃.K) (C₃ : ActualCollection L₃ S conj₃)
      (κ₁ : L₁.K →+* L₃.K) (κ₂ : L₂.K →+* L₃.K),
      PinChain C₁ κ₁ C₃ ∧
      (∀ (X Y : List (Fin S.types)) (f : SiteTensor L₂ S X Y), f ∈ C₂.actual X Y →
        ∃ c : L₃.K, c ≠ 0 ∧ c • f.map κ₂ ∈ C₃.actual X Y) ∧
      κ₁.comp ι₁ = κ₂.comp ι₂ := by
  obtain ⟨L₃, conj₃, C₃, κ₁, κ₂, ch, emb, mem⟩ := h₂.replay C₁ ι₁ h₁.emb h₁.mem
  refine ⟨L₃, conj₃, C₃, κ₁, κ₂, ch, mem, ringHom_eq_of_emb _ _ (fun z => ?_) (fun z => ?_)⟩
  · rw [RingHom.comp_apply, ch.emb, h₁.emb]
  · rw [RingHom.comp_apply, emb, h₂.emb]

/-- **Availability passes back along a pin chain.** -/
theorem Available.of_chain {C : ActualCollection L S conj} {ι : L.K →+* L'.K}
    {C' : ActualCollection L' S conj'} (h : PinChain C ι C') {t : Fin S.types} {m : ℕ}
    (hav : Available C' t m) : Available C t m := by
  obtain ⟨L'', conj'', κ, C'', h', r, hr⟩ := hav
  exact ⟨L'', conj'', κ.comp ι, C'', h.trans h', r, hr⟩

/-- **A resolution at the end of one pin chain is available from the end of any other.** -/
theorem Available.transfer {L₁ L₂ : ExactFieldPresentation} {conj₁ : L₁.K →+* L₁.K}
    {conj₂ : L₂.K →+* L₂.K} {C : ActualCollection L S conj} {ι₁ : L.K →+* L₁.K}
    {ι₂ : L.K →+* L₂.K} {C₁ : ActualCollection L₁ S conj₁} {C₂ : ActualCollection L₂ S conj₂}
    (h₁ : PinChain C ι₁ C₁) (h₂ : PinChain C ι₂ C₂) {t : Fin S.types} {m : ℕ}
    {r : Fin m → SiteTensor L₂ S [] [t]} (hr : IsResolution C₂ t m r) : Available C₁ t m := by
  obtain ⟨L₃, conj₃, C₃, μ, κ, ch, emb, mem⟩ := h₂.replay C₁ ι₁ h₁.emb h₁.mem
  exact ⟨L₃, conj₃, μ, C₃, ch, _,
    hr.transport κ (conj_comm_of_emb κ C₂.conj_embedding C₃.conj_embedding emb) mem⟩

end Chains

/-! ### The bound, the one-term resolution and maximal resolutions -/

section Maximal

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K}

/-- **The points of a resolution are linearly independent**, so a resolution of `t` has at most
`(dim S_t)²` terms. -/
theorem IsResolution.card_le {C : ActualCollection L S conj} {t : Fin S.types} {m : ℕ}
    {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) :
    m ≤ S.spin t * S.spin t := by
  classical
  let v : Fin m → (SiteIdx S t → L.K) := fun d E => r d (E, ()) ()
  have hli : LinearIndependent L.K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e
    have h0 : ∑ E : SiteIdx S t, conj (r e (E, ()) ()) * (∑ d, g d • v d) E = 0 := by
      rw [hg]
      simp
    have h1 : ∑ E : SiteIdx S t, conj (r e (E, ()) ()) * (∑ d, g d • v d) E =
        ∑ d, g d * Pins.ip (conj := conj) (r e) (r d) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pins.ip, v]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun E _ => ?_
      ring
    rw [h1] at h0
    simp only [Pins.ip_eq hr, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Pins.tr_ne_zero hr e)
  have := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- **The bound of Step 2**: an available resolution of `t` has at most `(dim S_t)²` terms. -/
theorem Available.le {C : ActualCollection L S conj} {t : Fin S.types} {m : ℕ}
    (h : Available C t m) : m ≤ S.spin t * S.spin t := by
  obtain ⟨_, _, _, _, _, _, hr⟩ := h
  exact hr.card_le

/-- The site adjoint of the site unit is the site trace. -/
theorem siteAdj_siteUnit (t : Fin S.types) :
    siteAdj conj (siteUnit t : SiteTensor L S [] [t]) = siteTrace t := by
  ext x y
  change conj (if y.1.1 = y.1.2 then (1 : L.K) else 0) = if y.1.1 = y.1.2 then 1 else 0
  split_ifs <;> simp

/-- **The one-term resolution** of a site of positive dimension: its unit. -/
theorem isResolution_one (C : ActualCollection L S conj) (t : Fin S.types) (ht : 0 < S.spin t) :
    IsResolution C t 1 (fun _ => siteUnit t) where
  ne_zero _ h := by
    have := congrFun (congrFun h ((⟨0, ht⟩, ⟨0, ht⟩), ())) ()
    simp [siteUnit] at this
  idem _ := by
    ext ⟨⟨a, b⟩, ⟨⟩⟩ ⟨⟩
    rw [Pins.mul_kron_apply]
    simp only [Pins.ent, siteUnit, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, eq_comm]
  orth d e hde := absurd (Subsingleton.elim d e) hde
  sum := by simp
  selfAdj _ a b := by
    change (if a = b then (1 : L.K) else 0) = conj (if b = a then 1 else 0)
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, Ne.symm hab]
  even _ := by
    refine even_of_entry _ fun y x => ?_
    change (if y.1.1 = y.1.2 then (1 : L.K) else 0) * _ = _ * (if y.1.1 = y.1.2 then 1 else 0)
    by_cases h : y.1.1 = y.1.2
    · have hp : siteParity S y.1 = 0 := by
        unfold siteParity
        rw [h]
        exact CharTwo.add_self_eq_zero _
      simp [h, hp, wordParity, sgn]
    · simp [h]
  spider := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, Fin.sum_univ_one, siteAdj_siteUnit]
    exact C.comp_mem _ _ (C.trace_mem t) (C.tensor_mem _ _ (C.unit_mem t) (C.unit_mem t))

/-- **The empty resolution** of a site of dimension zero. -/
theorem isResolution_zero (C : ActualCollection L S conj) (t : Fin S.types) (ht : S.spin t = 0) :
    IsResolution C t 0 (fun d => d.elim0) where
  ne_zero d := d.elim0
  idem d := d.elim0
  orth d := d.elim0
  sum := by
    ext y x
    have := y.1.1.isLt
    omega
  selfAdj d := d.elim0
  even d := d.elim0
  spider := by
    refine ⟨1, one_ne_zero, ?_⟩
    have hmem := C.comp_mem _ _ (C.trace_mem t) (C.tensor_mem _ _ (C.unit_mem t) (C.unit_mem t))
    have e : ∀ A B : SiteTensor L S [t] [t, t], A = B := fun A B => by
      ext y x
      have := y.1.1.isLt
      omega
    rw [e (1 • _) (siteKron (siteUnit t : SiteTensor L S [] [t]) (siteUnit t) * siteTrace t)]
    exact hmem

/-- Every site has an available resolution with at most `spin²` points. -/
theorem available_le_exists (C : ActualCollection L S conj) (t : Fin S.types) :
    ∃ m, m ≤ S.spin t * S.spin t ∧ Available C t m := by
  rcases Nat.eq_zero_or_pos (S.spin t) with h | h
  · exact ⟨0, Nat.zero_le _, L, conj, RingHom.id _, C, PinChain.refl C, _, isResolution_zero C t h⟩
  · exact ⟨1, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h.ne' h.ne'), L, conj, RingHom.id _, C,
      PinChain.refl C, _, isResolution_one C t h⟩

/-- Resolutions with the given numbers of terms, for finitely many types at once, at the end of one
pin chain. -/
theorem exists_chain_resolutions (C : ActualCollection L S conj) (M : Fin S.types → ℕ)
    (hM : ∀ t, Available C t (M t)) :
    ∀ ts : List (Fin S.types),
      ∃ (L' : ExactFieldPresentation) (conj' : L'.K →+* L'.K) (ι : L.K →+* L'.K)
        (C' : ActualCollection L' S conj') (_ : PinChain C ι C'),
        ∀ t ∈ ts, ∃ r : Fin (M t) → SiteTensor L' S [] [t], IsResolution C' t (M t) r
  | [] => ⟨L, conj, RingHom.id _, C, PinChain.refl C, by simp⟩
  | t :: ts => by
    obtain ⟨L₁, conj₁, ι₁, C₁, h₁, H⟩ := exists_chain_resolutions C M hM ts
    obtain ⟨L₂, conj₂, ι₂, C₂, h₂, r, hr⟩ := hM t
    obtain ⟨L₃, conj₃, C₃, μ, κ, ch, emb, mem⟩ := h₂.replay C₁ ι₁ h₁.emb h₁.mem
    refine ⟨L₃, conj₃, μ.comp ι₁, C₃, h₁.trans ch, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, hr.transport κ (conj_comm_of_emb κ C₂.conj_embedding C₃.conj_embedding emb) mem⟩
    · obtain ⟨r', hr'⟩ := H u hu
      exact ⟨_, ch.resolution hr'⟩

/-- **Simultaneous maximal resolutions** (Theorem 15.22): after one pin chain, every site type has
a resolution with the largest number of terms available from there. -/
theorem exists_maximalResolutions (C : ActualCollection L S conj) :
    ∃ (L' : ExactFieldPresentation) (conj' : L'.K →+* L'.K) (ι : L.K →+* L'.K)
      (C' : ActualCollection L' S conj') (_ : PinChain C ι C') (m : Fin S.types → ℕ)
      (r : (t : Fin S.types) → Fin (m t) → SiteTensor L' S [] [t]),
      MaximalResolutions C' m r := by
  classical
  let M : Fin S.types → ℕ := fun t => Nat.findGreatest (Available C t) (S.spin t * S.spin t)
  have hM : ∀ t, Available C t (M t) := fun t => by
    obtain ⟨m, hm, hav⟩ := available_le_exists C t
    exact Nat.findGreatest_spec hm hav
  obtain ⟨L', conj', ι, C', h, H⟩ := exists_chain_resolutions C M hM (List.finRange S.types)
  choose r hr using fun t => H t (List.mem_finRange t)
  exact ⟨L', conj', ι, C', h, M, r, ⟨hr, fun t m' hav =>
    Nat.le_findGreatest (hav.of_chain h).le (hav.of_chain h)⟩⟩

end Maximal

/-! ### The terminal case -/

section Terminal

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K}

end Terminal

end SymPlGH.Evaluation.Odd.Overlap
