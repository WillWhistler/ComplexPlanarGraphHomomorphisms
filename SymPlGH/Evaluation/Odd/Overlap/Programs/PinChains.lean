module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolutionPins

/-!
# Pin chains and available resolutions

Theorem 15.22 (in the pin convention the constructions range over the union of
all finite chains of such steps, and for every site an available resolution with the largest number
of terms is chosen; each chosen witness uses a finite chain of pins, and finitely many such chains
combine by appending their instructions).

* `PinChain C ι C'`: `C'` is reached from `C` by finitely many steps, each a change of the record field
  along an embedding compatible with the conjugations and the complex embeddings, or the pinning of the
  points of a resolution (`Pins.resolutionCollection`); `ι` is the composite field embedding.
* `Available C t m`: some pin chain from `C` carries a resolution of `t` with `m` terms.
* `PinUnresolved C t`: every available resolution of `t` has at most one term.
* `MaximalResolutions C m r`: a resolution of every type whose number of terms is the largest available.
* `condMarginal`: the one-site marginal of a block density projected at every slot of the block by the
  points `z` of the resolutions (Step 2, "Fullness after conditioning").
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S : SiteAlphabet}

/-- **Pin chains**: finitely many changes of field and pinnings of resolutions. -/
inductive PinChain : {L : ExactFieldPresentation} → {conj : L.K →+* L.K} → ActualCollection L S conj →
    {L' : ExactFieldPresentation} → {conj' : L'.K →+* L'.K} → (L.K →+* L'.K) →
      ActualCollection L' S conj' → Prop
  | refl {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj) :
      PinChain C (RingHom.id L.K) C
  | map {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
      {L' : ExactFieldPresentation} (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
      (hι : ∀ z, ι (conj z) = conj' (ι z))
      (hconj' : ∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z))
      (hemb : ∀ z, L'.complexEmbedding (ι z) = L.complexEmbedding z) :
      PinChain C ι (C.map ι conj' hι hconj')
  | pin {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
      {t : Fin S.types} {m : ℕ} {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) :
      PinChain C (RingHom.id L.K) (Pins.resolutionCollection hr)
  | trans {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
      {L' : ExactFieldPresentation} {conj' : L'.K →+* L'.K} {ι : L.K →+* L'.K}
      {C' : ActualCollection L' S conj'}
      {L'' : ExactFieldPresentation} {conj'' : L''.K →+* L''.K} {κ : L'.K →+* L''.K}
      {C'' : ActualCollection L'' S conj''} :
      PinChain C ι C' → PinChain C' κ C'' → PinChain C (κ.comp ι) C''

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K}

/-- A resolution of `t` with `m` terms is available after some pin chain. -/
def Available (C : ActualCollection L S conj) (t : Fin S.types) (m : ℕ) : Prop :=
  ∃ (L' : ExactFieldPresentation) (conj' : L'.K →+* L'.K) (ι : L.K →+* L'.K)
    (C' : ActualCollection L' S conj') (_ : PinChain C ι C') (r : Fin m → SiteTensor L' S [] [t]),
    IsResolution C' t m r

/-- A site type is **unresolved in the pin convention** when no pin chain carries a resolution of
it with two or more terms. -/
def PinUnresolved (C : ActualCollection L S conj) (t : Fin S.types) : Prop :=
  ∀ m, Available C t m → m ≤ 1

/-- A resolution of every site type with the largest available number of terms. -/
structure MaximalResolutions (C : ActualCollection L S conj) (m : Fin S.types → ℕ)
    (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) : Prop where
  res : ∀ t, IsResolution C t (m t) (r t)
  max : ∀ t m', Available C t m' → m' ≤ m t

/-- The entry `v_{ab}` of a vector of one site. -/
def siteEntry {t : Fin S.types} (v : SiteTensor L S [] [t]) (a b : ℕ) : L.K :=
  if h : a < S.spin t ∧ b < S.spin t then v ((⟨a, h.1⟩, ⟨b, h.2⟩), ()) () else 0

/-- **The conditioned one-site marginal** at the slot `i` of the block `k`, for points `z` of the
resolutions at the slots of the block: the partial trace, over the other slots, of the block density
projected on both sides by `⊗_j r_{z_j}`,
`m_z(s, s') = ∑_{ℓ,ℓ'} ψ(ℓ) conj ψ(ℓ') r_{z_i}(s, ℓ_i) r_{z_i}(ℓ'_i, s') ∏_{j ≠ i} r_{z_j}(ℓ'_j, ℓ_j)`.
It is read without the signs of the graded identification, as `blockMarginal`. -/
def condMarginal (spinors : SpinorList L S) (conj : L.K →+* L.K) {m : Fin S.types → ℕ}
    (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (k : Fin spinors.size)
    (i : Fin (spinors.sites k).length)
    (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])) :
    Matrix (Fin (S.spin (spinors.sites k)[i])) (Fin (S.spin (spinors.sites k)[i])) L.K :=
  Matrix.of fun s s' =>
    ∑ ℓ ∈ blockMarginal.validLists (spinors.sites k), ∑ ℓ' ∈ blockMarginal.validLists (spinors.sites k),
      spinors.coeff k ℓ * conj (spinors.coeff k ℓ') *
        (siteEntry (r _ (z i)) s.val (ℓ.getD i 0) * siteEntry (r _ (z i)) (ℓ'.getD i 0) s'.val) *
        ∏ j ∈ Finset.univ.erase i, siteEntry (r _ (z j)) (ℓ'.getD j 0) (ℓ.getD j 0)

end SymPlGH.Evaluation.Odd.Overlap
