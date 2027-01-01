module

public import SymPlGH.Paper.Witnesses.PinnedIsingFace
public import SymPlGH.Paper.Witnesses.PinnedShoresOfDoubleFP

/-!
# Pinned Ising sums on one face with shores

Section 48, for the evaluation formula with pins in
sorted mode. A pinned plane input carries a shore at every vertex, and the
site rule of a vertex depends on its shore and its degree: `siteL` on the left
shore, `siteR` on the right one. The product over the bits of the pinned Ising
sums is computed in polynomial time (`pinned_ising_one_face_shores`). The machine
of `PinnedIsingFace` reads the shore pairs and takes the site rule of the
shore of each vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge
open scoped BigOperators

/-- The product over the bits of the pinned Ising sums of a pinned plane input
with shores: coupling `κ ν`, a sign at every vertex `v` with
`siteL (deg v) ν` on the left shore and `siteR (deg v) ν` on the right shore,
and at a vertex pinned to the colour `c` the spin fixed to `word c ν`. -/
def pinnedIsingProductShores {K : Type} [Field K] {l r e : ℕ} (κ : Fin e → K)
    (siteL siteR : ℕ → Fin e → Bool) (word : Fin (l + r) → Fin e → Bool)
    (si : PinnedShoreInput l r) : K :=
  ∏ ν, pinnedSiteIsingSum (si.input.graph.toGraph si.input.valid) (κ ν)
    (fun v => (if si.shore v then siteL else siteR)
      ((si.input.graph.toGraph si.input.valid).degree v) ν)
    (fun v => (pinOfList si.input.pins v).map fun c => word c ν)

/-- **Pinned Ising sums on one face with shores**: for a fixed exact field,
couplings, site rules of the two shores periodic in the degree and a word
table, the product of the pinned Ising sums is computed in polynomial time on
pinned plane inputs with shores. -/
def PinnedIsingOneFaceShores : Prop :=
  ∀ (L : ExactFieldPresentation) {l r e : ℕ} (κ : Fin e → L.K) (siteL siteR : ℕ → Fin e → Bool)
    (N : ℕ), 0 < N → (∀ d, siteL d = siteL (d % N)) → (∀ d, siteR d = siteR (d % N)) →
      ∀ word : Fin (l + r) → Fin e → Bool,
        PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedShoreInput (encodeValue L)
          (pinnedIsingProductShores κ siteL siteR word)

/-- The graph code and the pins of a pinned input, read from its bit word. -/
theorem fp_pinnedRaw {q : ℕ} :
    FP (pinnedBits q) rawFace
      (fun input : PinnedFaceInput q => (input.graph.toPlanarHomMixedCode, input.pinPairs)) := by
  have h₀ : Nonempty (Turing.TM2ComputableInPolyTime encodePinnedFaceInput
      rawFace.toFinEncoding.encode
      (fun input : PinnedFaceInput q => (input.graph.toPlanarHomMixedCode, input.pinPairs))) :=
    tm2_pullback pinnedRecord_parse_polytime PinnedFaceInput.record encodePinnedFaceInput_eq_record
      (fun _ => rfl)
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness encodePinnedFaceInput
      encodePinnedFaceInput_injective⟩ h₀
  exact tm2_pullback h₁ id (fun _ => rfl) (fun _ => rfl)

/-- The site rule of the shore of a vertex, read from the shore pairs. -/
def shoreSite {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (ν : Fin e) (pairs : List (ℕ × ℕ))
    (i d : ℕ) : Bool :=
  if sideAt pairs i then siteL d ν else siteR d ν

theorem fp_shoreSite {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (ν : Fin e) (N : ℕ) (hN : 0 < N)
    (hL : ∀ d, siteL d = siteL (d % N)) (hR : ∀ d, siteR d = siteR (d % N)) :
    FP (pinPairBits.list.prod (BitEncoding.nat.prod BitEncoding.unaryNat)) BitEncoding.bool
      (fun p => shoreSite siteL siteR ν p.1 p.2.1 p.2.2) := by
  have hside : FP (pinPairBits.list.prod (BitEncoding.nat.prod BitEncoding.unaryNat))
      BitEncoding.bool (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => decide (sideAt p.1 p.2.1 = true)) :=
    (((fp_fst _ _).pair ((fp_snd _ _).comp (fp_fst _ _))).comp fp_sideAt).congr fun _ => by simp
  have hd : FP (pinPairBits.list.prod (BitEncoding.nat.prod BitEncoding.unaryNat))
      BitEncoding.unaryNat (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) :=
    (fp_snd _ _).comp (fp_snd _ _)
  have hl := hd.comp (fp_periodic (fun d => siteL d ν) N hN fun d => by rw [hL d])
  have hr := hd.comp (fp_periodic (fun d => siteR d ν) N hN fun d => by rw [hR d])
  exact (FP.ite hside hl hr).congr fun _ => rfl

theorem shoreSite_shorePairs {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (ν : Fin e) {n : ℕ}
    (s : Fin n → Bool) (v : Fin n) (d : ℕ) :
    shoreSite siteL siteR ν (shorePairs s) v.val d = (if s v then siteL else siteR) d ν := by
  unfold shoreSite
  rw [sideAt_shorePairs]
  cases s v <;> rfl

/-- **Pinned Ising sums on one face with shores are computed in polynomial
time** (Section 48, sorted mode). -/
theorem pinned_ising_one_face_shores : PinnedIsingOneFaceShores := by
  intro L l r e κ siteL siteR N hN hL hR word
  have : CharZero L.K := Algebra.charZero_of_charZero ℚ L.K
  have hin : FP (shoreBits l r) rawShore (fun si : PinnedShoreInput l r =>
      ((si.input.graph.toPlanarHomMixedCode, si.input.pinPairs), shorePairs si.shore)) :=
    (fp_shoreInput.comp fp_pinnedRaw).pair fp_shorePairs
  have hbit : ∀ ν : Fin e, ∃ F : PinnedShoreInput l r → L.K,
      FP (shoreBits l r) (numberFieldEncoding L.planarHomBasis) F ∧
        ∀ si : PinnedShoreInput l r, F si =
          pinnedSiteIsingSum (si.input.graph.toGraph si.input.valid) (κ ν)
            (fun v => (if si.shore v then siteL else siteR)
              ((si.input.graph.toGraph si.input.valid).degree v) ν)
            (fun v => (pinOfList si.input.pins v).map fun c => word c ν) := by
    intro ν
    obtain ⟨Fs, hFs, hcs⟩ := exists_fp_labelSiteRaw L (![κ ν, 0, 2, -1 / 2] : Fin 4 → L.K)
    have hF := fp_faceBit (wordBit word ν) (fp_wordBit word ν) (shoreSite siteL siteR ν)
      (fp_shoreSite siteL siteR ν N hN hL hR) L Fs hFs
    refine ⟨_, hin.comp hF, fun si => ?_⟩
    have hv := si.input.faceGadget_value (wordBit word ν)
      (shoreSite siteL siteR ν (shorePairs si.shore)) (κ ν)
    rw [pinBits_wordBit] at hv
    have hsites : (fun v => shoreSite siteL siteR ν (shorePairs si.shore) v.val
        ((si.input.graph.toGraph si.input.valid).degree v)) =
        fun v => (if si.shore v then siteL else siteR)
          ((si.input.graph.toGraph si.input.valid).degree v) ν := by
      funext v
      exact shoreSite_shorePairs siteL siteR ν si.shore v _
    rw [hsites] at hv
    rw [hv, ← hcs (si.input.gadgetInput (wordBit word ν)
        (shoreSite siteL siteR ν (shorePairs si.shore)))]
    rfl
  choose F hF hc using hbit
  apply shoreAlgorithm_of_fp L
  refine (fp_finsetProd L.planarHomBasis (shoreBits l r) Finset.univ (fun si ν => F ν si)
    (fun ν _ => hF ν)).congr fun si => ?_
  unfold pinnedIsingProductShores
  exact Finset.prod_congr rfl fun ν _ => hc ν si

end SymPlGH.Paper.Witnesses
