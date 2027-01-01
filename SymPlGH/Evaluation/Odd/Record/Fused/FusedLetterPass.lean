module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrame
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement
public import SymPlGH.Evaluation.Odd.Record.PlacementSource

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fused letters of the datum with the wire identified with words in the wire letters (Section 15)Section

Section 15 (every letter of the charged datum has dimension `q`, so the coordinates of the fused letter of the
shore `s` and of the wire word `[V^∨, V]` are one type, and its passage, nested cup and nested cap are those of the
wire word letter by letter; the fused letters are identified with `[V^∨, V]` by unitaries), Lemma 15.16 (the bundles
have realisable half-passages through `V` and `Vᵛ`, with the source identification), Lemma 15.8 (the
source convention: `W = F(V)` is identified with
`F(V_(R,-1))` through the opening of the source `U`), Lemma 13.19.

* `RecordDatum.permOMap`: the opened map of a matching of the coordinates of two words, the completion of its
  permutation matrix; a bimodule map when the matching carries the passage of one word to that of the other
  (`RecordDatum.obimod_permOMap`), and unitary (`RecordDatum.permOMap_adj_comp`, `RecordDatum.permOMap_comp_adj`).
* At the fused datum with the wire of the left shore adjoined, the fused letter of that shore is the pair
  `l(false, −1) l(false, 1)`, the dual wire letter followed by the wire letter: its coordinates are those of the wire
  word `[wireDual, wire]` (`ResolvedChargedData.fusedWireEquiv`), its passage is the passage of that word
  (`ResolvedChargedData.fusedWire_passage`), and the matching is a unitary bimodule map
  (`ResolvedChargedData.fusedWireIso`).
* At the same datum placed at the Frobenius frame, the fused letter of the right shore is the pair
  `l(true, 1) l(true, −1)`, on the right carriers of grades `N − 1` and one. A source `U` natural from the right
  carrier of grade one to the left one, with its conjugate natural at grade `N − 1`, identifies it with the wire word
  `[wireDual, wire]`: the completion of `U̅ ⊗ U` on the coordinates of the pair
  (`ResolvedChargedData.fusedSourceIso`) is a bimodule map (`ResolvedChargedData.obimod_fusedSourceIso`), unitary
  for a unitary source (`ResolvedChargedData.fusedSourceIso_adj_comp`, `ResolvedChargedData.fusedSourceIso_comp_adj`).
  A natural map of carriers intertwines the passages of the regular frame through them
  (`FrobCodeFamily.Coords.FrameResolution.carrierPass_sum_of_hom`), and natural maps of single letters give a natural
  map of a word of two letters (`wordC_pair_natural`).
* At the new codes of Theorem 13.16 and Lemma 13.19 placed on the local palette, the core and its
  conjugate are natural maps of the
  carriers of grades one and `N − 1` of the family (`FrobNewCodes.Placement.frobSource_family`,
  `FrobNewCodes.Placement.frobSource_dual_family`): the source identifications of the shore matrices for the outer
  codes, the source clause of the placement for the new codes and its conjugate at the mates
  (`FrobNewCodes.Placement.frobSource_dual`, by `FrobCodeFamily.Carrier.Hom.mate`). So are the normalised source
  `U = H / √q` and its conjugate (`FrobNewCodes.Placement.frobSrcU_family`,
  `FrobNewCodes.Placement.frobSrcU_dual_family`), and the identification of the fused letter of the right shore by
  `U` is a bimodule map (`FrobNewCodes.Placement.obimod_fusedSourceIso`) for a reading of `U` in the field of the
  record, such as `ResolvedChargedData.srcUReading` when the field of the presentation holds `√q`
  (`ResolvedChargedData.emb_srcUReading`).
-/

noncomputable section
open SymPlGH.Evaluation.Odd.Record.ExpansionTable (pairDeg pairDegV)
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Maps of carriers natural for the codes of Theorem 13.16 and Lemma 13.19 -/

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **A map of carriers natural for the codes intertwines the blocks of their cables over every word** (Lemma 13.19). -/
theorem Carrier.Hom.cable_block {V : F.Carrier Y} {V' : F.Carrier Y'} {M : Matrix Y' Y ℂ} (h : Carrier.Hom V V' M) :
    ∀ (w : List σ) (a b : F.word w), passageBlock (V'.cable w) a b * M = M * passageBlock (V.cable w) a b
  | [], a, b => by
      have e1 : ∀ (Z : Type) [Fintype Z] [DecidableEq Z], passageBlock (unitCarrierPassage (H := Z)) () () = 1 :=
        fun Z _ _ => by rw [passageBlock_unitCarrierPassage]; simp
      change passageBlock (unitCarrierPassage (H := Y')) () () * M =
        M * passageBlock (unitCarrierPassage (H := Y)) () ()
      rw [e1, e1, Matrix.one_mul, Matrix.mul_one]
  | s :: w, (a, a'), (b, b') => by
      change (passageBlock (V'.pass s) a b * passageBlock (V'.cable w) a' b') * M =
        M * (passageBlock (V.pass s) a b * passageBlock (V.cable w) a' b')
      rw [Matrix.mul_assoc, Carrier.Hom.cable_block h w a' b', ← Matrix.mul_assoc, h s a b, Matrix.mul_assoc]

/-- A multiple of a map of carriers natural for the codes is natural for the codes. -/
theorem Carrier.Hom.smul {V : F.Carrier Y} {V' : F.Carrier Y'} {M : Matrix Y' Y ℂ} (h : Carrier.Hom V V' M) (c : ℂ) :
    Carrier.Hom V V' (c • M) := fun s a b => by
  rw [Matrix.mul_smul, Matrix.smul_mul, h s a b]

/-- **The conjugate of a map of carriers natural for the codes is natural for their mates** (Section 15): the passage
of every code through a mate is the conjugate of its passage through the carrier, with the coordinates of the code
exchanged. -/
theorem Carrier.Hom.mate {V₁ V₁' : F.Carrier Y} {V₂ V₂' : F.Carrier Y'} {M : Matrix Y' Y ℂ}
    (h : Carrier.Hom V₁ V₂ M) (h₁ : V₁'.MateOf V₁ (Equiv.refl _)) (h₂ : V₂'.MateOf V₂ (Equiv.refl _)) :
    Carrier.Hom V₁' V₂' (M.map star) := fun s a b => by
  have hb : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {P P' : F.Carrier Z}, P'.MateOf P (Equiv.refl _) →
      passageBlock (P'.pass s) a b = (passageBlock (P.pass s) b a).map (starRingEnd ℂ) :=
    fun hP => Matrix.ext fun y y' => hP s y a b y'
  rw [hb h₂, hb h₁]
  exact (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (fun A => A.map (starRingEnd ℂ)) (h s b a)).trans Matrix.map_mul)

namespace Coords.FrameResolution

variable {Cd : F.Coords} {k : ℕ} (R : Cd.FrameResolution k)

/-- **A map of carriers natural for the codes intertwines the passages of the regular frame through them** (Lemma 13.19:
`I ⊗ f` is a bimodule map exactly when `c_V (I ⊗ f) = (f ⊗ I) c_Y`), entrywise: `c_{V'} (1 ⊗ M) = (M ⊗ 1) c_V`. -/
theorem carrierPass_sum_of_hom {V : F.Carrier Y} {V' : F.Carrier Y'} {M : Matrix Y' Y ℂ} (h : Carrier.Hom V V' M)
    (y' : Y') (r r' : Fin k) (z : Y) :
    ∑ w, R.carrierPass V' (y', r) (r', w) * M w z = ∑ w, M y' w * R.carrierPass V (w, r) (r', z) := by
  have hb : ∀ A C', ∑ w, Cd.framePass V' (y', A) (C', w) * M w z =
      ∑ w, M y' w * Cd.framePass V (w, A) (C', z) := by
    intro A C'
    have e := congrFun (congrFun (h.cable_block Cd.frameWord A C') y') z
    simp only [Matrix.mul_apply, passageBlock] at e
    exact e
  calc ∑ w, R.carrierPass V' (y', r) (r', w) * M w z
      = ∑ u', ∑ u, star (R.ι u' r) * (∑ w, Cd.framePass V' (y', u') (u, w) * M w z) * R.ι u r' := by
        simp only [carrierPass, passCompress_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ u', ∑ u, star (R.ι u' r) * (∑ w, M y' w * Cd.framePass V (w, u') (u, z)) * R.ι u r' := by
        simp only [hb]
    _ = ∑ w, M y' w * R.carrierPass V (w, r) (r', z) := by
        simp only [carrierPass, passCompress_apply, Finset.sum_mul, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        ring

end Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### The opened map of a matching of coordinates -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The opened map of a matching of the coordinates of two words**: the completion of its permutation matrix. -/
def permOMap {u v : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ WordIdx R.letterDim v) : R.OMap u v :=
  ocomplete laws (Matrix.of fun x y => if x = e y then (1 : L.K) else 0)

/-- **A matching carrying the passage of one word to the passage of the other is a bimodule map.** -/
theorem obimod_permOMap {u v : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ WordIdx R.letterDim v)
    (he : ∀ (a : WordIdx R.letterDim u) (r r' : R.Reg) (b : WordIdx R.letterDim u),
      wordC R.passage v (e a, r) (r', e b) = wordC R.passage u (a, r) (r', b)) :
    R.OBimod laws (permOMap laws e) := by
  refine obimod_ocomplete_of_natural laws _ fun q p => ?_
  rw [wordPassage_c, wordPassage_c]
  change ∑ x, wordC R.passage v q (p.1, x) * (if x = e p.2 then (1 : L.K) else 0) =
    ∑ y, (if q.1 = e y then (1 : L.K) else 0) * wordC R.passage u (y, q.2) p
  have hq : ∀ y, (q.1 = e y) ↔ (e.symm q.1 = y) := fun y => (Equiv.symm_apply_eq e).symm
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, hq, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h := he (e.symm q.1) q.2 p.1 p.2
  rwa [Equiv.apply_symm_apply] at h

/-- The adjoint of the permutation matrix of a bijection of word indices is the permutation matrix of the inverse. -/
theorem adj_permMatrix {u v : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ WordIdx R.letterDim v) :
    R.adj (Matrix.of fun x y => if x = e y then (1 : L.K) else 0) =
      Matrix.of fun y x => if x = e y then (1 : L.K) else 0 := by
  ext y x
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **The opened map of a matching is an isometry.** -/
theorem permOMap_adj_comp {u v : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ WordIdx R.letterDim v) :
    ocomp laws (oadj laws (permOMap laws e)) (permOMap laws e) = oid laws u := by
  rw [permOMap, oadj_ocomplete, ocomp_ocomplete, oid_eq_ocomplete, adj_permMatrix]
  congr 1
  ext y y'
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, e.injective.eq_iff]

/-- **The opened map of a matching is a coisometry.** -/
theorem permOMap_comp_adj {u v : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ WordIdx R.letterDim v) :
    ocomp laws (permOMap laws e) (oadj laws (permOMap laws e)) = oid laws v := by
  rw [permOMap, oadj_ocomplete, ocomp_ocomplete, oid_eq_ocomplete, adj_permMatrix]
  congr 1
  ext x x'
  have hx : ∀ z y, (z = e y) ↔ (e.symm z = y) := fun z y => (Equiv.symm_apply_eq e).symm
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, hx,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, e.symm.injective.eq_iff]
  exact if_congr eq_comm rfl rfl

end RecordDatum

/-! ### The fused letter of the left shore as the wire word -/

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **The coordinates of the fused letter of the left shore are those of the wire word**
`[wireDual, wire]` Section 15: the coordinates of its pair `l(false, −1) l(false, 1)`. -/
def fusedWireEquiv :
    WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin
        2)] ≃
      WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire] :=
  (Equiv.prodPUnit _).trans (X.fusedCoord E 0)

/-- The passage of the datum with the wire through the dual wire letter is the passage of the charged datum through
the dual of the wire letter `l(false, 1)`. -/
theorem adjoinWire_passage_wireDual (x : Fin qP) (t r' : Fin X.base.rdim) (x' : Fin qP) :
    (X.adjoinWireDatum E false).passage RecordDatum.wireDual (x, t) (r', x') =
      X.base.passage (X.base.dual (Charged.dletter period false (pairDegV period false))) (x, t) (r', x') := rfl

/-- The passage of the datum with the wire through the word of the wire letter is the passage of the charged datum
through the word of `l(false, 1)`. -/
theorem adjoinWire_wordC_wire
    (u : WordIdx X.base.letterDim [Charged.dletter period false (pairDegV period false)] × Fin X.base.rdim)
    (v : Fin X.base.rdim × WordIdx X.base.letterDim [Charged.dletter period false (pairDegV period false)]) :
    wordC (X.adjoinWireDatum E false).passage [RecordDatum.wire] u v =
      wordC X.base.passage [Charged.dletter period false (pairDegV period false)] u v := rfl

/-- The passage of the datum with the wire through the fused letter of the left shore is the passage of the charged
datum through its pair `l(false, −1) l(false, 1)`, on the coordinates of the pair. -/
theorem adjoinWire_passage_fused0 (y z : Fin ((X.adjoinWireDatum E false).letterDim
      (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2))))
    (r r' : Fin X.base.rdim) :
    (X.adjoinWireDatum E false).passage (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) (y, r)
        (r', z) =
      wordC X.base.passage
        [Charged.dletter period false (pairDeg period false), Charged.dletter period false (pairDegV period false)]
        (X.fusedCoord E 0 y, r) (r', X.fusedCoord E 0 z) := rfl

/-- **The passage of the fused letter of the left shore is the passage of the wire word** `[wireDual, wire]` (Section
15: its passage is that of the wire word letter by letter), on the matched coordinates: the passage of the fused letter
is the cabled passage of its pair, and the dual wire letter is `l(false, −1)`. -/
theorem fusedWire_passage
    (a b : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 :
        Fin 2)])
    (r r' : Fin (X.adjoinWireDatum E false).rdim) :
    wordC (X.adjoinWireDatum E false).passage [RecordDatum.wireDual, RecordDatum.wire] (X.fusedWireEquiv E a, r)
        (r', X.fusedWireEquiv E b) =
      wordC (X.adjoinWireDatum E false).passage [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)]
        (a, r) (r', b) := by
  have hd : X.base.dual (Charged.dletter period false (pairDegV period false)) =
      Charged.dletter period false (pairDeg period false) :=
    (X.dual_wireLetter false).trans (congrArg _ (ExpansionTable.neg_pairDegV false))
  obtain ⟨y, ⟨⟩⟩ := a
  obtain ⟨z, ⟨⟩⟩ := b
  calc wordC (X.adjoinWireDatum E false).passage [RecordDatum.wireDual, RecordDatum.wire]
        (X.fusedWireEquiv E (y, ()), r) (r', X.fusedWireEquiv E (z, ()))
      = ∑ t, (X.adjoinWireDatum E false).passage RecordDatum.wireDual ((X.fusedCoord E 0 y).1, t)
          (r', (X.fusedCoord E 0 z).1) * wordC (X.adjoinWireDatum E false).passage [RecordDatum.wire]
            ((X.fusedCoord E 0 y).2, r) (t, (X.fusedCoord E 0 z).2) := rfl
    _ = ∑ t, X.base.passage (Charged.dletter period false (pairDeg period false)) ((X.fusedCoord E 0 y).1, t)
          (r', (X.fusedCoord E 0 z).1) * wordC X.base.passage [Charged.dletter period false (pairDegV period false)]
            ((X.fusedCoord E 0 y).2, r) (t, (X.fusedCoord E 0 z).2) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact congrArg₂ (· * ·)
          ((X.adjoinWire_passage_wireDual E _ t r' _).trans
            (congrArg (fun c => X.base.passage c ((X.fusedCoord E 0 y).1, t) (r', (X.fusedCoord E 0 z).1)) hd))
          (X.adjoinWire_wordC_wire E _ _)
    _ = wordC X.base.passage
          [Charged.dletter period false (pairDeg period false), Charged.dletter period false (pairDegV period false)]
          (X.fusedCoord E 0 y, r) (r', X.fusedCoord E 0 z) := rfl
    _ = (X.adjoinWireDatum E false).passage (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) (y, r)
          (r', z) := (X.adjoinWire_passage_fused0 E y z r r').symm
    _ = _ := (ChargedInputData.wordC_singleton _ _ _ _ _ _).symm

variable (laws : (X.adjoinWireDatum E false).Laws)

open RecordDatum (ocomp oadj oid)

/-- **The fused letter of the left shore identified with the wire word** `[wireDual, wire]` Section 15: the
opened map of the matching of their coordinates. -/
def fusedWireIso : (X.adjoinWireDatum E false).OMap [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin
    2)]
    [RecordDatum.wireDual, RecordDatum.wire] :=
  RecordDatum.permOMap laws (X.fusedWireEquiv E)

/-- **The identification of the fused letter of the left shore with the wire word is a bimodule map.** -/
theorem obimod_fusedWireIso : (X.adjoinWireDatum E false).OBimod laws (X.fusedWireIso E laws) :=
  RecordDatum.obimod_permOMap laws (X.fusedWireEquiv E) fun a r r' b => X.fusedWire_passage E a b r r'

/-- **The identification of the fused letter of the left shore with the wire word is an isometry.** -/
theorem fusedWireIso_adj_comp :
    ocomp laws (oadj laws (X.fusedWireIso E laws)) (X.fusedWireIso E laws) =
      oid laws [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)] :=
  RecordDatum.permOMap_adj_comp laws (X.fusedWireEquiv E)

/-- **The identification of the fused letter of the left shore with the wire word is a coisometry.** -/
theorem fusedWireIso_comp_adj :
    ocomp laws (X.fusedWireIso E laws) (oadj laws (X.fusedWireIso E laws)) =
      oid laws [RecordDatum.wireDual, RecordDatum.wire] :=
  RecordDatum.permOMap_comp_adj laws (X.fusedWireEquiv E)

end ResolvedChargedData

/-! ### The fused letter of the right shore as the wire word -/

section FusedSource

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

/-- **Natural maps of single letters give a natural map of a word of two letters**: if `M₁` carries the passage
through `a₁` to that through `b₁` and `M₂` the passage through `a₂` to that through `b₂`, their product carries the
passage through `[a₁, a₂]` to that through `[b₁, b₂]` (Lemma 13.19: successive passages). -/
theorem wordC_pair_natural {n : ℕ} {dim : Fin n → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
    (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) {a₁ a₂ b₁ b₂ : Fin n}
    (M₁ : Matrix (Fin (dim b₁)) (Fin (dim a₁)) 𝕜) (M₂ : Matrix (Fin (dim b₂)) (Fin (dim a₂)) 𝕜)
    (h₁ : ∀ y' r r' z, ∑ w, c b₁ (y', r) (r', w) * M₁ w z = ∑ w, M₁ y' w * c a₁ (w, r) (r', z))
    (h₂ : ∀ y' r r' z, ∑ w, c b₂ (y', r) (r', w) * M₂ w z = ∑ w, M₂ y' w * c a₂ (w, r) (r', z))
    (y₁ : Fin (dim b₁)) (y₂ : Fin (dim b₂)) (r r' : Λ) (z₁ : Fin (dim a₁)) (z₂ : Fin (dim a₂)) :
    ∑ x₁, ∑ x₂, wordC c [b₁, b₂] ((y₁, (y₂, ())), r) (r', (x₁, (x₂, ()))) * (M₁ x₁ z₁ * M₂ x₂ z₂) =
      ∑ w₁, ∑ w₂, (M₁ y₁ w₁ * M₂ y₂ w₂) * wordC c [a₁, a₂] ((w₁, (w₂, ())), r) (r', (z₁, (z₂, ()))) := by
  have hw : ∀ (d₁ d₂ : Fin n) (u₁ : Fin (dim d₁)) (u₂ : Fin (dim d₂)) (v₁ : Fin (dim d₁)) (v₂ : Fin (dim d₂)),
      wordC c [d₁, d₂] ((u₁, (u₂, ())), r) (r', (v₁, (v₂, ()))) =
        ∑ t : Λ, c d₁ (u₁, t) (r', v₁) * c d₂ (u₂, r) (t, v₂) := by
    intro d₁ d₂ u₁ u₂ v₁ v₂
    refine Finset.sum_congr rfl fun t _ => congrArg (c d₁ (u₁, t) (r', v₁) * ·) ?_
    exact ChargedInputData.wordC_singleton c d₂ u₂ r t v₂
  simp only [hw]
  calc ∑ x₁, ∑ x₂, (∑ t, c b₁ (y₁, t) (r', x₁) * c b₂ (y₂, r) (t, x₂)) * (M₁ x₁ z₁ * M₂ x₂ z₂)
      = ∑ x₁, ∑ x₂, ∑ t, (c b₁ (y₁, t) (r', x₁) * M₁ x₁ z₁) * (c b₂ (y₂, r) (t, x₂) * M₂ x₂ z₂) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t, ∑ x₁, ∑ x₂, (c b₁ (y₁, t) (r', x₁) * M₁ x₁ z₁) * (c b₂ (y₂, r) (t, x₂) * M₂ x₂ z₂) :=
        (Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ t, (∑ x₁, c b₁ (y₁, t) (r', x₁) * M₁ x₁ z₁) * (∑ x₂, c b₂ (y₂, r) (t, x₂) * M₂ x₂ z₂) := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ t, (∑ w₁, M₁ y₁ w₁ * c a₁ (w₁, t) (r', z₁)) * (∑ w₂, M₂ y₂ w₂ * c a₂ (w₂, r) (t, z₂)) := by
        simp only [h₁, h₂]
    _ = ∑ t, ∑ w₁, ∑ w₂, (M₁ y₁ w₁ * c a₁ (w₁, t) (r', z₁)) * (M₂ y₂ w₂ * c a₂ (w₂, r) (t, z₂)) := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ w₁, ∑ w₂, ∑ t, (M₁ y₁ w₁ * c a₁ (w₁, t) (r', z₁)) * (M₂ y₂ w₂ * c a₂ (w₂, r) (t, z₂)) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm)
    _ = _ := by
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

private theorem zmodValNegOne (period : ℕ) [NeZero period] : ((-1 : ZMod period)).val = period - 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne period)
  subst hm
  simp [ZMod.val_neg_one]

private theorem zmodValOne (period : ℕ) (hper : 1 < period) : ((1 : ZMod period)).val = 1 := by
  have : Fact (1 < period) := ⟨hper⟩
  exact ZMod.val_one period

private theorem sum_pair_unit {α β : Type} [Fintype α] [Fintype β] {N : Type} [AddCommMonoid N]
    (f : α × (β × Unit) → N) : ∑ x, f x = ∑ a, ∑ b, f (a, (b, ())) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => by simp

private theorem sum_single_unit {α : Type} [Fintype α] {N : Type} [AddCommMonoid N] (f : α × Unit → N) :
    ∑ x, f x = ∑ a, f (a, ()) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by simp

section Source

variable {qP : ℕ} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  (V W : ℕ → F.Carrier (Fin qP))

/-- The carrier of the dual wire letter `l(false, −1)` is the left carrier of grade `N − 1`. -/
theorem frobCharged_false_negOne :
    frobChargedCarrier period V W (Charged.chargeOf period (Charged.dletter period false Degree.negOne)) =
      W (period - 1) := by
  rw [Charged.chargeOf_dletter, Degree.charge_negOne]
  simp only [frobChargedCarrier, Charged.letterEquiv_letter, Bool.false_eq_true, ite_false]
  rw [zmodValNegOne period]

/-- The carrier of the wire letter `l(false, 1)` is the left carrier of grade one. -/
theorem frobCharged_false_one (hper : 1 < period) :
    frobChargedCarrier period V W (Charged.chargeOf period (Charged.dletter period false Degree.one)) = W 1 := by
  rw [Charged.chargeOf_dletter, Degree.charge_one]
  simp only [frobChargedCarrier, Charged.letterEquiv_letter, Bool.false_eq_true, ite_false]
  rw [zmodValOne period hper]

/-- The carrier of the letter `l(true, −1)` is the right carrier of grade one. -/
theorem frobCharged_true_negOne (hper : 1 < period) :
    frobChargedCarrier period V W (Charged.chargeOf period (Charged.dletter period true Degree.negOne)) = V 1 := by
  rw [Charged.chargeOf_dletter, Degree.charge_negOne]
  simp only [frobChargedCarrier, Charged.letterEquiv_letter, ite_true, Charged.grade, neg_neg]
  rw [zmodValOne period hper]

/-- The carrier of the letter `l(true, 1)` is the right carrier of grade `N − 1`. -/
theorem frobCharged_true_one :
    frobChargedCarrier period V W (Charged.chargeOf period (Charged.dletter period true Degree.one)) =
      V (period - 1) := by
  rw [Charged.chargeOf_dletter, Degree.charge_one]
  simp only [frobChargedCarrier, Charged.letterEquiv_letter, ite_true, Charged.grade]
  rw [zmodValNegOne period]

end Source

namespace RecordDatum

variable {L : ExactFieldPresentation} {R' : RecordDatum L}

/-- **A matrix over the field of the record whose complex image is an isometry is an isometry.** -/
theorem adj_mul_eq_one_of_emb (laws : R'.Laws) {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n L.K}
    {Ac : Matrix n n ℂ} (hA : ∀ i j, L.complexEmbedding (A i j) = Ac i j) (hu : Acᴴ * Ac = 1) :
    R'.adj A * A = 1 := by
  ext i j
  apply L.complexEmbedding.injective
  have h := congrFun (congrFun hu i) j
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  rw [Matrix.mul_apply, map_sum]
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, map_mul, laws.conj_embedding, hA,
    starRingEnd_apply]
  rw [h, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **A matrix over the field of the record whose complex image is a coisometry is a coisometry.** -/
theorem mul_adj_eq_one_of_emb (laws : R'.Laws) {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n L.K}
    {Ac : Matrix n n ℂ} (hA : ∀ i j, L.complexEmbedding (A i j) = Ac i j) (hu : Ac * Acᴴ = 1) :
    A * R'.adj A = 1 := by
  ext i j
  apply L.complexEmbedding.injective
  have h := congrFun (congrFun hu i) j
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  rw [Matrix.mul_apply, map_sum]
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, map_mul, laws.conj_embedding, hA,
    starRingEnd_apply]
  rw [h, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **A natural map of the carriers of two charged letters carries the passage through one to the passage through the
other** on the record Lemma 13.19, for a map whose entries lie in the field of the record. -/
theorem base_passage_natural {x x' : Fin (Charged.dLetters period)} {P Q : F.Carrier (Fin qP)}
    (hx : frobChargedCarrier period V W (Charged.chargeOf period x) = P)
    (hx' : frobChargedCarrier period V W (Charged.chargeOf period x') = Q)
    {M : Matrix (Fin qP) (Fin qP) ℂ} (hM : FrobCodeFamily.Carrier.Hom P Q M)
    {ML : Matrix (Fin qP) (Fin qP) X.L.K} (hML : ∀ i j, X.L.complexEmbedding (ML i j) = M i j)
    (y' : Fin qP) (r r' : Fin X.base.rdim) (z : Fin qP) :
    ∑ w, X.base.passage x' (y', r) (r', w) * ML w z = ∑ w, ML y' w * X.base.passage x (w, r) (r', z) := by
  subst hx hx'
  apply X.L.complexEmbedding.injective
  have hl : ∀ w, X.L.complexEmbedding (X.base.passage x' (y', r) (r', w) * ML w z) =
      R.carrierPass (frobChargedCarrier period V W (Charged.chargeOf period x')) (y', r) (r', w) * M w z :=
    fun w => (map_mul _ _ _).trans (congrArg₂ (· * ·) (X.emb_passage_eq x' y' r r' w) (hML w z))
  have hr : ∀ w, X.L.complexEmbedding (ML y' w * X.base.passage x (w, r) (r', z)) =
      M y' w * R.carrierPass (frobChargedCarrier period V W (Charged.chargeOf period x)) (w, r) (r', z) :=
    fun w => (map_mul _ _ _).trans (congrArg₂ (· * ·) (hML y' w) (X.emb_passage_eq x w r r' z))
  rw [map_sum, map_sum, Finset.sum_congr rfl fun w _ => hl w, Finset.sum_congr rfl fun w _ => hr w]
  exact R.carrierPass_sum_of_hom hM y' r r' z

/-- The passage of the datum with the wire through the wire word is the passage of the charged datum through the word
of the dual of `l(false, 1)` and `l(false, 1)`. -/
theorem adjoinWire_wordC_wireWord
    (u : WordIdx X.base.letterDim [X.base.dual (Charged.dletter period false (pairDegV period false)),
      Charged.dletter period false (pairDegV period false)] × Fin X.base.rdim)
    (v : Fin X.base.rdim × WordIdx X.base.letterDim [X.base.dual (Charged.dletter period false
      (pairDegV period false)), Charged.dletter period false (pairDegV period false)]) :
    wordC (X.adjoinWireDatum E false).passage [RecordDatum.wireDual, RecordDatum.wire] u v =
      wordC X.base.passage [X.base.dual (Charged.dletter period false (pairDegV period false)),
        Charged.dletter period false (pairDegV period false)] u v := rfl

/-- The passage of the datum with the wire through the fused letter of the right shore is the passage of the charged
datum through its pair `l(true, 1) l(true, −1)`, on the coordinates of the pair. -/
theorem adjoinWire_passage_fused1 (y z : Fin ((X.adjoinWireDatum E false).letterDim
      (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))))
    (r r' : Fin X.base.rdim) :
    (X.adjoinWireDatum E false).passage (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)) (y, r)
        (r', z) =
      wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
        (X.fusedCoord E 1 y, r) (r', X.fusedCoord E 1 z) := rfl

/-- **The matrix of the source identification of the fused letter of the right shore with the wire word**: the
conjugate source `U̅` from `l(true, 1)` to `l(false, −1)` and the source `U` from `l(true, −1)` to `l(false, 1)`, on the
coordinates of the pair. -/
def fusedSourceMat (UL : Matrix (Fin qP) (Fin qP) X.L.K) :
    Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
      (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin
          2)])
      X.L.K :=
  Matrix.of fun a y => (UL.map (X.adjoinWireDatum E false).conj) a.1 (X.fusedCoord E 1 y.1).1 *
    UL a.2.1 (X.fusedCoord E 1 y.1).2.1

/-- **The fused letter of the right shore identified with the wire word** `[wireDual, wire]` Lemma 15.16: the
completion of the source identification, the conjugate source `U̅` from `l(true, 1)` to the dual wire letter and the
source `U` from `l(true, −1)` to the wire letter. -/
def fusedSourceIso (laws : (X.adjoinWireDatum E false).Laws) (UL : Matrix (Fin qP) (Fin qP) X.L.K) :
    (X.adjoinWireDatum E false).OMap [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]
      [RecordDatum.wireDual, RecordDatum.wire] :=
  RecordDatum.ocomplete laws (X.fusedSourceMat R E UL)

/-- **The identification of the fused letter of the right shore with the wire word is a bimodule
map** (Lemmas 15.8 and 15.16): the source `U` is natural from the right carrier of grade one to the
left one, its conjugate from the right
carrier of grade `N − 1` to the left one, so `U̅ ⊗ U` carries the passage through the pair `l(true, 1) l(true, −1)` to
the passage through the wire word. -/
theorem obimod_fusedSourceIso (laws : (X.adjoinWireDatum E false).Laws) (hper : 1 < period)
    {U : Matrix (Fin qP) (Fin qP) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (V 1) (W 1) U)
    (h₂ : FrobCodeFamily.Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star))
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    (X.adjoinWireDatum E false).OBimod laws (X.fusedSourceIso R E laws UL) := by
  show (X.adjoinWireDatum E false).OBimod laws (RecordDatum.ocomplete laws (X.fusedSourceMat R E UL))
  have hd : X.base.dual (Charged.dletter period false (pairDegV period false)) =
      Charged.dletter period false Degree.negOne :=
    (X.dual_wireLetter false).trans (congrArg _ (ExpansionTable.neg_pairDegV false))
  have hUcL : ∀ i j, X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) i j) = (U.map star) i j :=
    fun i j => (laws.conj_embedding (UL i j)).trans (congrArg (starRingEnd ℂ) (hUL i j))
  have hc₁ := X.base_passage_natural R (frobCharged_true_one V W)
    ((congrArg (fun l => frobChargedCarrier period V W (Charged.chargeOf period l)) hd).trans
      (frobCharged_false_negOne V W)) h₂ hUcL
  have hc₂ := X.base_passage_natural R (frobCharged_true_negOne V W hper) (frobCharged_false_one V W hper) h₁ hUL
  refine RecordDatum.obimod_ocomplete_of_natural laws _ fun q p => ?_
  rw [wordPassage_c, wordPassage_c]
  obtain ⟨⟨a₀, a₁, ⟨⟩⟩, r⟩ := q
  obtain ⟨r', z, ⟨⟩⟩ := p
  have key := wordC_pair_natural X.base.passage _ _ hc₁ hc₂ a₀ a₁ r r' (X.fusedCoord E 1 z).1
    (X.fusedCoord E 1 z).2.1
  calc ∑ x, wordC (fun a => ((X.adjoinWireDatum E false).refPassage laws a).c)
          [RecordDatum.wireDual, RecordDatum.wire] ((a₀, (a₁, ())), r) (r', x) * X.fusedSourceMat R E UL x (z, ())
      = ∑ x₁, ∑ x₂, wordC (fun a => ((X.adjoinWireDatum E false).refPassage laws a).c)
          [RecordDatum.wireDual, RecordDatum.wire] ((a₀, (a₁, ())), r) (r', (x₁, (x₂, ()))) *
            X.fusedSourceMat R E UL (x₁, (x₂, ())) (z, ()) := sum_pair_unit _
    _ = ∑ x₁, ∑ x₂, wordC X.base.passage [X.base.dual (Charged.dletter period false
          (pairDegV period false)), Charged.dletter period false (pairDegV period false)]
            ((a₀, (a₁, ())), r) (r', (x₁, (x₂, ()))) *
            ((UL.map (X.adjoinWireDatum E false).conj) x₁ (X.fusedCoord E 1 z).1 *
              UL x₂ (X.fusedCoord E 1 z).2.1) :=
        Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
          congrArg₂ (· * ·) (X.adjoinWire_wordC_wireWord R E _ _) rfl
    _ = ∑ w₁, ∑ w₂, ((UL.map (X.adjoinWireDatum E false).conj) a₀ w₁ * UL a₁ w₂) *
          wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
            ((w₁, (w₂, ())), r) (r', ((X.fusedCoord E 1 z).1, ((X.fusedCoord E 1 z).2.1, ()))) := key
    _ = ∑ w, ((UL.map (X.adjoinWireDatum E false).conj) a₀ w.1 * UL a₁ w.2.1) *
          wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
            (w, r) (r', X.fusedCoord E 1 z) := Eq.symm (sum_pair_unit _)
    _ = ∑ y₀, ((UL.map (X.adjoinWireDatum E false).conj) a₀ (X.fusedCoord E 1 y₀).1 *
          UL a₁ (X.fusedCoord E 1 y₀).2.1) *
          wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
            (X.fusedCoord E 1 y₀, r) (r', X.fusedCoord E 1 z) :=
        Eq.symm (Equiv.sum_comp (X.fusedCoord E 1) fun w =>
          ((UL.map (X.adjoinWireDatum E false).conj) a₀ w.1 * UL a₁ w.2.1) *
            wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
              (w, r) (r', X.fusedCoord E 1 z))
    _ = ∑ y₀, X.fusedSourceMat R E UL ((a₀, (a₁, ())) : WordIdx _ _) (y₀, ()) *
          (X.adjoinWireDatum E false).passage (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))
            (y₀, r) (r', z) :=
        Finset.sum_congr rfl fun y₀ _ =>
          congrArg₂ (· * ·) rfl (Eq.symm (X.adjoinWire_passage_fused1 R E y₀ z r r'))
    _ = ∑ y₀, X.fusedSourceMat R E UL ((a₀, (a₁, ())) : WordIdx _ _) (y₀, ()) *
          wordC (fun a => ((X.adjoinWireDatum E false).refPassage laws a).c)
            [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)] ((y₀, ()), r) (r', (z, ())) :=
        Finset.sum_congr rfl fun y₀ _ =>
          congrArg₂ (· * ·) rfl (Eq.symm (ChargedInputData.wordC_singleton _ _ _ _ _ _))
    _ = _ := Eq.symm (sum_single_unit _)

/-- The coordinates of the fused letter of the right shore as the coordinates of its pair. -/
def fusedSourceEquiv : WordIdx (X.adjoinWireDatum E false).letterDim
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)] ≃ Fin qP × (Fin qP × Unit) :=
  (Equiv.prodPUnit _).trans (X.fusedCoord E 1)

/-- The coordinates of the wire word `[wireDual, wire]`. -/
def wireWordEquiv : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire] ≃
    Fin qP × (Fin qP × Unit) :=
  Equiv.refl _

/-- **The matrix of the source identification is a reindexed Kronecker product**: the conjugate source on the first
letter and the source on the second, on the coordinates of the pair of the fused letter of the right shore. -/
theorem fusedSourceMat_eq (UL : Matrix (Fin qP) (Fin qP) X.L.K) :
    X.fusedSourceMat R E UL =
      ((UL.map (X.adjoinWireDatum E false).conj) ⊗ₖ (UL ⊗ₖ (1 : Matrix Unit Unit X.L.K))).submatrix
        (X.wireWordEquiv R E) (X.fusedSourceEquiv R E) := by
  ext a y
  obtain ⟨a₀, a₁, ⟨⟩⟩ := a
  obtain ⟨y₀, ⟨⟩⟩ := y
  change (UL.map (X.adjoinWireDatum E false).conj) a₀ (X.fusedCoord E 1 y₀).1 * UL a₁ (X.fusedCoord E 1 y₀).2.1 =
    (UL.map (X.adjoinWireDatum E false).conj) a₀ (X.fusedCoord E 1 y₀).1 *
      (UL a₁ (X.fusedCoord E 1 y₀).2.1 * (1 : Matrix Unit Unit X.L.K) () ())
  rw [Matrix.one_apply_eq, mul_one]

/-- The matrix of the source identification is an isometry for a unitary source. -/
theorem fusedSourceMat_adj_mul (laws : (X.adjoinWireDatum E false).Laws) {U : Matrix (Fin qP) (Fin qP) ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    (X.adjoinWireDatum E false).adj (X.fusedSourceMat R E UL) * X.fusedSourceMat R E UL = 1 := by
  have hUcL : ∀ i j, X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) i j) = (U.map star) i j :=
    fun i j => (laws.conj_embedding (UL i j)).trans (congrArg (starRingEnd ℂ) (hUL i j))
  have hc : (U.map star)ᴴ * U.map star = 1 := by
    ext i j
    have e := congrFun (congrFun hU.1 i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at e ⊢
    have e' := congrArg star e
    rw [star_sum] at e'
    simp only [star_mul', star_star] at e'
    rw [Matrix.one_apply] at e' ⊢
    exact e'.trans (by split_ifs <;> simp)
  have h₁ := RecordDatum.adj_mul_eq_one_of_emb laws hUcL hc
  have h₂ := RecordDatum.adj_mul_eq_one_of_emb laws hUL hU.1
  have hN : (X.adjoinWireDatum E false).adj ((UL.map (X.adjoinWireDatum E false).conj) ⊗ₖ
      (UL ⊗ₖ (1 : Matrix Unit Unit X.L.K))) * ((UL.map (X.adjoinWireDatum E false).conj) ⊗ₖ
      (UL ⊗ₖ (1 : Matrix Unit Unit X.L.K))) = 1 := by
    rw [RecordDatum.adj_kronecker, RecordDatum.adj_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, h₁, h₂, RecordDatum.adj_one, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one]
  rw [fusedSourceMat_eq, RecordDatum.adj_submatrix, Matrix.submatrix_mul_equiv, hN, Matrix.submatrix_one_equiv]

/-- The matrix of the source identification is a coisometry for a unitary source. -/
theorem fusedSourceMat_mul_adj (laws : (X.adjoinWireDatum E false).Laws) {U : Matrix (Fin qP) (Fin qP) ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    X.fusedSourceMat R E UL * (X.adjoinWireDatum E false).adj (X.fusedSourceMat R E UL) = 1 := by
  have hUcL : ∀ i j, X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) i j) = (U.map star) i j :=
    fun i j => (laws.conj_embedding (UL i j)).trans (congrArg (starRingEnd ℂ) (hUL i j))
  have hc : U.map star * (U.map star)ᴴ = 1 := by
    ext i j
    have e := congrFun (congrFun hU.2 i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at e ⊢
    have e' := congrArg star e
    rw [star_sum] at e'
    simp only [star_mul', star_star] at e'
    rw [Matrix.one_apply] at e' ⊢
    exact e'.trans (by split_ifs <;> simp)
  have h₁ := RecordDatum.mul_adj_eq_one_of_emb laws hUcL hc
  have h₂ := RecordDatum.mul_adj_eq_one_of_emb laws hUL hU.2
  have hN : ((UL.map (X.adjoinWireDatum E false).conj) ⊗ₖ (UL ⊗ₖ (1 : Matrix Unit Unit X.L.K))) *
      (X.adjoinWireDatum E false).adj ((UL.map (X.adjoinWireDatum E false).conj) ⊗ₖ
        (UL ⊗ₖ (1 : Matrix Unit Unit X.L.K))) = 1 := by
    rw [RecordDatum.adj_kronecker, RecordDatum.adj_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, h₁, h₂, RecordDatum.adj_one, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one]
  rw [fusedSourceMat_eq, RecordDatum.adj_submatrix, Matrix.submatrix_mul_equiv, hN, Matrix.submatrix_one_equiv]

/-- **The identification of the fused letter of the right shore with the wire word is an isometry**, for a unitary
source. -/
theorem fusedSourceIso_adj_comp (laws : (X.adjoinWireDatum E false).Laws) {U : Matrix (Fin qP) (Fin qP) ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    RecordDatum.ocomp laws (RecordDatum.oadj laws (X.fusedSourceIso R E laws UL)) (X.fusedSourceIso R E laws UL) =
      RecordDatum.oid laws [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)] := by
  show RecordDatum.ocomp laws (RecordDatum.oadj laws (RecordDatum.ocomplete laws (X.fusedSourceMat R E UL)))
    (RecordDatum.ocomplete laws (X.fusedSourceMat R E UL)) = RecordDatum.ocomplete laws 1
  rw [RecordDatum.oadj_ocomplete, RecordDatum.ocomp_ocomplete, X.fusedSourceMat_adj_mul R E laws hU hUL]

/-- **The identification of the fused letter of the right shore with the wire word is a coisometry**, for a unitary
source. -/
theorem fusedSourceIso_comp_adj (laws : (X.adjoinWireDatum E false).Laws) {U : Matrix (Fin qP) (Fin qP) ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    RecordDatum.ocomp laws (X.fusedSourceIso R E laws UL) (RecordDatum.oadj laws (X.fusedSourceIso R E laws UL)) =
      RecordDatum.oid laws [RecordDatum.wireDual, RecordDatum.wire] := by
  show RecordDatum.ocomp laws (RecordDatum.ocomplete laws (X.fusedSourceMat R E UL))
    (RecordDatum.oadj laws (RecordDatum.ocomplete laws (X.fusedSourceMat R E UL))) = RecordDatum.ocomplete laws 1
  rw [RecordDatum.oadj_ocomplete, RecordDatum.ocomp_ocomplete, X.fusedSourceMat_mul_adj R E laws hU hUL]

end ResolvedChargedData

end FusedSource

/-! ### The source identification at the new codes of Theorem 13.16 and Lemma 13.19 -/

section Producers

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {N : FrobNewCodes S}

/-- **The source identification at the dual grade** at the new codes of Theorem 13.16 and Lemma 13.19: the
conjugate core intertwines the passages of the new codes through the right and the left carriers of grade `N − 1`, the
mates of those of grade one. -/
theorem FrobNewCodes.Placement.frobSource_dual (Np : N.Placement) (hper : 1 < period) :
    FrobCodeFamily.Carrier.Hom (N.passV' (period - 1)) (N.passW' (period - 1)) ((core D.presentation).map star) := by
  have h1 := Charged.isKeptGrade_one period hper
  have hd := Charged.KeptGrade.dual_one period hper
  have hv : (N.passV' (period - 1)).MateOf (N.passV' 1) (Equiv.refl _) := by
    rw [N.passV'_kept ⟨1, h1⟩, show N.passV' (period - 1) = N.passV ⟨period - 1, Charged.isKeptGrade_sub_one period⟩
      from N.passV'_kept ⟨period - 1, Charged.isKeptGrade_sub_one period⟩, ← hd]
    exact N.mateV ⟨1, h1⟩
  have hw : (N.passW' (period - 1)).MateOf (N.passW' 1) (Equiv.refl _) := by
    rw [N.passW'_kept ⟨1, h1⟩, show N.passW' (period - 1) = N.passW ⟨period - 1, Charged.isKeptGrade_sub_one period⟩
      from N.passW'_kept ⟨period - 1, Charged.isKeptGrade_sub_one period⟩, ← hd]
    exact N.mateW ⟨1, h1⟩
  exact Np.source.mate hv hw

/-- **The core is a map of the carriers of grade one of the family of Theorem 13.16 and
Lemma 13.19** (Lemmas 15.8 and 15.16): the source identification `srcR1_hom` for the outer codes and
the source clause of the placement for the new
codes, at the kept grade `1`. -/
theorem FrobNewCodes.Placement.frobSource_family (Np : N.Placement) (M : pair.ShoreMatrices C finite S.charts)
    (hper : 1 < period) : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) (core D.presentation) := by
  have h1 := Charged.isKeptGrade_one period hper
  rintro (s | t) a b
  · have h := M.srcR1_hom s a b
    rw [rightR1_eq M, leftL1_eq M] at h
    rw [N.V'_pass_inl ⟨1, h1⟩ s, N.W'_pass_inl ⟨1, h1⟩ s]
    exact h
  · rw [Charged.keptSum_pass_inr N.mixed period _ _ _ _ ⟨1, h1⟩ t,
      Charged.keptSum_pass_inr N.mixed period _ _ _ _ ⟨1, h1⟩ t]
    exact Np.source t a b

/-- **The conjugate core is a map of the carriers of grade `N − 1` of the family of Theorem 13.16 and Lemma 13.19**
(Lemmas 15.8 and 15.16): the source identification `srcRv_hom` for the outer codes and `frobSource_dual` for the new
codes. -/
theorem FrobNewCodes.Placement.frobSource_dual_family (Np : N.Placement) (M : pair.ShoreMatrices C finite S.charts)
    (hper : 1 < period) :
    FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) ((core D.presentation).map star) := by
  have h1 := Charged.isKeptGrade_sub_one period
  rintro (s | t) a b
  · have h := M.srcRv_hom s a b
    rw [rightRv_eq M, leftLv_eq M] at h
    rw [N.V'_pass_inl ⟨period - 1, h1⟩ s, N.W'_pass_inl ⟨period - 1, h1⟩ s]
    exact h
  · rw [Charged.keptSum_pass_inr N.mixed period _ _ _ _ ⟨period - 1, h1⟩ t,
      Charged.keptSum_pass_inr N.mixed period _ _ _ _ ⟨period - 1, h1⟩ t]
    exact Np.frobSource_dual hper t a b

/-- **The normalised source `U = H / √q` is a map of the carriers of grade one of the family of
Theorem 13.16 and Lemma 13.19**
(Lemma 15.8). -/
theorem FrobNewCodes.Placement.frobSrcU_family (Np : N.Placement) (M : pair.ShoreMatrices C finite S.charts)
    (hper : 1 < period) : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) (OddSupportPair.ShoreMatrices.srcU D) :=
  (Np.frobSource_family M hper).smul (hadamardClassScale (Fin q))

/-- **The conjugate normalised source is a map of the carriers of grade `N − 1` of the family of
Theorem 13.16 and Lemma 13.19**
(Lemma 15.8). -/
theorem FrobNewCodes.Placement.frobSrcU_dual_family (Np : N.Placement) (M : pair.ShoreMatrices C finite S.charts)
    (hper : 1 < period) : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1))
      ((OddSupportPair.ShoreMatrices.srcU D).map star) := by
  have hmap : (OddSupportPair.ShoreMatrices.srcU D).map star =
      hadamardClassScale (Fin q) • (core D.presentation).map star := by
    change (hadamardClassScale (Fin q) • core D.presentation).map star = _
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul,
      star_mul', hadamardClassScale_adjoint]
  rw [hmap]
  exact (Np.frobSource_dual_family M hper).smul _

/-- **The normalised source read in the field of the record** (Section 15): for a root `t = √q` in the field of the
presentation, the entries `ι(t⁻¹ B a b)`. -/
def ResolvedChargedData.srcUReading {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd) (t : D.presentation.field.K) :
    Matrix (Fin q) (Fin q) X.L.K :=
  Matrix.of fun i j => X.ι (t⁻¹ * D.presentation.block i j)

/-- **The reading of the normalised source has the normalised source as its complex image.** -/
theorem ResolvedChargedData.emb_srcUReading {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd) {t : D.presentation.field.K}
    (ht : D.presentation.field.complexEmbedding t = balancedCopyScale q) (i j : Fin q) :
    X.L.complexEmbedding (X.srcUReading t i j) = OddSupportPair.ShoreMatrices.srcU D i j := by
  rw [ResolvedChargedData.srcUReading, Matrix.of_apply, X.hι, map_mul, map_inv₀, ht]
  change _ = hadamardClassScale (Fin q) * D.presentation.field.complexEmbedding (D.presentation.block i j)
  unfold hadamardClassScale balancedCopyScale
  rw [Fintype.card_fin, Complex.ofReal_inv]

/-- **The identification of the fused letter of the right shore with the wire word by the normalised source is a
bimodule map** at the new codes of Theorem 13.16 and Lemma 13.19 placed on the local palette (Lemmas 15.8 and 15.16),
for a reading `UL` of the normalised source in the field of the record (`ResolvedChargedData.srcUReading`). -/
theorem FrobNewCodes.Placement.obimod_fusedSourceIso (Np : N.Placement) (M : pair.ShoreMatrices C finite S.charts)
    {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k) {letterSort : Fin (2 * period) → Bool ⊕ N.τ}
    {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period N.V' N.W'))
      letterSort (pointReaders R.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (laws : (X.adjoinWireDatum E false).Laws) (hper : 1 < period)
    {UL : Matrix (Fin q) (Fin q) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j) :
    (X.adjoinWireDatum E false).OBimod laws (X.fusedSourceIso R E laws UL) :=
  X.obimod_fusedSourceIso R E laws hper (Np.frobSrcU_family M hper) (Np.frobSrcU_dual_family M hper) hUL

end Producers

end SymPlGH.Evaluation.Odd.Record
