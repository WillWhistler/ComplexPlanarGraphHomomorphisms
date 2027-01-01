module

public import SymPlGH.Evaluation.Odd.Record.ChargedSlotTies
public import SymPlGH.Evaluation.Odd.Record.LegsX.ExtendedReaders
public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes

/-!
# The ties of the member frame at the fused datum

Section 13 and Lemma 15.17
(the pairs `V^v V` fused into letters), Lemma 15.17 (the readers of a pair), Lemma 15.19.

The fused datum of charged input data on a resolved frame (`ResolvedChargedData.fusedDatum`: the pairs
`l(s, 1) l(s, −1)` of the leg expansion fused into two letters, read by the readers of `E : ExtendedReaders X`) is the
fused datum of the data on the resolved frame of a slot resolution (`ChargedInputData.fusedDatum`). At the fused
datum of charged input data over a code family every tie of `SlotTies` holds (`ChargedInputData.fusedSlotTies`):

* the unit, the product and the root are those of the charged datum, since the fusion keeps the reference;
* the passage of the datum through a fused letter is the cable of the passages through the two letters of its pair
  (`fuse_passage_apply`), so it is the compressed passage through the tensor carrier of the pair
  (`wordPassage_tie`), read on the coordinates of the fused letter (`CodeFamily.Carrier.ofEquiv`,
  `CodeFamily.compPass_ofEquiv`);
* the reader of a fused letter at the slot `i` is the opened action reader `Σ_x R(h_{i,x}) ⊗ ρ_x` of the
  projections of `E`, which is `Σ_c z_{c, slotPlace(s, i)} ⊗ ρ'_c` with `ρ'_c` the projection of the point `c` when
  `c` is a point of the sort of the letter and zero otherwise (`actionReader_slotIdem`, `projPts`).

The slot action of the fused datum is that of the charged datum (`fusedSlotActionTie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **A carrier read on new coordinates**: every code passes `Y'` as it passes `Y` through `e`. -/
def Carrier.ofEquiv (e : Y' ≃ Y) (P : F.Carrier Y) : F.Carrier Y' where
  pass s := reindexCarrierPassage e (P.pass s)
  unitary s := (checkerboard_reindexCarrier e (P.magic s)).unitary
  magic s := checkerboard_reindexCarrier e (P.magic s)
  braid s t := probeHalfBraid_reindexCarrier e (P.braid s t)

/-- The passage of a reindexed carrier is the reindexed passage. -/
theorem Carrier.ofEquiv_pass (e : Y' ≃ Y) (P : F.Carrier Y) (s : σ) :
    (P.ofEquiv e).pass s = reindexCarrierPassage e (P.pass s) := rfl

/-- The blocks of a cable of passages read on new coordinates are the blocks read on the old ones. -/
theorem cableBlocks_reindexCarrier {k : ℕ} {C : Fin k → Type} (e : Y' ≃ Y)
    (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ) (a c : ∀ i, C i) :
    cableBlocks (fun i => reindexCarrierPassage e (P i)) a c = (cableBlocks P a c).submatrix e e := by
  let φ := Matrix.reindexRingEquiv ℂ e.symm
  change (List.ofFn fun i => passageBlock (reindexCarrierPassage e (P i)) (a i) (c i)).prod =
    φ ((List.ofFn fun i => passageBlock (P i) (a i) (c i)).prod)
  rw [map_list_prod, List.map_ofFn]
  rfl

variable (F)

/-- **The compressed passage through a carrier read on new coordinates** is the compressed passage read on them. -/
theorem compPass_ofEquiv (e : Y' ≃ Y) (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) :
    F.compPass (P.ofEquiv e) sort ι =
      (F.compPass P sort ι).submatrix (e.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr e) := by
  have h1 : F.framePassage (P.ofEquiv e) sort =
      (F.framePassage P sort).submatrix (e.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr e) := by
    ext ⟨u, a⟩ ⟨c, v⟩
    change cableBlocks (fun i => reindexCarrierPassage e (P.pass (sort i))) a c u v =
      cableBlocks (fun i => P.pass (sort i)) a c (e u) (e v)
    rw [cableBlocks_reindexCarrier]
    rfl
  have h2 : ((1 : Matrix Y' Y' ℂ) ⊗ₖ ιᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ).submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := by
    ext ⟨u, a⟩ ⟨v, b⟩
    simp [Matrix.one_apply, e.injective.eq_iff]
  have h3 : (ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) =
      (ι ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix ((Equiv.refl _).prodCongr e) ((Equiv.refl _).prodCongr e) := by
    ext ⟨u, a⟩ ⟨v, b⟩
    simp [Matrix.one_apply, e.injective.eq_iff]
  change ((1 : Matrix Y' Y' ℂ) ⊗ₖ ιᴴ) * F.framePassage (P.ofEquiv e) sort * (ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) =
    (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * F.framePassage P sort * (ι ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
      (e.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr e)
  rw [h1, h2, h3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- The compressed passage of a reindexed carrier is the compressed passage of the carrier at the reindexed points. -/
theorem compPass_ofEquiv_apply (e : Y' ≃ Y) (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (y'' : Y') (r r' : Fin k) (y : Y') :
    F.compPass (P.ofEquiv e) sort ι (y'', r) (r', y) = F.compPass P sort ι (e y'', r) (r', e y) := by
  rw [compPass_ofEquiv]
  rfl

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Points

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The projections of a code on a carrier, on all points**: the projection of a point of the sort of the code,
zero at the points of the other sorts. -/
def projPts {s : σ} (proj : F.X s → Matrix Y Y ℂ) (c : F.Pt) : Matrix Y Y ℂ :=
  ∑ x : F.X s, if c = ⟨s, x⟩ then proj x else 0

/-- The projection at a point of its own sort is the projection of the point. -/
theorem projPts_self {s : σ} (proj : F.X s → Matrix Y Y ℂ) (x : F.X s) : projPts proj ⟨s, x⟩ = proj x := by
  unfold projPts
  rw [Finset.sum_eq_single x (fun x' _ hx' => ite_eq_right_iff.mpr fun h =>
    absurd (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm hx') (fun h => absurd (Finset.mem_univ x) h)]
  exact ite_eq_left_iff.mpr fun h => absurd rfl h

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

end Points

variable {qP : ℕ} {Pr : SymPlGH.TwoSorted.Presentation qP qP} {Rp : SymPlGH.TwoSorted.ResiduePalette Pr}

namespace ResolvedChargedData

variable {D : SymPlGH.TwoSorted.FramedProductData Pr Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ]
  [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **The fused datum with the rotations of its coupons** (Lemmas 15.17 and 15.18): the pairs of the leg expansion
fused into two letters read by the readers of `E`. -/
abbrev fusedDatum : RecordDatum X.L :=
  (X.fusedSys E.srt E.rs E.readerL).bendDatum (X.fused_dual_dualSys E.srt E.rs E.readerL)

/-- The coordinates of a fused letter as those of its pair. -/
abbrev fusedCoord (j : Fin 2) :
    Fin ((X.fusedDatum E).letterDim j) ≃ WordIdx X.base.letterDim (X.pairOf j) :=
  (X.pairGroupingSys E.srt E.rs E.readerL).fuseData.coord j

end ResolvedChargedData

namespace ChargedInputData

variable {D : SymPlGH.TwoSorted.FramedProductData Pr Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ]
  [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (E : X.ExtendedReaders)

/-- **The fused datum with the rotations of its coupons** (Lemmas 15.17 and 15.18): the pairs of the leg expansion
fused into two letters read by the readers of `E`. -/
abbrev fusedDatum : RecordDatum X.L := X.toResolved.fusedDatum E.toResolved

/-- The coordinates of a fused letter as those of its pair. -/
abbrev fusedCoord (j : Fin 2) :
    Fin ((X.fusedDatum E).letterDim j) ≃ WordIdx X.base.letterDim (X.pairOf j) :=
  X.toResolved.fusedCoord E.toResolved j

/-- **The carrier of a fused letter**: the tensor carrier of the two letters of its pair, read on the coordinates of
the fused letter (Lemmas 13.19 and 15.17). -/
def fusedCarrier (j : Fin 2) : F.Carrier (Fin ((X.fusedDatum E).letterDim j)) :=
  (wordCarrier X.base F (fun a => chargedDCarrier period V W a) (X.pairOf j)).ofEquiv (X.fusedCoord E j)

/-- **The point readers of a fused letter on all points** (Lemma 15.17): the projections of `E` read on the
coordinates of the fused letter, zero at the points of the other sorts. -/
def fusedReaderPts (j : Fin 2) (c : F.Pt) :
    Matrix (Fin ((X.fusedDatum E).letterDim j)) (Fin ((X.fusedDatum E).letterDim j)) ℂ :=
  projPts (fun x => (E.Jproj j x).submatrix (X.fusedCoord E j) (X.fusedCoord E j)) c

/-- The fused reader at a point of its sort is the projection of the extended reader, restricted to the fused
coordinates. -/
theorem fusedReaderPts_self (j : Fin 2) (x : F.X (E.srt j)) :
    X.fusedReaderPts E j ⟨E.srt j, x⟩ = (E.Jproj j x).submatrix (X.fusedCoord E j) (X.fusedCoord E j) :=
  projPts_self _ x

end ChargedInputData

variable {D : SymPlGH.TwoSorted.FramedProductData Pr Rp} {period : ℕ} [NeZero period]
  {pair : SymPlGH.Evaluation.Odd.OddSupportPair
    (SymPlGH.TwoSorted.FramedCyclicPresentation.localPalette D period)}

namespace ChargedSupportInputs

variable (S : ChargedSupportInputs D period pair) (E : S.X.ExtendedReaders)

/-- The fused datum of the charged inputs at a support pair. -/
abbrev fusedDatum : RecordDatum S.X.L := S.X.fusedDatum E

/-- The coordinates of a fused letter of the charged inputs. -/
abbrev fusedCoord (j : Fin 2) :
    Fin ((S.fusedDatum E).letterDim j) ≃ WordIdx S.X.base.letterDim (S.X.pairOf j) :=
  S.X.fusedCoord E j

/-- The carrier of a fused letter of the charged inputs. -/
abbrev fusedCarrier (j : Fin 2) : S.outer.Carrier (Fin ((S.fusedDatum E).letterDim j)) := S.X.fusedCarrier E j

/-- The point readers of a fused letter of the charged inputs. -/
abbrev fusedReaderPts (j : Fin 2) (c : S.outer.Pt) :
    Matrix (Fin ((S.fusedDatum E).letterDim j)) (Fin ((S.fusedDatum E).letterDim j)) ℂ :=
  S.X.fusedReaderPts E j c

end ChargedSupportInputs

end SymPlGH.Evaluation.Odd.Record
