module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassages
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootScaled
public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordShape
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFusedSig
public import SymPlGH.Evaluation.Odd.Record.RootScalarTerm
public import SymPlGH.Evaluation.Odd.Record.StandardBends
public import SymPlGH.Evaluation.Odd.Record.AvailableRootDatum
public import SymPlGH.Evaluation.Odd.Record.FrameStateAct

/-!
# The frame parts of Lemma 15.19 and the scalar assertion at the root at a fused datum

See Section 15.

For charged input data `X` over a code family `F` at a support pair, with readers `E` of the fused letters, the fused
datum (`ChargedInputData.fusedDatum`: the pairs of the leg expansion fused into two letters) is placed on the local
palette by placement data of its codes (`ChargedInputData.FusedPlacementInputs`): a word and an isometric typed chart
for every code with its identity, unit, COPY product and crossings as members, the passages of the codes through the
charged letters as members, the coactions of the readers of the fused letters as members (Lemma 15.17), the coupons of
the fused datum zero or read on the flat words by palette maps (Theorem 15.22), and the root a minimal nonzero available
projection for the actual elements of the frame (Section 15). The fused letters are placed on the typed words
of their pairs (`FusedPlacementInputs.placement`). From these:

* the frame parts of Lemma 15.19 hold at the fused inputs (`FusedPlacementInputs.frameParts`), by
  `frameParts_of_placement` with the ties of the fused datum (`fusedSlotTies`);
* the scalar assertion at the root holds (`FusedPlacementInputs.rootScalarAt`): the values at the unit of the squares
  of record terms with root insertions are actual (`rootTerm_frameAct_of_leftMul`, the root state being a member up
  to a nonzero factor), and the powers rule applies at the reference of the charged datum, which the fused datum keeps
  (`fusedDatum_rootScalarAt`);
* the physical bends are standard (`fusedInputs_standardBends`).

The scalar assertion at the root of the fused datum (`ResolvedChargedData.fusedDatum_rootScalarAt`, for an actuality
predicate closed under the product of the frame), its standard bends and the coupons read on the flat words
(`ResolvedChargedData.CouponsFlat`, `couponsFlat_of_supportRecord`) hold for charged data on any resolved frame; on a
slot resolution the product of the frame is the compressed product of the code family (`prod_oldFrame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct isometry_submatrix)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

namespace ResolvedChargedData

section Bends

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **The fused leg-expanded charged datum has standard bends** (Section 15): the fused letters have the nested cups
and caps of their pairs. -/
theorem fused_standardBends (srt : Fin 2 → X.base.sorts)
    (reader : ∀ j, Fin (X.base.slots (srt j)) →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K) :
    (X.fused srt reader).StandardBends :=
  RecordDatum.fuse_standardBends _ (RecordDatum.expandAdj_standardBends _
    (RecordDatum.bendDatum_standardBends _ _ X.base_standardBends))

/-- **The fused leg-expanded charged datum with readers on reader systems has standard bends** (Section 15). -/
theorem fused_standardBendsSys (srt : Fin 2 → X.base.sorts) (rs : (j : Fin 2) → ReaderSystem X.base.slots (srt j))
    (reader : ∀ j, Fin (rs j).n →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K) :
    (X.fusedSys srt rs reader).StandardBends :=
  RecordDatum.fuse_standardBends _ (RecordDatum.expandAdj_standardBends _
    (RecordDatum.bendDatum_standardBends _ _ X.base_standardBends))

/-- **The physical bends of the fused inputs with readers on reader systems are standard** (Section 15). -/
theorem fusedInputsSys_standardBends (srt : Fin 2 → X.base.sorts)
    (rs : (j : Fin 2) → ReaderSystem X.base.slots (srt j))
    (reader : ∀ j, Fin (rs j).n →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
    (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws) :
    (X.fusedInputsSys srt rs reader hR).datum.StandardBends :=
  RecordDatum.bendDatum_standardBends _ _ (X.fused_standardBendsSys srt rs reader)

end Bends

end ResolvedChargedData

namespace ChargedInputData

section Bends

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- **The charged datum read in the record field has standard bends** (Section 15). -/
theorem base_standardBends : X.base.StandardBends := X.toResolved.base_standardBends

/-- **The fused leg-expanded charged datum has standard bends** (Section 15): the fused letters have the nested cups
and caps of their pairs. -/
theorem fused_standardBends (srt : Fin 2 → X.base.sorts)
    (reader : ∀ j, Fin (X.base.slots (srt j)) →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K) :
    (X.fused srt reader).StandardBends :=
  X.toResolved.fused_standardBends srt reader

end Bends

end ChargedInputData

section CodePlacement

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} (D : FramedProductData P R₀) (period : ℕ)
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **A placement of a code family with charged carriers on the local palette** (for Lemma 15.17): for
every code a point, a word and an isometric chart vanishing off the typed tuples, with its identity, unit and COPY
product as members; the crossings of the codes and their passages through the charged letters as members. -/
structure ChargedCodePlacement (F : CodeFamily σ) (V W : ℕ → F.Carrier (Fin q)) where
  /-- A point of every code. -/
  pts : ∀ s, F.X s
  /-- The word of a code on the local palette. -/
  codeWord : σ → Word (Letter (FramedCyclicPresentation.localPalette D period))
  /-- The chart of a code. -/
  codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (F.X s) ℂ
  codeIso : ∀ s, (codeChart s)ᴴ * codeChart s = 1
  codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (codeWord s) j) → ∀ x, codeChart s z x = 0
  /-- The charts have algebraic entries (for Lemma 15.17). -/
  codeAlgebraic : ∀ s z x, IsAlgebraic ℚ (codeChart s z x)
  codeWire : ∀ s, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (codeWord s)) (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s)
    (codeChart s)
  /-- The unit of a code (Section 13). -/
  unit : ∀ s, unitColumn (F.X s) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (codeWord s))
    (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (codeWord s))
    (emptyChart q) (codeChart s)
  /-- The COPY product of a code (Section 13). -/
  mul : ∀ s, copyProduct (F.X s) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (codeWord s)) (shores (codeWord s))) (shores (codeWord s))
    (Fin.append (currents (codeWord s)) (currents (codeWord s))) (currents (codeWord s))
    (orderedProductChart (codeChart s) (codeChart s)) (codeChart s)
  /-- The crossings of the codes (Section 13). -/
  cross : ∀ s t, F.cross s t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
    (Fin.append (currents (codeWord s)) (currents (codeWord t)))
    (Fin.append (currents (codeWord t)) (currents (codeWord s)))
    (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s))
  /-- The passages of the codes through the letters (Lemma 13.19 and Theorem 15.11). -/
  pass : ∀ (a : Fin (Charged.dLetters period)) (s : σ), (chargedDCarrier period V W a).pass s ∈
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (codeWord s))
        (shores (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (shores (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (shores (codeWord s)))
      (Fin.append (currents (codeWord s))
        (currents (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (currents (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (currents (codeWord s)))
      (orderedProductChart (codeChart s)
        (wordPinChart (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a))))
      (orderedProductChart
        (wordPinChart (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a)))
        (codeChart s))

end CodePlacement

namespace ChargedCodePlacement

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {V W : ℕ → F.Carrier (Fin q)}
  (Pc : ChargedCodePlacement D period F V W) (C : FramedCyclicPresentation D period)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include C conj keep in
/-- **The coproduct of a code is a member** (Section 13): the adjoint of its COPY product. -/
theorem comul (s : σ) : copyMatrix (F.X s) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (Pc.codeWord s)) (Fin.append (shores (Pc.codeWord s)) (shores (Pc.codeWord s)))
    (currents (Pc.codeWord s)) (Fin.append (currents (Pc.codeWord s)) (currents (Pc.codeWord s)))
    (Pc.codeChart s) (orderedProductChart (Pc.codeChart s) (Pc.codeChart s)) := by
  rw [copyMatrix_eq_conjTranspose]
  exact local_adjoint C conj keep (Pc.mul s)

include C conj keep in
/-- **The counit of a code is a member** (Section 13): the adjoint of its unit. -/
theorem counit (s : σ) : (unitColumn (F.X s))ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (Pc.codeWord s)) (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (currents (Pc.codeWord s)) (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (Pc.codeChart s) (emptyChart q) :=
  local_adjoint C conj keep (Pc.unit s)

end ChargedCodePlacement

namespace ResolvedChargedData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-! ## The scalar assertion at the root of the fused datum -/

/-- **The scalar assertion at the root of the fused datum** (Section 15): with an actuality predicate on the
reference of the charged datum, closed under the products of the frame and nonzero multiples with finitely many rays,
the root a minimal nonzero available projection for it, and the values at the unit of the squares of record terms with
root insertions actual, the root of the fused datum satisfies `RootScalarAt`. The fused datum keeps the reference of
the charged datum, the lift of its complex datum, so the argument of `prod_root_eq_reading_of_rootTerm` applies. -/
theorem fusedDatum_rootScalarAt (laws : (X.fusedDatum E).Laws) (Act : (Fin k → ℂ) → Prop)
    (act_prod : ∀ z z', Act z → Act z' → X.complexData.prod z z' = 0 ∨ Act (X.complexData.prod z z'))
    (act_smul : ∀ (c : ℂ) z, c ≠ 0 → Act z → Act (c • z))
    (act_finite : (projectiveRay ℂ '' {z : Fin k → ℂ | Act z}).Finite)
    (hh : ComplexRecordData.MinimalAvailableProj (C := X.complexData) Act X.complexData.root)
    (actual : ∀ {w : List (Fin (X.fusedDatum E).letters)}
      (W : Matrix ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim w)
        ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim []) X.L.K),
      (X.fusedDatum E).RootTermR laws W →
        (fun i => X.L.complexEmbedding ((X.fusedDatum E).gramValue W i)) = 0 ∨
          Act (fun i => X.L.complexEmbedding ((X.fusedDatum E).gramValue W i))) :
    (X.fusedDatum E).RootScalarAt laws := by
  have act_prod' := act_prod
  intro w W hW hz
  set z := (X.fusedDatum E).gramValue W with hzdef
  rcases actual W hW with h0 | hact
  · have hz0 : z = 0 := funext fun i => X.L.complexEmbedding.injective
      ((congrFun h0 i).trans (map_zero X.L.complexEmbedding).symm)
    rw [hz0]
    funext i
    simp [RecordDatum.prod]
  have hzC : (X.complexData.lift X.L X.f X.conj).IsCentral z := hz
  have hz' : X.complexData.IsCentral (fun a => X.L.complexEmbedding (z a)) :=
    (ComplexRecordData.isCentral_iff X.complexData X.L X.f X.conj X.hf z).1 hzC
  let Wc : Matrix ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim w) (Fin X.complexData.rdim) ℂ :=
    Matrix.of fun y b => X.L.complexEmbedding (W y (b, ()))
  have hlin := (X.fusedDatum E).adj_mul_eq_leftMul_gramValue laws hW.rightLin
  have hL : X.complexData.leftMul (fun a => X.L.complexEmbedding (z a)) = Wcᴴ * Wc := by
    ext i b
    have e1 : X.L.complexEmbedding ((X.fusedDatum E).leftMul z i b) =
        X.complexData.leftMul (fun a => X.L.complexEmbedding (z a)) i b :=
      ComplexRecordData.emb_leftMul X.complexData X.L X.f X.conj X.hf z i b
    refine e1.symm.trans ((congrArg X.L.complexEmbedding (hlin i b)).symm.trans ?_)
    rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (laws.conj_embedding _) rfl
  have hpsd : (X.complexData.leftMul (fun a => X.L.complexEmbedding (z a))).PosSemidef := by
    rw [hL]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have key : X.complexData.prod (fun a => X.L.complexEmbedding (z a)) X.complexData.root =
      (∑ i, X.complexData.reading i * X.L.complexEmbedding (z i)) • X.complexData.root :=
    ComplexRecordData.prod_root_eq_reading_of_psd (C := X.complexDataK) act_prod' act_smul act_finite X.claws hh hz'
      hpsd hact
  have hr : (fun a => X.L.complexEmbedding ((X.fusedDatum E).root a)) = X.complexData.root :=
    funext fun a => ComplexRecordData.emb_root X.complexData X.L X.f X.hf a
  funext i
  apply X.L.complexEmbedding.injective
  have ep : X.L.complexEmbedding ((X.fusedDatum E).prod z (X.fusedDatum E).root i) =
      X.complexData.prod (fun a => X.L.complexEmbedding (z a)) X.complexData.root i := by
    rw [← hr]
    exact ComplexRecordData.emb_prod X.complexData X.L X.f X.conj X.hf z _ i
  rw [ep, key]
  change (∑ j, X.complexData.reading j * X.L.complexEmbedding (z j)) * X.complexData.root i =
    X.L.complexEmbedding ((∑ j, (X.fusedDatum E).reading j * z j) * (X.fusedDatum E).root i)
  rw [map_mul, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (ComplexRecordData.emb_reading X.complexData X.L X.f X.hf j).symm rfl
  · exact (ComplexRecordData.emb_root X.complexData X.L X.f X.hf i).symm

/-- **The coupons of the fused datum are zero or read on the flat words by palette maps**
(Theorem 15.22): for every coupon
a palette map on the flat words of its two words reading it at the coordinates of the fused letters. -/
def CouponsFlat : Prop :=
  ∀ kk : Fin (X.fusedDatum E).signature.coupons, (X.fusedDatum E).signatureMat kk = 0 ∨
    ∃ M : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (RecordDatum.flatWords X.pairOf ((X.fusedDatum E).signature.output kk)))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (RecordDatum.flatWords X.pairOf ((X.fusedDatum E).signature.input kk))) ℂ,
      LegsX.PM (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) (frameEmb D)
        (RecordDatum.flatWords X.pairOf ((X.fusedDatum E).signature.input kk))
        (RecordDatum.flatWords X.pairOf ((X.fusedDatum E).signature.output kk)) M ∧
      ∀ z z', M (LegsX.flatOf (X.fusedDatum E) X.pairOf (X.fusedCoord E) _ z)
          (LegsX.flatOf (X.fusedDatum E) X.pairOf (X.fusedCoord E) _ z') =
        X.L.complexEmbedding ((X.fusedDatum E).signatureMat kk z z')

/-- **The coupons of the fused datum of charged inputs at a support pair are read on the flat words** (Theorem 15.22):
`LegsX.flatRead_sig` at charged inputs with the seeds, fields, block and inverse root of the pair. -/
theorem couponsFlat_of_supportRecord {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (hX : X.SupportRecord pair) (C : FramedCyclicPresentation D period) : X.CouponsFlat E :=
  fun kk => LegsX.flatRead_sig X hX E.srt E.rs E.readerL C kk

end ResolvedChargedData

namespace ChargedInputData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (E : X.ExtendedReaders)

/-! ## The scalar assertion at the root of the fused datum -/

/-- **The scalar assertion at the root of the fused datum** (Section 15): with an actuality predicate on the
reference of the charged datum, closed under products and nonzero multiples with finitely many rays, the root a
minimal nonzero available projection for it, and the values at the unit of the squares of record terms with root
insertions actual, the root of the fused datum satisfies `RootScalarAt`. The fused datum keeps the reference of the
charged datum, the lift of its complex datum, so the argument of `prod_root_eq_reading_of_rootTerm` applies. -/
theorem fusedDatum_rootScalarAt (laws : (X.fusedDatum E).Laws) (Act : (Fin k → ℂ) → Prop)
    (act_prod : ∀ z z', Act z → Act z' → compProd (R := R) z z' = 0 ∨ Act (compProd (R := R) z z'))
    (act_smul : ∀ (c : ℂ) z, c ≠ 0 → Act z → Act (c • z))
    (act_finite : (projectiveRay ℂ '' {z : Fin k → ℂ | Act z}).Finite)
    (hh : ComplexRecordData.MinimalAvailableProj (C := X.complexData) Act X.complexData.root)
    (actual : ∀ {w : List (Fin (X.fusedDatum E).letters)}
      (W : Matrix ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim w)
        ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim []) X.L.K),
      (X.fusedDatum E).RootTermR laws W →
        (fun i => X.L.complexEmbedding ((X.fusedDatum E).gramValue W i)) = 0 ∨
          Act (fun i => X.L.complexEmbedding ((X.fusedDatum E).gramValue W i))) :
    (X.fusedDatum E).RootScalarAt laws := by
  have hprod : ∀ a b : Fin k → ℂ, X.complexData.prod a b = compProd (R := R) a b := fun a b =>
    prod_oldFrame R (Charged.dLetters period) (fun _ => q) (chargedDCarrier period V W) (Charged.ddual period)
      (chargedInputs period (recordPresentation D X.ι) (recordPalette D period X.ι) R V W X.fields X.block X.invRoot
        X.seed letterSort) (fun a => rd (Charged.chargeOf period a)) X.h X.e a b
  have act_prod' : ∀ z z', Act z → Act z' →
      X.toResolved.complexData.prod z z' = 0 ∨ Act (X.toResolved.complexData.prod z z') := by
    intro z z' hz hz'
    rw [show X.toResolved.complexData.prod z z' = compProd (R := R) z z' from hprod z z']
    exact act_prod z z' hz hz'
  intro w W hW hz
  exact X.toResolved.fusedDatum_rootScalarAt E.toResolved laws Act act_prod' act_smul act_finite hh actual W hW hz

/-! ## The slots of the fused datum -/

/-! ## The placement data -/

/-- **The readers of the fused letters are actual** (Lemma 15.17), for the codes on the words `codeWord` at the charts
`codeChart`: the coaction `w ↦ Σ_c c ⊗ ρ_c w` of the projections of `E` on a pair word is a member from the pin chart
of the pair to the chart of the code of its sort and the pin chart. -/
def ReadersActual (codeWord : σ → Word (Letter (FramedCyclicPresentation.localPalette D period)))
    (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (F.X s) ℂ) : Prop :=
  ∀ j : Fin 2, (fun (cy : F.X (E.srt j) × WordIdx X.base.letterDim (X.pairOf j)) y =>
      E.Jproj j cy.1 cy.2 y) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) (X.pairOf j)))
    (Fin.append (shores (codeWord (E.srt j))) (shores (chargeWord (FramedCyclicPresentation.localPalette D period)
      period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (X.pairOf j))))
    (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) (X.pairOf j)))
    (Fin.append (currents (codeWord (E.srt j))) (currents (chargeWord (FramedCyclicPresentation.localPalette D period)
      period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (X.pairOf j))))
    (X.wordChart (X.pairOf j)) (orderedProductChart (codeChart (E.srt j)) (X.wordChart (X.pairOf j)))

/-- **The coupons of the fused datum are zero or read on the flat words by palette maps**
(Theorem 15.22): for every coupon
a palette map on the flat words of its two words reading it at the coordinates of the fused letters. -/
abbrev CouponsFlat : Prop := X.toResolved.CouponsFlat E.toResolved

/-- **The root is a minimal nonzero available projection** (Lemma 15.17) for the actual elements of the frame of the
codes on the words `codeWord` at the charts `codeChart`. -/
def AvailableRoot (codeWord : σ → Word (Letter (FramedCyclicPresentation.localPalette D period)))
    (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (F.X s) ℂ) : Prop :=
  ComplexRecordData.MinimalAvailableProj (C := X.complexData) (frameStateAct sort R codeWord codeChart) X.h

/-- **The placement data of the fused datum at the local palette** (Theorems 13.30, 14.1 and 15.22, Lemma 15.17): a
placement of the codes with the charged carriers, the readers of the fused letters actual, the coupons
of the fused datum zero or read on the flat words by palette maps, and the root a minimal nonzero available projection
for the actual elements of the frame of the codes. -/
structure FusedPlacementInputs where
  /-- The placement of the codes. -/
  codes : ChargedCodePlacement D period F V W
  /-- The readers of the fused letters are actual (Lemma 15.17). -/
  readers : X.ReadersActual E codes.codeWord codes.codeChart
  /-- The coupons of the fused datum are zero or read on the flat words (Theorem 15.22). -/
  coupons : X.CouponsFlat E
  /-- The root is a minimal nonzero available projection (Section 15). -/
  root : X.AvailableRoot codes.codeWord codes.codeChart

namespace FusedPlacementInputs

variable {X E} (Pl : X.FusedPlacementInputs E) (C : FramedCyclicPresentation D period) (positive : 0 < q)

/-- **The placement of the member frame at the fused datum** (Theorems 13.30 and 14.1, Lemma 15.17): the codes on
their
words at their charts, the fused letters on the typed words of their pairs at the pin charts read on the coordinates
of
the fused letters (`LegsX.fusedPlacement` at a support pair). -/
def placement : SlotPlacementData (X.fusedDatum E) F (Rp := FramedCyclicPresentation.localPalette D period) where
  codeWord := Pl.codes.codeWord
  codeChart := Pl.codes.codeChart
  codeIso := Pl.codes.codeIso
  codeTyped := Pl.codes.codeTyped
  codeWire := Pl.codes.codeWire
  letterWord j := chargeWord (FramedCyclicPresentation.localPalette D period) period
    (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (X.pairOf j)
  letterChart := X.fusedChart E
  letterIso := LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E)
  letterTyped := LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E)
  letterWire j := one_mem_bank_pinChart (thetaData C positive) _ ((X.fusedCoord E j).trans
    (chargeWordIndex (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) (X.pairOf j)).symm)
  emptyWire := one_mem_bank_pinChart (thetaData C positive) .empty (Equiv.refl Unit)

/-- **The coactions of the readers of the fused letters are members** at the placement (the field `hδ`). -/
theorem coaction (j : Fin 2) :
    (fun (cy : F.X (E.srt j) × Fin ((X.fusedDatum E).letterDim j)) y =>
        X.fusedReaderPts E j ⟨E.srt j, cy.1⟩ cy.2 y) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores ((Pl.placement C positive).letterWord j))
      (Fin.append (shores (Pl.codes.codeWord (E.srt j))) (shores ((Pl.placement C positive).letterWord j)))
      (currents ((Pl.placement C positive).letterWord j))
      (Fin.append (currents (Pl.codes.codeWord (E.srt j))) (currents ((Pl.placement C positive).letterWord j)))
      ((Pl.placement C positive).letterChart j)
      (orderedProductChart (Pl.codes.codeChart (E.srt j)) ((Pl.placement C positive).letterChart j)) := by
  have r := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts (Pl.readers j)
    rfl rfl rfl rfl rfl rfl (X.fusedCoord E j) ((Equiv.refl _).prodCongr (X.fusedCoord E j))
    (A' := X.fusedChart E j)
    (B' := (orderedProductChart (Pl.codes.codeChart (E.srt j)) (X.wordChart (X.pairOf j))).submatrix id
      ((Equiv.refl _).prodCongr (X.fusedCoord E j))) rfl rfl
  rw [← SlotPlacementData.orderedProductChart_submatrix_equiv, Equiv.coe_refl, Matrix.submatrix_id_id,
    X.fusedChart_eq E j] at r
  refine (congrArg (· ∈ _) ?_).mp r
  ext ⟨c, y'⟩ y
  rw [X.fusedReaderPts_self E j c]
  rfl

variable (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

end FusedPlacementInputs

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
