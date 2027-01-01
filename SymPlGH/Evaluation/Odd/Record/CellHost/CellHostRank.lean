module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Fine.FrontTrace
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The rank of the reading at the cell from the rank of the transport (Lemma 15.17)

Lemma 15.17 and its proof
(the transport of an actual map is the compression of a member opened by the slots before the last two).

* `cellTransport_id_trace`: the trace of the transport of the identity of a word over the alphabet of the cell is
  the trace of the identity of its reading (the comparisons are unitary, the inclusions isometric);
* `cellRead_id_trace`: **the transport cuts the trace of the reading uniformly**: one constant `c` with
  `c · tr (reading of 1_U) = tr (transport of 1_U)` for every word `U`, and `c · |T| = k`, `T` the tuples of the last
  two slots and `k` the dimension of the reference (`Fine.trace_regular_pairOpened`);
* `cellWordCode_unitNorm`: **for a code on a word with projection the identity, whose unit reads with Gram `c₀` and
  whose word has identity of trace `|b|² c₀ k`, the scaled unit has squared norm the rank of the reading of its
  projection** (the hypothesis of `cellHost_pairTraceLaw`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section BimTrace

open CategoryTheory SymPlGH.Evaluation.Odd.Chains

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Conjugating by an isomorphism keeps the trace.** -/
theorem trace_bimMat_iso_conj {M N : BimCat F} (e : M ≅ N) (f : M ⟶ M) :
    (BimCat.mat (e.inv ≫ f ≫ e.hom)).trace = (BimCat.mat f).trace := by
  rw [BimCat.mat_comp, BimCat.mat_comp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← BimCat.mat_comp,
    e.hom_inv_id, BimCat.mat_id, Matrix.one_mul]

/-- **Compressing by an isometry keeps the trace of an endomorphism of its source.** -/
theorem trace_bimMat_adjoint_conj {M N : BimCat F} {J : M ⟶ N}
    (hJ : J ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint J = 𝟙 M) (f : M ⟶ M) :
    (BimCat.mat ((BimCat.bimMonoidalDagger (F := F)).adjoint J ≫ f ≫ J)).trace = (BimCat.mat f).trace := by
  rw [BimCat.mat_comp, BimCat.mat_comp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← BimCat.mat_comp, hJ,
    BimCat.mat_id, Matrix.one_mul]

end BimTrace

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.ExtY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.HostLY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (U : Detectors.Alpha.AWords (LObjY))

/-- **The trace of the transport of the identity** is the trace of the identity of the reading: the comparisons of
the openings are isomorphisms and the inclusions of the ranges and of the letters are isometries. -/
theorem cellTransport_id_trace : ((CTY) (𝟙 U)).trace = (BimCat.mat (𝟙 U : U ⟶ U).hom.hom).trace := by
  unfold cellTransport Fine.wordTransport
  refine (trace_bimMat_iso_conj _ _).trans ?_
  refine (trace_bimMat_adjoint_conj (ReadWords.extJ_iso (fun a => ((RngY) a).iso) _) _).trans ?_
  exact trace_bimMat_adjoint_conj (congrArg InducedCategory.Hom.hom ((AlphY).rincl_iso U)) _

without_info_trees
variable {U} in
/-- The trace of the compression of a member is its trace cut by the regular projection. -/
theorem trace_cmp_eq {Ya : Type} [Fintype Ya] [DecidableEq Ya]
    (Mb : Matrix (S.outer.Tup Y.O.sort × Ya) (S.outer.Tup Y.O.sort × Ya) ℂ) :
    (FrameBank.cmp (R := Y.O.res) Mb).trace =
      ((S.outer.regularProjectionOn Y.O.sort ⊗ₖ (1 : Matrix Ya Ya ℂ)) * Mb).trace := by
  unfold FrameBank.cmp
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Y.O.res.range]

set_option maxHeartbeats 500000 in
/-- **The transport cuts the trace of the reading at the cell uniformly** (Lemma 15.17): one constant `c` with
`c · tr (reading of 1_U) = tr (transport of 1_U)` for every word `U` over the alphabet of the cell, and
`c · |T| = k`, `T` the tuples of the last two slots and `k` the dimension of the reference. -/
theorem cellRead_id_trace : ∃ c : ℂ, (∀ U : Detectors.Alpha.AWords (LObjY),
    c * ((CRY) (𝟙 U)).trace = ((CTY) (𝟙 U)).trace) ∧
      c * (Fintype.card (S.outer.Tup (Fine.lastTwo Y.O.sort)) : ℂ) = Y.O.k := by
  obtain ⟨c, hall, hk⟩ := Fine.trace_regular_pairOpened (F := S.outer) Y.O.sort (cellLastTwo_ne Y)
  refine ⟨c, fun U => ?_, ?_⟩
  · obtain ⟨Mb, -, -, hpo, -, hCT⟩ := exists_cellTransport_whole Y (g := 𝟙 U)
      (by exact (EActY).id_mem _)
    rw [hCT, trace_cmp_eq, hall hpo]
  · rw [hk, ← Y.O.res.range, Matrix.trace_mul_comm, Y.O.res.iso, Matrix.trace_one, Fintype.card_fin]



/-- **A code on a word whose projection is the identity has a scaled unit of squared norm the rank of the reading
of its projection** (Lemma 15.17), when the unit reads with Gram `c₀` at every tuple of the last two slots and the
identity of the word has trace `|b|² c₀ k`. -/
theorem cellWordCode_unitNorm {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) (he : e = 𝟙 U) {c₀ : ℂ}
    (hU : K.reads.Uᴴ * K.reads.U = c₀ • 1)
    (hdim : (BimCat.mat (𝟙 U : U ⟶ U).hom.hom).trace = star K.b * K.b * c₀ * Y.O.k) :
    ((K.b • K.reads.η₀)ᴴ * (K.b • K.reads.η₀)) () () = K.reads.E.trace := by
  obtain ⟨c, hc, hck⟩ := cellRead_id_trace Y
  have hE : K.reads.E = (CRY) (𝟙 U) := (CellWordCode.code_P K).trans (congrArg (fun g => (CRY) g) he)
  have hT : c * K.reads.E.trace = (BimCat.mat (𝟙 U : U ⟶ U).hom.hom).trace := by
    rw [hE]
    exact (hc U).trans (cellTransport_id_trace Y U)
  have hL : ((K.b • K.reads.η₀)ᴴ * (K.b • K.reads.η₀)) () () =
      star K.b * K.b * c₀ * (Fintype.card (S.outer.Tup (Fine.lastTwo Y.O.sort)) : ℂ) := by
    simp only [Codes.BundleCodeReads.η₀, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (K.reads.Uᴴ), hU, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, Codes.BundleCodeReads.colA, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit,
      nsmul_eq_mul]
    ring
  have hk0 : (Y.O.k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (CodeFamily.SlotResolution.pos _ Y.O.res Y.O.full))
  have hc0 : c ≠ 0 := fun h => hk0 (by rw [← hck, h, zero_mul])
  rw [hL]
  apply mul_left_cancel₀ hc0
  rw [hT, hdim, ← hck]
  ring

end RNatCell

end SymPlGH.Evaluation.Odd.Record
