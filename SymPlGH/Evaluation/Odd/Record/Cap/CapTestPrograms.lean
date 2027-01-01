module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestRecord
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalAssembly
public import SymPlGH.Evaluation.Odd.Record.EntryPartsFamily
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap tests of the local cap order as tests of (Theorem 15.22)

See Section 15.

The cap order of the support witness (`blockSupport_of_capRuleL`) takes programs for its two tests at complete tuples
of legs: the cap test `Tr(M_a G_j) ≠ 0` and the kernel test `Tr(M_a M_b) ≠ 0`, with a frame of the first support and
the list of the steps. On labels (`keep_record_iff`, `same_record_iff`) the cap test is the nonvanishing of the state
after the cap, and the kernel test the nonvanishing of the kernel of the passed states. Lemma 15.23 reads both in the
fibre at the member of the entry calculation:

* the state after `n` arcs is nonzero exactly when its node carries the labels `1`, the new cap does not vanish on the
  pieces of its inputs at the member reached at its gap (`capGapMember`, `capStepNZAt`; Lemma 15.17: the transport of
  the member along the pieces before the cap), and the partial overlap of the tree state against the first `n` caps,
  the density of the tree times the density of the partial cup system, is nonzero (`blockPartialOverlapC` at
  `capTestRaw`);
* the kernel is nonzero exactly when the members reached at the gap of the cap agree, the pieces of the window `Y`
  agree and the kernel of the two fibre states, `Σ_{w,w'} |Σ_y G(w y) conj G'(w' y)|²` (`fibreKernelC`), is nonzero.

The density of the partial cup system of the first `n` arcs is the product of the first `n` blocks of the cap chain,
with the identity on the other positions (`PrefixCupDensitiesP`). With these readings (`CapTestBridges`), programs for
the fibre tests (`CapTestFibrePrograms`) and the programs of the steps and of the first frame (`CapOrderPrograms`), the
programs of the cap order exist (`capTestPrograms`).

The complex partial overlap is the image of the partial overlap of Lemma 15.23 over a field `L′` under an embedding
into `ℂ` compatible with the conjugation (`map_blockPartialOverlap`).

Programs deciding the two tests on the record legs directly (`CapTestPhysPrograms`), with the programs of the steps
and of the first frame, give the same bundle (`capTestPrograms_of_phys`, `blockSupport_of_capTestPhys`); they come
from the tests at the atoms below the root (`CapTestsAtoms`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators
open RecordDatum

/-! ### Partial overlaps with complex coefficients -/

section Complex

variable {S : SiteAlphabet} {m : ℕ}

/-- **The coordinate of a product state with complex block coordinates** at an assignment, with the Koszul sign of
carrying the blocks to the order of the word. -/
def productValueC (coeff : Fin m → List ℕ → ℂ) {word : List (Fin S.types)} (blocks : List (Block m))
    (x : Overlap.Assignment word) : ℂ :=
  sgn ℂ (koszulExponent x (positions blocks)) * (blocks.map fun block => coeff block.1 (block.2.map (letterAt x))).prod

/-- **The partial overlap of Lemma 15.23 with complex block coordinates**: `((b^* ⊗ I) a)` at the letters of `w` off the
sites of `b`, with `b ⊗ I` placed on the word by graded permutation. -/
def blockPartialOverlapC (coeff : Fin m → List ℕ → ℂ) (raw : RawProductPair S m) (w : Overlap.Assignment raw.1) :
    ℂ := by
  classical
  exact ∑ x : Overlap.Assignment raw.1,
    if AgreeOff (positions raw.2.2) x w then
      star (sgn ℂ (crossExponent x (positions raw.2.2)) * productValueC coeff raw.2.2 x) * productValueC coeff raw.2.1 x
    else 0

/-- **The pairing of two fibre states along the window `Y`**: `Σ_y G(w y) conj G'(w' y)`, summed over the assignments
that agree with `w` and `w'` off `Y` and carry the same letters at `Y`. -/
def kernelPairC (coeff : Fin m → List ℕ → ℂ) (raw raw' : RawProductPair S m) (Y : List ℕ) (w : Overlap.Assignment raw.1)
    (w' : Overlap.Assignment raw'.1) : ℂ := by
  classical
  exact ∑ x : Overlap.Assignment raw.1, ∑ x' : Overlap.Assignment raw'.1,
    if AgreeOff Y x w ∧ AgreeOff Y x' w' ∧ ∀ p ∈ Y, letterAt x p = letterAt x' p then
      blockPartialOverlapC coeff raw x * star (blockPartialOverlapC coeff raw' x')
    else 0

/-- **The kernel of two fibre states on the window `Y`** (Theorem 15.22): `Σ_{w,w'} |Σ_y G(w y) conj G'(w' y)|²`. -/
def fibreKernelC (coeff : Fin m → List ℕ → ℂ) (raw raw' : RawProductPair S m) (Y : List ℕ) : ℂ :=
  ∑ w : Overlap.Assignment raw.1, ∑ w' : Overlap.Assignment raw'.1,
    kernelPairC coeff raw raw' Y w w' * star (kernelPairC coeff raw raw' Y w w')

/-- A ring homomorphism to `ℂ` sends the sign in the field to the complex sign. -/
theorem ringHom_signOf {L' : ExactFieldPresentation} (j : L'.K →+* ℂ) (e : ZMod 2) : j (signOf L' e) = sgn ℂ e := by
  unfold signOf sgn
  split_ifs <;> simp

/-- A ring homomorphism maps the product value to the product value of the mapped spinors. -/
theorem map_productValue {L' : ExactFieldPresentation} (spinors : SpinorList L' S) (j : L'.K →+* ℂ)
    {word : List (Fin S.types)} (blocks : List (Block spinors.size)) (x : Overlap.Assignment word) :
    j (productValue spinors blocks x) = productValueC (fun k l => j (spinors.coeff k l)) blocks x := by
  unfold productValue productValueC
  rw [map_mul, ringHom_signOf, map_list_prod, List.map_map]
  rfl

/-- **The partial overlap over `L′` read in `ℂ`** by an embedding compatible with the conjugation. -/
theorem map_blockPartialOverlap {L' : ExactFieldPresentation} (spinors : SpinorList L' S) (conj : L'.K →+* L'.K)
    (j : L'.K →+* ℂ) (hconj : ∀ z, j (conj z) = star (j z)) (raw : RawProductPair S spinors.size)
    (w : Overlap.Assignment raw.1) :
    j (blockPartialOverlap spinors conj raw w) = blockPartialOverlapC (fun k l => j (spinors.coeff k l)) raw w := by
  classical
  unfold blockPartialOverlap blockPartialOverlapC
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [map_mul, hconj, map_mul, ringHom_signOf, map_productValue, map_productValue]
  · exact map_zero j

/-- **The zero test over `L′` is the zero test in `ℂ`** for an injective embedding. -/
theorem exists_blockPartialOverlap_ne_zero_iff {L' : ExactFieldPresentation} (spinors : SpinorList L' S)
    (conj : L'.K →+* L'.K) (j : L'.K →+* ℂ) (hj : Function.Injective j) (hconj : ∀ z, j (conj z) = star (j z))
    (raw : RawProductPair S spinors.size) :
    (∃ w, blockPartialOverlap spinors conj raw w ≠ 0) ↔
      ∃ w, blockPartialOverlapC (fun k l => j (spinors.coeff k l)) raw w ≠ 0 := by
  refine exists_congr fun w => ?_
  rw [← map_blockPartialOverlap spinors conj j hconj raw w, ne_eq, ne_eq, map_eq_zero_iff j hj]

end Complex

/-! ### The instances of the cap tests -/

/-- **The window of the `n`-th cap**: the positions of its inputs in the word of the tree state. -/
def capWindowPos {L : ExactFieldPresentation} {R : RecordDatum L} :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List ℕ
  | .comp (v := w) _ c, ℓ, n => ((capVertices c ℓ.2.2 (List.range w.length))[n]?).elim [] CapVertex.positions
  | _, _, _ => []

/-- **The cap systems of an expression use coupons of a prescription.** -/
def RecordDatum.CapsUseE {L : ExactFieldPresentation} (R : RecordDatum L) (P : Fin R.signature.coupons → Prop) :
    Expr R.signature [] [] → Prop
  | .comp _ c => R.CapsUse P c
  | _ => True

/-- The caps of an expression use only coupons in `P`. -/
theorem RecordDatum.capsUseE_of {L : ExactFieldPresentation} {R : RecordDatum L} {P : Fin R.signature.coupons → Prop}
    {e : Expr R.signature [] []}
    (h : ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      e = Expr.comp (Bend.readAll t) c ∧ R.CapsUse P c) : R.CapsUseE P e := by
  obtain ⟨w, t, c, rfl, hc⟩ := h
  exact hc

/-- **A family of verification components over the shared data read with other parities** (Lemma 15.17): the same
members with their own parities, components, moves and transports; only the parities of the shared data change, and
every member reads its own. -/
abbrev VerFamily.reparity {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerLetters R laws}
    (Fam : VerFamily S) (p : Fin S.pieces → ℕ → ZMod 2) : VerFamily (S.withParity p) where
  ι := Fam.ι
  par := Fam.par
  F := Fam.F
  mv := Fam.mv
  mv_comp := Fam.mv_comp
  trm := Fam.trm
  trm_some := Fam.trm_some
  trm_none := Fam.trm_none
  parity_mv := Fam.parity_mv
  comp_injective := Fam.comp_injective
  mv_inv := Fam.mv_inv

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The instance of the cap tests after `n` arcs at a labelling of a record expression** (Section 15): the word
of the pieces selected by the tree state, the blocks of the tree state at the block indices `J`, and the first `n`
blocks of the cap chain keyed with the parities of the fresh blocks, the caps read at the components chosen by `Gc`
(Section 15). The prefix of the cap chain does not depend on the caps after it. -/
def capTestRaw (J : V.TreeIndexFn) (Kc : V.CapKeyTableP) (Fam : VerFamily V.toLetters) (Gc : V.CapGapFn) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ →
      RawProductPair V.pieceAlphabet V.blockCount
  | .comp m c, ℓ, n =>
      (treeSel R.slotAct V.pieceOf m ℓ.2.1,
        (V.blocksIdx J (treeSel R.slotAct V.pieceOf m ℓ.2.1) m ℓ.2.1,
          (V.capBlocksP Kc (V.capFreshParity Fam Kc) (treeSel R.slotAct V.pieceOf m ℓ.2.1) c ℓ.2.2
            (Gc (treeSel R.slotAct V.pieceOf m ℓ.2.1) c ℓ.2.2)).take n))
  | _, _, _ => ([], ([], []))

/-- **The instance of the cap tests at a member of a family** (Lemma 15.24): the vertices at the block indices
`J`, the caps read at the members reached by the labels from `i` (`famCapGaps`). -/
abbrev capTestAt (J : V.TreeIndexFn) (Kc : V.CapKeyTableP) (Fam : VerFamily V.toLetters) (i : Fam.ι) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ →
      RawProductPair V.pieceAlphabet V.blockCount :=
  V.capTestRaw J Kc Fam (V.famCapGaps Fam i)

/-- **The member reached at the gap of the `n`-th cap** (Section 15): the transport of the family from
`i` along the pieces of the tree state before the first input of the cap. -/
def capGapMember (Fam : VerFamily V.toLetters) (i : Fam.ι) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → Option Fam.ι
  | .comp (v := w) m c, ℓ, n => ((capVertices c ℓ.2.2 (List.range w.length))[n]?).bind fun x =>
      Fam.trm i ((treeSel R.slotAct V.pieceOf m ℓ.2.1).take (x.positions.headD 0))
  | _, _, _ => none

/-! ### The density of a partial cup system -/

/-! ### The cap tests in the fibre -/

variable {d q : ℕ} (J : V.TreeIndexFn) (Kc : V.CapKeyTableP) (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-! ### The cap tests on legs from their readings in the fibre -/

variable {J Kc code hr CL}

/-- The prefix before the `n`-th cap lies in the record expression. -/
theorem capPre_le_arity {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {n : ℕ} (hn : n ≤ R.capCount c) : R.capPre (Expr.comp m c) n ≤ Expr.arity (Expr.comp m c) := by
  show 1 + Expr.arity m + R.spineOffset c n + 1 ≤ 1 + Expr.arity m + Expr.arity c
  rcases Nat.lt_or_ge n (R.capCount c) with h | h
  · obtain ⟨-, -, hle, -⟩ := R.capSystem_positions hc n h
    omega
  · have : n = R.capCount c := by omega
    rw [this, R.arity_eq_spineOffset_capCount hc]
    omega

/-- Labels agreeing on the codes of the prefix before the `n`-th cap agree on the encoding up to the node after it. -/
theorem getD_agree_of_codeTuple {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {n : ℕ} (hn : n ≤ R.capCount c) {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (h : ∀ i : Fin (Expr.arity (Expr.comp m c)), i.val < R.capPre (Expr.comp m c) n →
      Expr.codeTuple code hr _ ℓ i = Expr.codeTuple code hr _ ℓ' i) :
    ∀ i ≤ R.spineOffset (Expr.comp m c) (n + 1),
      (Expr.encode code hr _ ℓ).getD i (code 1) = (Expr.encode code hr _ ℓ').getD i (code 1) := by
  intro i hi
  have hle := capPre_le_arity m hc hn
  have hpre : R.capPre (Expr.comp m c) n = R.spineOffset (Expr.comp m c) (n + 1) + 1 := rfl
  have hi' : i < Expr.arity (Expr.comp m c) := by omega
  rw [R.getD_encode_eq_codeTuple code hr _ ℓ ⟨i, hi'⟩, R.getD_encode_eq_codeTuple code hr _ ℓ' ⟨i, hi'⟩]
  exact h ⟨i, hi'⟩ (by show i < _; omega)

/-- **The record side of the cap test is read on the prefix of the next depth.** -/
theorem keepRec_congr {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {j : ℕ} (hjc : j < R.capCount c) {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (h : ∀ i ≤ R.spineOffset (Expr.comp m c) (j + 2),
      (Expr.encode code hr _ ℓ).getD i (code 1) = (Expr.encode code hr _ ℓ').getD i (code 1)) :
    (R.topLabel _ ℓ = 1 ∧ R.lastLab (Expr.comp m c) ℓ (j + 2) = 1 ∧
      ∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.rootStart s) (j + 2)) ↔
    (R.topLabel _ ℓ' = 1 ∧ R.lastLab (Expr.comp m c) ℓ' (j + 2) = 1 ∧
      ∃ s, R.spineNZ laws (Expr.comp m c) ℓ' (R.rootStart s) (j + 2)) := by
  have htop : R.topLabel _ ℓ = R.topLabel _ ℓ' := R.topLabel_eq_of_getD_zero code hr (h 0 (Nat.zero_le _))
  have hlast : R.lastLab (Expr.comp m c) ℓ (j + 2) = R.lastLab (Expr.comp m c) ℓ' (j + 2) := by
    rcases Nat.lt_or_ge (j + 1) (R.capCount c) with h1 | h1
    · have e1 := R.encode_getD_spineOffset code hr (Expr.comp m c) ℓ (j + 2) (by simp only [capCount]; omega)
      have e2 := R.encode_getD_spineOffset code hr (Expr.comp m c) ℓ' (j + 2) (by simp only [capCount]; omega)
      rw [h _ le_rfl, e2] at e1
      exact (code.injective e1).symm
    · have hj1 : j + 1 = R.capCount c := by omega
      show R.lastLab c ℓ.2.2 (j + 1) = R.lastLab c ℓ'.2.2 (j + 1)
      rw [hj1, R.lastLab_capCount hc, R.lastLab_capCount hc]
  rw [htop, hlast]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun s => R.spineNZ_local laws code hr _ ℓ ℓ' _ (j + 2) h

/-- The labels after the tree state of a record expression are slot permutations. -/
theorem kind_after_capPre {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (n : ℕ) :
    ∀ i : Fin (Expr.arity (Expr.comp m c)), R.capPre (Expr.comp m c) n ≤ i.val → Expr.kindAt (Expr.comp m c) i = 0 :=
  fun i hi => R.kindAt_comp_capSystem m hc i (by
    have : R.capPre (Expr.comp m c) n = 1 + Expr.arity m + R.spineOffset c n + 1 := rfl
    omega)

end VerificationData

/-! ### The programs of the cap order -/

section Programs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The member of the entry calculation**: the member at the starting support, which reads the block of the reading
(Section 15). -/
abbrev EntryVerification.member {I : OddRecordInputs D period} (W : EntryVerification I) :
    VerificationData I.datum I.laws :=
  W.V.memberOf W.Fam W.base

/-- **The programs of the steps and of the first frame** (for Lemma 15.23): the list of the caps of
the compiled expression
and a frame of the support before the first cap. -/
def CapOrderPrograms (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    {q : ℕ} (CL : RecordCodeLegs I.datum I.laws q) : Prop :=
  (∃ count : Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι)
      (listBitEncoding unitBitEncoding),
    ∀ x, (count.run x).length = I.datum.capSteps (C.expr x)) ∧
  ∃ start : Program (OddContext D period I.ι) (RecordFrameCode q) (oddContextBits D period I.ι)
      (recordFrameCodeBits q),
    ∀ x, RecordFrameFor
      (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree (start.run x)

/-- The first components of the indexed pairs of a list are its positions. -/
theorem map_fst_mapIdx_units (l : List Unit) : (l.mapIdx fun i u => (i, u)).map Prod.fst = List.range l.length := by
  simp [List.mapIdx_eq_ofFn, List.ofFn_eq_map, Function.comp_def, List.map_coe_finRange_eq_range]

/-- **The programs of the cap tests on the record legs** (Lemma 15.23): on the step `(j, x)` and complete tuples of
legs on the support before the `j`-th cap, a program deciding the cap test `Tr(M_j(a) G_j) ≠ 0` and a program deciding
the kernel test `Tr(M_j(a) M_j(b)) ≠ 0`. -/
def CapTestPhysPrograms (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) : Prop :=
  ∃ (keep : Program ((ℕ × OddContext D period I.ι) × List (Fin q)) Bool
        (prodBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι)) (wordBits q)) boolBitEncoding)
    (same : Program ((ℕ × OddContext D period I.ι) × (List (Fin q) × List (Fin q))) Bool
        (prodBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι))
          (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding),
    (∀ x j (a : Fin (I.datum.legArity I.laws CL (C.expr x)) → Fin q), j < I.datum.capSteps (C.expr x) →
      I.datum.capMLoc I.code I.hr CL (C.expr x) j a ≠ 0 →
        (keep.run ((j, x), List.ofFn a) = true ↔
          (I.datum.capMLoc I.code I.hr CL (C.expr x) j a * I.datum.capGLoc I.code I.hr CL (C.expr x) j).trace ≠ 0)) ∧
    ∀ x j (a b : Fin (I.datum.legArity I.laws CL (C.expr x)) → Fin q), j < I.datum.capSteps (C.expr x) →
      I.datum.capMLoc I.code I.hr CL (C.expr x) j a ≠ 0 → I.datum.capMLoc I.code I.hr CL (C.expr x) j b ≠ 0 →
        (same.run ((j, x), (List.ofFn a, List.ofFn b)) = true ↔
          (I.datum.capMLoc I.code I.hr CL (C.expr x) j a * I.datum.capMLoc I.code I.hr CL (C.expr x) j b).trace ≠ 0)

/-- **The programs of the cap order of the support witness from the cap tests on the legs**
(Lemma 15.23): the programs of the two cap tests on the record legs, the list of the steps and a frame of the first
support give the bundle of programs of `blockSupport_of_capRuleL`. -/
theorem capTestPrograms_of_phys {q : ℕ} (hq : 0 < q) (CL : RecordCodeLegs I.datum I.laws q)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hprog : CapTestPhysPrograms I C CL) (horder : CapOrderPrograms I C hcaps CL) :
    ∃ (E : Type) (ebits : BitEncoding E)
      (start : Program (OddContext D period I.ι) (RecordFrameCode q) (oddContextBits D period I.ι)
        (recordFrameCodeBits q))
      (stepList : Program (OddContext D period I.ι) (List E) (oddContextBits D period I.ι)
        (listBitEncoding ebits))
      (same : Program (E × (List (Fin q) × List (Fin q))) Bool
        (prodBitEncoding ebits (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding)
      (keep : Program (E × List (Fin q)) Bool (prodBitEncoding ebits (wordBits q)) boolBitEncoding)
      (_ : Fin q),
      (∀ x, (stepList.run x).length = I.datum.capSteps (C.expr x)) ∧
      (∀ x j (h : j < (stepList.run x).length) a b,
        capSupport (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
          (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).pass j a →
        capSupport (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
          (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).pass j b →
          (same.run ((stepList.run x)[j], (List.ofFn a, List.ofFn b)) = true ↔
            (I.datum.capMLoc I.code I.hr CL (C.expr x) j a *
              I.datum.capMLoc I.code I.hr CL (C.expr x) j b).trace ≠ 0)) ∧
      (∀ x j (h : j < (stepList.run x).length) a,
        capSupport (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
          (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).pass j a →
          (keep.run ((stepList.run x)[j], List.ofFn a) = true ↔
            (I.datum.capMLoc I.code I.hr CL (C.expr x) j a *
              I.datum.capGLoc I.code I.hr CL (C.expr x) j).trace ≠ 0)) ∧
      (∀ x, RecordFrameFor
        (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
        (start.run x)) := by
  obtain ⟨keepP, sameP, hkeep, hsame⟩ := hprog
  obtain ⟨⟨count, hcount⟩, ⟨start, hstart⟩⟩ := horder
  let stepList : Program (OddContext D period I.ι) (List (ℕ × OddContext D period I.ι)) (oddContextBits D period I.ι)
      (listBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι))) :=
    (attachRetainedToFramedList natBitEncoding (oddContextBits D period I.ι)).comp
      (((mapFramedList (projectFirst natBitEncoding unitBitEncoding)).comp
        ((enumerateFramedList unitBitEncoding).comp count)).fanout (Program.identity (oddContextBits D period I.ι)))
  have hrun : ∀ x, stepList.run x = (List.range (I.datum.capSteps (C.expr x))).map fun j => (j, x) := by
    intro x
    simp only [stepList, Program.comp_run, Program.fanout_run, attachRetainedToFramedList_run, mapFramedList_run,
      enumerateFramedList_run, Program.identity_run]
    have hpf : (projectFirst natBitEncoding unitBitEncoding).run = Prod.fst :=
      funext fun pr => projectFirst_run natBitEncoding unitBitEncoding pr
    rw [hpf, map_fst_mapIdx_units, hcount]
  have hlen : ∀ x, (stepList.run x).length = I.datum.capSteps (C.expr x) := fun x => by
    rw [hrun, List.length_map, List.length_range]
  have hget : ∀ x j (h : j < (stepList.run x).length), (stepList.run x)[j] = (j, x) := by
    intro x j h
    simp only [hrun, List.getElem_map, List.getElem_range]
  refine ⟨ℕ × OddContext D period I.ι, prodBitEncoding natBitEncoding (oddContextBits D period I.ι), start, stepList,
    sameP, keepP, ⟨0, hq⟩, hlen, fun x j h a b ha hb => ?_, fun x j h a ha => ?_, hstart⟩
  · have hj : j < I.datum.capSteps (C.expr x) := hlen x ▸ h
    have ha' := ((I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).supported
      j hj a).mp ha
    have hb' := ((I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).supported
      j hj b).mp hb
    rw [hget x j h]
    exact hsame x j a b hj ha' hb'
  · have hj : j < I.datum.capSteps (C.expr x) := hlen x ▸ h
    have ha' := ((I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).supported
      j hj a).mp ha
    rw [hget x j h]
    exact hkeep x j a hj ha'

/-- **(Lemma 15.23) on blocks from the cap tests on the legs** (Lemma 15.23): the support
witness of the block record of every compiled record with natural caps, from the inputs of `blockSupport_of_capRuleL`
other than its programs, the programs of the two cap tests on the record legs, the list of the steps and a frame of
the first support. -/
theorem blockSupport_of_capTestPhys {q : ℕ} (hq : 0 < q) (CL : RecordCodeLegs I.datum I.laws q)
    (finite : (projectiveRay (I.L.toMatrixValuePresentation q).K ''
      (planarFamily I.datum I.laws CL).functions (q * q)).Finite)
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hpiv : I.datum.PivotalBends')
    {A : I.datum.TermAdjoints I.laws} (S : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hgood : ∀ x, A.Good (C.expr x)) (hprog : CapTestPhysPrograms I C CL) (horder : CapOrderPrograms I C hcaps CL) :
    ∃ witness : Program (OddContext D period I.ι) (List Unit × List (List (Fin q)))
      (oddContextBits D period I.ι) (physicalTypeSearchSourceEncoding q),
      ∀ x, IsSupportWitness I.L (blockRecord (CL.termWidth (C.expr x)) (CL.termBlocks I.code (C.expr x))
        (compiledRecord C.toRecordCompilation I.laws I.code x)) (witness.run x) :=
  blockSupport_of_capRuleL I CL finite hRS hself hs hb hpiv S C hcaps hgood
    (capTestPrograms_of_phys I hq CL C hcaps hprog horder)

end Programs

end SymPlGH.Evaluation.Odd.Record
