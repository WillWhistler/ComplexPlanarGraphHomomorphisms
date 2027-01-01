module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPaletteB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyM
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyData
public import SymPlGH.Evaluation.Ordinary.Record.PhysCoefCover
public import SymPlGH.Evaluation.Ordinary.Record.PhysRecordZValue
public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCupGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitTagFacts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The records assembly at the cut

From the inputs at the cut (`CutRecordInputs`) and a coherent matrix-unit gauge at the cut (`CutGaugeM`) on a record
field whose embedding reaches the entries of the gauge, of the tensor maps of the fibre on the suffixes of the words of
the atoms, of the fibres of the joinings, the unitors and the coupon maps, of the components of the controlled
projectors and of the fibres of the read projections, and the scales of the controlled projectors, the physical record
tables have a typed record evaluation (`nonempty_faceEntries_cutRecord`): the fibre is one of the palette of the
assembly
(`cutPalB`), whose zero maps, code maps, controlled projectors, read projections, coupon maps and cup of the loop
average are generators, with finitely many rays (`CutPalData.finiteB`) and the value identity of its fibre tables
(`physH4C_gRZB`); the gauge gives the gauge data of the tags, the index slots on the live coordinates, the cup partners
and the pure-cup form of the frames at the cut with matrix indices, the read projection of a typed `X` being the
indicator of its live coordinates (`cutM_projX`), which absorbs the support controls (`CutRecordCore.h_rq_pl`); the
coupon
maps carry the units as the fields of the inputs state; the readers are the controlled projectors, and the
projectors of
the frames and the grade controlled projectors are their supports, the controlled projectors divided by their scales
(Theorem 17.23), which absorb the readers
(`CutRecordCore.hAbsQ_even`, `CutRecordCore.hAbsQ_odd`); the tags of the fibre tables are the components of the
readers,
which resolve the read projections, with the rest of the identity at one tag (`recTagA`), and on closed
expressions they
give the values of the components (`taggedValue_recTagA`), the coupon maps being supported on the read projections of
their words (Theorem 17.23); the coefficients of the frames and the entries of the
fibre tables lie in the range of the embedding (`coef_mem_of_entriesIn`, `recMat_entriesIn`, `recTagA_entriesIn`), so
the fibre tables themselves are the algebraic tables. A first record field carries the gauge (`CutGaugeMStatement`), the
standard cups having unitary blocks (`cupKB_unitary_of_cupStandard`); the finitely many numbers above (`cutNumsR`) are
algebraic by the inputs (`isAlgebraic_of_mem_cutNumsR`), so a record field covers them, with its section taken on the
range of its embedding; the gauge passes between the two fields (`cutGaugeM_of_field`), its fields depending on the
record field only through the letters and the cups. So the records assembly at the cut holds when the coherent
matrix-unit gauges exist (`cutAssemblyStatement_of_gauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart recordZPalette recordZCodeOps recordZLetterBends)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section GaugeHelpers

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {Dp : ℕ} (C : CodeFibre P.fibre Dp)

/-- **The components of a map with a code leg in a gauge given on the letters by matrices with entries in `K` have
their entries in `K`** when they have them before the gauge. -/
theorem codeCompOf_gauge_entriesIn {K : Subfield ℂ} (hK : ∀ z ∈ K, star z ∈ K)
    (V : ∀ (x : Option ι) (a b : J₀), Matrix (R.Idx (.letter x) a b) (R.Idx (.letter x) a b) ℂ)
    (hV : ∀ x a b, (V x a b)ᴴ * V x a b = 1 ∧ V x a b * (V x a b)ᴴ = 1) (hVa : ∀ x a b, EntriesIn K (V x a b))
    {X Y : Word (Option ι)} (f : F.homSpan X (.tensor codeLetter Y)) (a c : J₀) (i : Fin Dp)
    (h : EntriesIn K (codeCompOf C f a c i)) :
    EntriesIn K (codeCompOf (CodeFibre.gauge P (FibreGauge.ofLetters R V hV) C) f a c i) := by
  rw [codeCompOf_gauge]
  exact ((letterU_entriesIn R V hVa Y a c).mul h).mul
    (EntriesIn.conjTranspose hK (letterU_entriesIn R V hVa X a c))

end GaugeHelpers

section IotaHelpers

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} (σ' : Fin T.letters → ι) {Gy : Option ι → Type}
  (ιg : Gy (someL σ' (ρ.letter .even)) → Gy (someL σ' (ρ.letter .even)))

/-- The partner tags at the cut are an involution when those of `A` are. -/
theorem cutIota_invol (h : Function.Involutive ιg) (v : Gy (someL σ' (ρ.letter .even))) :
    cutIota ρ σ' ιg _ (cutIota ρ σ' ιg _ v) = v := by
  rw [cutIota_A]
  exact h v

/-- The partner tags at the cut invert the grades when those of `A` do. -/
theorem cutIota_grade {G : Type} [CommGroup G] (grOf : ∀ y, Gy y → G) (h : ∀ g, grOf _ (ιg g) = (grOf _ g)⁻¹)
    (v : Gy (someL σ' (ρ.letter .even))) : grOf _ (cutIota ρ σ' ιg _ v) = (grOf _ v)⁻¹ := by
  rw [cutIota_A]
  exact h v

end IotaHelpers

section Generators

/-- **The entries of a matrix**, as a finite set of numbers. -/
def entrySet {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : Finset ℂ :=
  Finset.univ.image fun ij : m × n => A ij.1 ij.2

/-- Every entry of a matrix lies in its entry set. -/
theorem mem_entrySet {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (i : m) (j : n) :
    A i j ∈ entrySet A :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- Every entry of a matrix with algebraic entries is algebraic. -/
theorem isAlgebraic_of_mem_entrySet {m n : Type} [Fintype m] [Fintype n] {A : Matrix m n ℂ}
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) {z : ℂ} (hz : z ∈ entrySet A) : IsAlgebraic ℚ z := by
  obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp hz
  exact hA ij.1 ij.2

/-- The entries of a matrix lie in a subfield containing a finite set that holds them. -/
theorem entriesIn_of_entrySet {K : Subfield ℂ} {S : Finset ℂ} (hS : ∀ z ∈ S, z ∈ K) {m n : Type} [Fintype m]
    [Fintype n] {A : Matrix m n ℂ} (h : entrySet A ⊆ S) : EntriesIn K A :=
  fun i j => hS _ (h (mem_entrySet A i j))

/-- **The numbers of the suffixes of a word**: the union of the numbers `E x w` over its suffixes `x :: w`. -/
def sufGen {n : ℕ} (E : Fin n → List (Fin n) → Finset ℂ) : List (Fin n) → Finset ℂ
  | [] => ∅
  | x :: w => E x w ∪ sufGen E w

/-- The entry sets of the suffixes of a word are contained in its generated entry set. -/
theorem subset_sufGen {n : ℕ} (E : Fin n → List (Fin n) → Finset ℂ) {x : Fin n} {w : List (Fin n)} :
    ∀ {u : List (Fin n)}, (x :: w) <:+ u → E x w ⊆ sufGen E u
  | [], h => absurd (List.suffix_nil.mp h) (List.cons_ne_nil _ _)
  | y :: u, h => by
    rcases List.suffix_cons_iff.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Finset.subset_union_left
    · exact (subset_sufGen E h).trans Finset.subset_union_right

/-- The generated entry sets of algebraic families consist of algebraic numbers. -/
theorem isAlgebraic_of_mem_sufGen {n : ℕ} (E : Fin n → List (Fin n) → Finset ℂ) :
    ∀ {u : List (Fin n)}, (∀ x w, (x :: w) <:+ u → ∀ z ∈ E x w, IsAlgebraic ℚ z) →
      ∀ {z : ℂ}, z ∈ sufGen E u → IsAlgebraic ℚ z
  | [], _, z, hz => absurd hz (Finset.notMem_empty z)
  | x :: w, hE, z, hz => (Finset.mem_union.mp hz).elim (hE x w (List.suffix_refl _) z)
      (isAlgebraic_of_mem_sufGen E fun x' w' h => hE x' w' (h.trans (List.suffix_cons x w)))

/-- A number of a set defined by cases on a proposition lies in the set at a proof. -/
theorem exists_of_mem_dite {p : Prop} {_ : Decidable p} {s : p → Finset ℂ} {z : ℂ}
    (hz : z ∈ (if h : p then s h else ∅)) : ∃ h : p, z ∈ s h := by
  by_cases h : p
  · rw [dite_eq_left h] at hz
    exact ⟨h, hz⟩
  · rw [dite_eq_right h] at hz
    exact absurd hz (Finset.notMem_empty z)

/-- If `p` holds and `z ∈ s h`, then `z` lies in `if h : p then s h else ∅`. -/
theorem mem_dite_of {p : Prop} {_ : Decidable p} {s : p → Finset ℂ} {z : ℂ} (h : p) (hz : z ∈ s h) :
    z ∈ (if h : p then s h else ∅) := by
  rw [dite_eq_left h]
  exact hz

end Generators

/-- **The existence of coherent matrix-unit gauges at the cut** (`CutGaugeMStatement`) for all their data. -/
def CutGaugeMExists : Prop :=
  ∀ {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
    (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
    {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
    (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B]
    (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    {G' : Type} [Fintype G'] [DecidableEq G']
    (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (ιg : G' → G') (blkOf : G' → Blk × Blk)
    (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
      (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ) (K : ℕ),
    CutGaugeMStatement ρ P σ' LB ML MR TA ιg blkOf PX (K := K)

section Assembly

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

open scoped Notation.BPal_QB_etc Notation.BOps SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q
  Notation.PSig_2 Notation.KR Notation.GG_PΦ Notation.PG_RMat_etc Notation.MFr_MTup

/-- The components of the reader of the letter `A` at the cut are its tags (`CutRecordCore.hRQA`). -/
theorem cutRecord_hRQA [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : Fin (physTables T R).letters) (v : Fin I.D)
    (b c : I.J₀) (hx : IsSortT (physRoles T R) x) (hX : ∀ o, (physRoles T R).letter (.odd o) ≠ x) :
    codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v) = I.Tf (PL x) (I.tagIx x v) b c := by
  rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
  · exact I.hRQA v b c
  · exact absurd rfl (hX o)

/-- The components of the support of the reader of the letter `A` at the cut are its tags
(`CutRecordCore.h_rq_al`). -/
theorem cutRecord_hRQAl [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : Fin (physTables T R).letters) (v : Fin I.D)
    (b c : I.J₀) (hx : IsSortT (physRoles T R) x) (hX : ∀ o, (physRoles T R).letter (.odd o) ≠ x) :
    codeCompOf I.C ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c (I.e v) = I.Tf (PL x) (I.tagIx x v) b c := by
  rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
  · exact I.toCutRecordCore.h_rq_al v b c
  · exact absurd rfl (hX o)

/-- The supports of the readers of the sort letters at the cut absorb the readers on both sides
(`CutRecordCore.hAbsQ_even`, `CutRecordCore.hAbsQ_odd`). -/
theorem cutRecord_hAbsQ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : Fin (physTables T R).letters) (v : Fin I.D)
    (b c : I.J₀) (hx : IsSortT (physRoles T R) x) :
    codeCompOf I.C ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c (I.e v) *
          codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v) =
        codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v) ∧
      codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v) *
          codeCompOf I.C ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c (I.e v) =
        codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v) := by
  rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
  · exact I.toCutRecordCore.hAbsQ_even v b c
  · exact I.toCutRecordCore.hAbsQ_odd o v b c

/-- **The coefficients of the frames at the cut lie in the range of the embedding** (Lemma 17.26;
`coef_mem_of_entriesIn`) in a gauge of the fibre whose tensor maps along the suffixes of the words of the atoms,
joinings, unitors, coupon maps and components of the readers and of their supports have their entries there. -/
theorem cutRecord_coefInclusion [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (gg : FibreGauge I.Rg)
    (hK : ∀ z ∈ KR, star z ∈ KR)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D →
      Matrix (Fin (pdim (PlainPalette.fibre (I.Pp.gauge gg)) PL x))
        (Fin (pdim (PlainPalette.fibre (I.Pp.gauge gg)) PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BPal (PlainPalette.fibre (I.Pp.gauge gg)) (CodeFibre.gauge I.Pp gg I.C) I.toCutPalData.RQl QBl I.e z =
        ptAt (PlainPalette.fibre (I.Pp.gauge gg)) PL Pt (List.ofFn z))
    (hQl : ∀ x b c i,
      EntriesIn KR (codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c i))
    (hQ : ∀ x b c i, EntriesIn KR (codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : I.J₀),
      EntriesIn KR ((PlainPalette.fibre (I.Pp.gauge gg)).map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn KR ((PlainPalette.fibre (I.Pp.gauge gg)).map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (hG : ∀ c h b d,
      EntriesIn KR ((PlainPalette.fibre (I.Pp.gauge gg)).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d))
    (hJ : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PlainPalette.fibre (I.Pp.gauge gg)).J (ofList PL [x]) (ofList PL w) b c))
    (hA : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PlainPalette.fibre (I.Pp.gauge gg)).map (appInv (F := BPal) PL [x] w) b c))
    (hJL : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PlainPalette.fibre (I.Pp.gauge gg)).J (.letter (PL x)) (ofList PL w) b c)) :
    CoefInclusion (physRoles T R) (physRoleOf T R) (PlainPalette.fibre (I.Pp.gauge gg)) PL R.L.complexEmbedding Pt Pt
      (fun z => physFam T R BPal (gRZ T R I.Z) GB (PlainPalette.fibre (I.Pp.gauge gg))
        (fun x v b c => codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) z) :=
  fun a z b c o i => RingHom.mem_fieldRange.mp (coef_mem_of_entriesIn (T := T) (R := R) (F := BPal)
    (Φ := PlainPalette.fibre (I.Pp.gauge gg)) (C := CodeFibre.gauge I.Pp gg I.C) (O := BOps)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := QBl) (RQ := I.RQ) (h_rq := QB) (gR := gRZ T R I.Z) (hgR := GB)
    (hzero := rReal_zero_cutPalB I.toCutPalData) (hO := I.hO.gauge) (hK := hK) (e := I.e) (Pt := Pt) (hPj := hPj)
    (hQl := hQl) (hQ := hQ) (hU := hU) (hG := hG) (hJ := hJ) (hA := hA) (hJL := hJL) (a := a) (z := z) (b := b)
    (c := c) (o := o) (i := i))

set_option hygiene false in
local notation "gΦ" => (PlainPalette.fibre (I.Pp.gauge gg))

set_option hygiene false in
local notation "gMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge gg)) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))

set_option hygiene false in
local notation "gRd" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v))

set_option hygiene false in
local notation "gPG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge gg)).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
local notation "gW" => (tableVec gMat (recTagA (PlainPalette.fibre (I.Pp.gauge gg)) (physLetterT T R) gRd gPG t₀))

/-- **The entries of the fibre tables at the cut lie in the range of the embedding** (Lemma 17.26; `recMat_entriesIn`,
`recTagA_entriesIn`) in a gauge of the fibre whose coupon maps, joinings along the words of the coupons, components of
the readers and read projections have their entries there. -/
theorem cutRecord_tables_entries [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hRf : ∀ z ∈ KR, R.L.complexEmbedding (R.f z) = z) (gg : FibreGauge I.Rg) (hK : ∀ z ∈ KR, star z ∈ KR)
    (hG : ∀ c h b d, EntriesIn KR ((gΦ).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d))
    (hJL : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : I.J₀, EntriesIn KR ((gΦ).J (.letter (PL x)) (ofList PL w) b c))
    (hQ : ∀ x b c i, EntriesIn KR (codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c i))
    (hP : ∀ x b c, EntriesIn KR (gPG x b c)) (t₀ : Fin I.D) :
    ∀ s, R.L.complexEmbedding (R.f (gW s)) = gW s := by
  refine fun s => hRf _ ?_
  rcases s with ⟨k, i, j⟩ | ⟨a, t, i, j⟩
  · exact recMat_entriesIn (T := T) (R := R) (F := BPal) (Φ := gΦ) (gR := gRZ T R I.Z) (hgR := GB)
      (hK := hK) (hG := hG) (hJL := hJL) (k := k) i j
  · exact recTagA_entriesIn (T := T) (R := R) (F := BPal) (Φ := gΦ) (C := CodeFibre.gauge I.Pp gg I.C)
      (RQ := I.RQ) (h_rq := QB) (hK := hK) (e := I.e) (hQ := hQ) (PR := gPG) (hPR := hP) (t₀ := t₀) (x := a) (t := t)
      i j

/-- **The tags of the fibre tables at the cut resolve the identity** (`recTagA_complete`) in every gauge of the fibre:
the components of the readers resolve the read projections (`CutRecordCore.hRQsum`). -/
theorem cutRecord_tables_complete [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (gg : FibreGauge I.Rg)
    (t₀ : Fin I.D) : ∀ a, ∑ i, vecTag gW a i = 1 := fun a =>
  (congrArg (fun tg => ∑ i, tg a i) (vecTag_tableVec _ _)).trans
    (recTagA_complete (R := gRd) (P := gPG) (t₀ := t₀) (hR := fun x b c =>
      codeCompOf_gauge_sum_map I.Pp gg I.C ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c ⟨I.RQ x, (QB x).mem⟩ I.e
        (I.hRQsum x b c)) (x := a))

/-- **On closed expressions the fibre tables at the cut give the values of the tables whose tags are the components of
the readers** (Theorem 17.23; `taggedValue_recTagA`) in every gauge of the fibre: the
read projections are idempotent and absorb the components (`CutRecordCore.hRPidem`, `CutRecordCore.hRQP`). -/
theorem cutRecord_tables_closed [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (gg : FibreGauge I.Rg)
    (t₀ : Fin I.D) :
    ∀ (E : Expr (physTables T R).signature [] []) {d : ℕ} (t : Fin (tagCount E) → Fin d) (c : ℂ), IsAlgebraic ℚ c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => I.D) (pdim (gΦ) PL) gMat (recTag (gΦ) (physLetterT T R) gRd) E ℓ
        () ()) t = c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => I.D) (pdim (gΦ) PL) (vecMat gW) (vecTag gW) E ℓ () ()) t = c := by
  intro E _ t _ _ h
  have hPi : ∀ x b c, gPG x b c * gPG x b c = gPG x b c := fun x b c =>
    gauge_map_idem I.Pp gg ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c (I.hRPidem x b c)
  have hRP : ∀ x t b c, gRd x t b c * gPG x b c = gRd x t b c ∧ gPG x b c * gRd x t b c = gRd x t b c :=
    fun x t b c => codeCompOf_gauge_absorb I.Pp gg I.C ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c ⟨I.RQ x, (QB x).mem⟩
      (I.e t) (I.hRQP x t b c)
  refine (congrArg₂ (fun M Tg => tupleTagged E (fun ℓ => taggedValue (fun _ => I.D) (pdim (gΦ) PL) M Tg E ℓ () ()) t)
    (vecMat_tableVec _ _) (vecTag_tableVec _ _)).trans ((congrArg (fun f => tupleTagged E f t) (funext fun ℓ =>
      congrFun (congrFun (taggedValue_recTagA I.toCutPalData T R (gΦ) gRd t₀ hPi hRP E ℓ) ()) ())).trans h)

/-- **The typed record evaluation from the inputs at the cut and a coherent matrix-unit gauge on the record field**
(Lemma 17.27): when the embedding of the record field reaches the entries of the gauge, of the tensor maps of the
fibre on the suffixes of the words of the atoms, of the fibres of the joinings, of the unitors of the letters and of
the coupon maps at refined tags, of the components of the controlled projectors and of the fibres of the read
projections, and the scales of the controlled projectors, and its section is a section on the range of its embedding
(`hRf`), the physical record tables have a typed record evaluation with its entries at the face labels
(`nonempty_faceEntries_cutM`). This is the case
of blocks of type M, with multiplicity one on the corners of `A` (`hμ`), and even matrix units (`hπ`), where the edge
carries the units without a sign (`CutRecordCore.hmEdge_even`). -/
theorem nonempty_faceEntries_cutRecord [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) (hπ : ∀ i p, I.upar i p = 0) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra))
    (hRf : ∀ z ∈ KR, R.L.complexEmbedding (R.f z) = z)
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX)
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := BPal) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D), EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ KR)
    (hPK : ∀ x (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m)) :
    Nonempty (FaceEntries P) ∧
      SymPlGH.Paper.Section17Scheme.RecordsMeans (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C)
        I.e (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL)
        (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
          (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
            (gRZ T R I.Z) fun c h => (GB c h).mem)
          (rootScale I.J₀ (physRoles T R)))
        (recTag (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
          (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
            codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c
              (I.e v)))
        (fun G => compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) := by
  have : Nonempty I.J₀ := ⟨I.x₀⟩
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have hK : ∀ z ∈ KR, star z ∈ KR := fun z hz => PhysRecordField.star_mem_range R hz
  have hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := BPal) (0 : Mat (BPal).dim X Y) :=
    rReal_zero_cutPalB I.toCutPalData
  -- the data of the coordinates from the gauge
  let dflt : ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Gy y := fun y l l' i =>
    Classical.choice (nonempty_tag I.Tf I.grOf (· = cutL .even) I.TF y l l' i)
  let fam := cutFam (physRoles T R) (physLetterT T R) famA dflt
  have hMA : I.M (cutL .even) = I.B * I.B := by rw [I.hMA, hμ, Nat.mul_one]
  let mult := multMU (physRoles T R) (physLetterT T R) hMA I.hM rowA colA
  let rowI := mergeAX (physRoles T R) (physLetterT T R) rowA rowX 0
  let colI := mergeAX (physRoles T R) (physLetterT T R) colA colX 0
  let blkXM := mergeAX (physRoles T R) (physLetterT T R) (fun l m c => I.blkOf (famA l m c)) blkX
    (I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0))
  let multXM := mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => m₀) multX m₀
  let liveI := mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => true) liveX true
  let ιAM := cutIota (physRoles T R) (physLetterT T R) (I.ιA (cutL .even))
  have H : GaugeTags (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp GG (physLetterT T R) I.Tf I.grOf
      (· = cutL .even) fam mult I.tagIx :=
    gaugeTagsM (ρ := physRoles T R) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp)
      (σ' := physLetterT T R) (LB := cutLB T R) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even))
      (tagIx := I.tagIx) (ML := I.mL) (MR := I.mR) (ιg := I.ιA (cutL .even)) (blkOf := I.blkOf) (V := V)
      (famA := famA) (rowA := rowA) (colA := colA) (blkX := blkX) (rowX := rowX) (colX := colX) (multX := multX)
      (liveX := liveX) (πX := πX) (dflt := dflt) (TF := I.TF) (hMA := hMA) (hone := I.hone) (hsub := I.hsub)
      (hM := I.hM) (hGM := hGM)
      (hsortTagged := fun x hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · rfl
        · exact absurd rfl (hX o))
      (htagGrade := fun x v hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · exact I.htagGrade v
        · exact absurd rfl (hX o))
      (hxShift := fun b l l' i => cutTrXL_smul b (I.hxShift b l l' i)) (hlines := I.hlines)
  -- the index slots at the cut
  have hexM := cutM_hexM (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  have hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  have hL := cutM_hL (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hR := cutM_hR (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  -- the encodings of the strands
  let N₁ := Fintype.card (Σ x : Fin (physTables T R).letters, I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x)))
  let N₂ := Fintype.card (Σ x : Fin (physTables T R).letters, I.J₀ × I.Gy (PL x) × Fin I.B)
  let N₃ := Fintype.card (CutXSlot I.J₀ I.Blk I.B)
  let N₄ := Fintype.card (I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx)
  let n := N₁ + N₂ + N₃ + N₄ + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have h₁ : N₁ ≤ n := (((Nat.le_add_right N₁ N₂).trans (Nat.le_add_right _ N₃)).trans (Nat.le_add_right _ N₄)).trans
    (Nat.le_add_right _ 1)
  have h₂ : N₂ ≤ n := (((Nat.le_add_left N₂ N₁).trans (Nat.le_add_right _ N₃)).trans (Nat.le_add_right _ N₄)).trans
    (Nat.le_add_right _ 1)
  have h₃ : N₃ ≤ n := ((Nat.le_add_left N₃ (N₁ + N₂)).trans (Nat.le_add_right _ N₄)).trans (Nat.le_add_right _ 1)
  have h₄ : N₄ ≤ n := (Nat.le_add_left N₄ (N₁ + N₂ + N₃)).trans (Nat.le_add_right _ 1)
  let enc : ∀ x : Fin (physTables T R).letters, I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x)) ↪ Fin n := fun x =>
    embFin _ ((Fintype.card_le_of_embedding (Function.Embedding.sigmaMk (β := fun x : Fin (physTables T R).letters =>
      I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x))) x)).trans h₁)
  let encA : ∀ x : Fin (physTables T R).letters, I.J₀ × I.Gy (PL x) × Fin I.B ↪ Fin n := fun x =>
    embFin _ ((Fintype.card_le_of_embedding (Function.Embedding.sigmaMk (β := fun x : Fin (physTables T R).letters =>
      I.J₀ × I.Gy (PL x) × Fin I.B) x)).trans h₂)
  let encE : CutXSlot I.J₀ I.Blk I.B ↪ Fin n := embFin _ h₃
  let encX : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx ↪ Fin n := embFin _ h₄
  have : Nonempty (I.Gl × Fin n) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin n)) := ⟨Fintype.card_ne_zero⟩
  let crd : I.Gl × Fin n ↪ Fin (Fintype.card (I.Gl × Fin n)) := (Fintype.equivFin _).toEmbedding
  -- the controlled projectors
  have hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BPal PΦ PC I.toCutPalData.RQl QBl I.e z = ptAt PΦ PL PPt (List.ofFn z) := fun z =>
    physPj_gauge T R BPal I.Pp GG I.C I.toCutPalData.RQl QBl I.e I.tagTr I.lineR cutTrXL I.Tf I.grOf (· = cutL .even)
      fam mult I.tagIx H (cutRecord_hRQAl T I R) z
  -- the entries of the gauged fibre lie in the range of the embedding
  have hQ : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.RQ x, (QB x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_gauge_entriesIn I.C hK V hGM.unitary hVK _ b c i
      ((congrArg (fun j => EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c j))
        (I.e.apply_symm_apply i)).mp (hQK x b c (I.e.symm i)))
  have hQl : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_smul_entriesIn PC (inv_mem (hSK x)) ⟨I.RQ x, (QB x).mem⟩ b c i (hQ x b c i)
  have hPGe : ∀ x b c, EntriesIn KR (PG x b c) := fun x b c =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hPK x b c)
  have hUe : ∀ (x : Fin (physTables T R).letters) (b c : I.J₀),
      EntriesIn KR ((PΦ).map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn KR ((PΦ).map ⟨_, mem_unitR' (.letter (PL x))⟩ b c) := fun x b c =>
    ⟨gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hUK x b c).1,
      gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hUK x b c).2⟩
  have hGe : ∀ c h b d, EntriesIn KR ((PΦ).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d) := fun c h b d =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b d (hGK c h b d)
  have hJe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (ofList PL [x]) (ofList PL w) b c) := fun a x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK a.1 x w h b c).2.1
  have hAe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).map (appInv (F := BPal) PL [x] w) b c) := fun a x w h b c =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hJK a.1 x w h b c).2.2
  have hJLe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun a x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK a.1 x w h b c).1
  have hJLc : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun k x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK (Fin.castAdd _ k) x w
      (h.imp (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_input_coupon _ k)).mpr h')
        (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_output_coupon _ k)).mpr h')) b c).1
  -- the tag of the tables carrying the rest of the read projections
  let t₀ : Fin I.D := ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
  refine nonempty_faceEntries_cutM (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := BOps)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := QBl) (RQ := I.RQ) (h_rq := QB) (gR := gRZ T R I.Z) (hgR := GB)
    (hzero := hzero) (e := I.e)
    (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf)
    (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx) (enc := enc) (H := H) (crd := crd)
    (rowI := rowI) (colI := colI) (blkX := blkXM) (multX := multXM) (liveI := liveI) (encA := encA) (encE := encE)
    (encX := encX)
    (ιA := ιAM) (ML := I.mL) (MR := I.mR) (hexM := ?hexM) (hinjA := ?hinjA) (hinjX := ?hinjX) (hL := ?hL)
    (hR := ?hR) (x₀ := I.x₀) (hO := ?hO) (finite := ?finite) (hL₀ := ?hL₀) (hιA := ?hιA) (hιg := ?hιg)
    (hAdual := ?hAdual) (hXdual := ?hXdual) (hXtr := ?hXtr) (hLdual := ?hLdual) (LB := cutLB T R)
    (hcupM := ?hcupM) (hRQA := ?hRQA) (h_rq_al := ?h_rq_al) (hRQX := ?hRQX) (h_rq_xl := ?h_rq_xl) (hQL := ?hQL)
    (hQR := ?hQR) (hQLl := ?hQLl) (hQRl := ?hQRl) (hAbsQ := ?hAbsQ) (hliveA := ?hliveA)
    (PXf := fun o b c => I.readProjL R (.odd o) b c) (hPXlive := ?hPXlive) (hQPXl := ?hQPXl)
    (htrXL := ?htrXL) (htagIx := ?htagIx) (blkXv := I.blkXv) (h_rq_xblkl := I.toCutRecordCore.h_rq_xblkl)
    (hRQXblk := I.hRQXblk)
    (hmulL := fun o => (I.hmActX o).mulL) (hmulR := fun o => (I.hmActX o).mulR)
    (hcommLR := fun o => (I.hmActX o).commLR) (Im := I.impl) (upar := fun _ _ => 0)
    (parP := fun _ _ _ _ => 0) (lamL := fun _ _ => 0) (hU := ?hU) (wIm := fun _ _ => 0)
    (hIm := fun _ _ _ _ h => absurd (add_zero (0 : ZMod 2)).symm h) (Γc := fun _ _ => 0) (hgΓ := ?hgΓ)
    (hΓt := ?hΓt) (frSh := fun _ _ _ => 0) (parI := fun _ => 0) (parS := fun _ => 0) (hpar := fun _ _ => rfl)
    (hpE := fun _ _ _ => rfl) (blkA := fun g => (I.blkOf g).1) (hblkA := ?hblkA)
    (hpA := fun _ _ _ => rfl) (hp0 := rfl) (hpU := fun _ _ => rfl)
    (hΓX := fun _ _ => by simp) (hfrL := fun _ _ _ _ _ _ _ _ => by simp) (hfrRL := fun _ _ _ _ _ _ _ => by simp)
    (hplainL := fun _ _ _ _ _ _ => by simp) (hBlk := ?hBlk) (hGL := ?hGL)
    (hroot := ?hroot)
    (hCI := ?hCI) (h4C := ?h4C) (w := tableVec RMat (recTagA PΦ (physLetterT T R) RdF PG t₀)) (hf := ?hf)
    (hw := ?hw)
    (htrans10 := ?htrans10) (htrans4 := ?htrans4)
  case hexM => exact hexM
  case hinjA => exact hinjA
  case hinjX => exact hinjX
  case hL => exact hL
  case hR => exact hR
  case hO => exact I.hO
  case finite => exact I.toCutPalData.finiteB
  case hL₀ =>
    exact loopAverage_of_labels I.C I.x₀ (ω_rRealB I.toCutPalData) I.Mk I.hMk I.hpass I.y I.qw I.hqw
      I.toCutRecordCore.hdep_b I.hwt
  case hιA => exact cutIota_invol (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.hιA
  case hιg => exact cutIota_grade (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.grOf I.hιg
  case hAdual => exact cutM_hAdual (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  case hXdual => exact cutM_hXdual (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  case hXtr => exact cutTrXL_dual
  case hLdual => exact I.hLdual
  case hcupM =>
    have hc := cutM_hcupM (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf) (tagIx := I.tagIx) (dflt := dflt)
      (m₀ := m₀) (enc := enc) (encA := encA) (encE := encE) (encX := encX) (hσ := hσ) (hGM := hGM) (hιg := I.hιA)
      (hιgr := I.hιg) (mult := mult) (hXtr := cutTrXL_dual)
    intro x l m s' t hs' ht
    exact hc x l m s' t hs' ht
  case hRQA => exact cutRecord_hRQA T I R
  case h_rq_al => exact cutRecord_hRQAl T I R
  case hRQX => exact I.hRQX
  case h_rq_xl => exact fun o v b c hc => I.toCutRecordCore.h_rq_xl o v b c hc
  case hQL => exact fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm
  case hQR => exact fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm
  case hQLl => exact fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm
  case hQRl => exact fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm
  case hAbsQ => exact cutRecord_hAbsQ T I R
  case hliveA => exact cutM_liveA (physRoles T R) (physLetterT T R) liveX
  case hPXlive => exact fun o b c => cutM_projX (Tf := I.Tf) (hσ := hσ) (hGM := hGM) (b := o) (l := b) (m := c)
  case hQPXl => exact fun o v b c => ⟨(I.h_rq_pl _ v b c).2, (I.h_rq_pl _ v b c).1⟩
  case htrXL => exact cutTrXv_smul I.tagTr
  case htagIx => exact I.htagIx
  case hgΓ =>
    intro x a b
    have g0 : ∀ {m : Type} [Fintype m] [DecidableEq m], SymPlGH.Algebra.Super.gradingOp (fun _ : m => (0 : ZMod 2)) =
        1 := by
      intro m _ _
      simp only [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one]
    rw [g0, Matrix.mul_one, (FibreGauge.U_unitary GG _ a b).2]
    show 1 = (letterCol PΦ (someL (physLetterT T R)) x a b)ᴴ * SymPlGH.Algebra.Super.gradingOp (fun _ => 0) *
      letterCol PΦ (someL (physLetterT T R)) x a b
    rw [g0, letterCol_conj_one]
  case hΓt =>
    intro x v
    simp only [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one,
      Matrix.one_mul, Matrix.mul_one]
  case hU =>
    refine CouponUnitLaws.of_even T R BPal I.Pp (gRZ T R I.Z) GB I.mL I.mR ?_
    exact ⟨fun h a c i p q => ⟨(I.hmCopy R h i p q a c).2.1, (I.hmCopy R h i p q a c).2.2⟩,
      fun b h a c i p q => I.hmSplit R b h i p q a c, fun b h a c i p q => I.hmCup R b h i p q a c,
      fun b h a c i p q => I.hmCap R b h i p q a c,
      fun b h a c i p q => I.toCutRecordCore.hmEdge_even hπ R b h i p q a c,
      fun r h a c i p q => by
        have e := I.hmEvenField R r h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e,
      fun r b h a c i p q => by
        have e := I.hmOddField R r b h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e,
      fun r b h a c i p q => by
        have e := I.hmOddLeaf R r b h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e, fun bw h a c i p q => I.hmBlock R bw h i p q a c,
      fun ℓ b h a c i p q => by
        have e := I.hmExch R ℓ b h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e⟩
  case hblkA =>
    intro t
    obtain ⟨⟨⟨l, m⟩, c⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter .even)).surjective t
    rw [coreT_totEquiv]
    simp only [blkXM, fam, ιAM]
    rw [congrFun (congrFun (congrFun (mergeAX_A (physRoles T R) (physLetterT T R)
        (fun l m c => I.blkOf (famA l m c)) blkX _) l) m) c,
      congrFun (congrFun (congrFun (cutFam_A (physRoles T R) (physLetterT T R) famA dflt) l) m) c,
      cutIota_A (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)), I.hιblk]
    rfl
  case hBlk => exact fun bw => physLegLaw_blockB I.toCutPalData T R bw
  case hGL =>
    exact physGuardLaws_gauge (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (gR := gRZ T R I.Z)
      (hgR := GB) (hzero := hzero) (rdF := RdF) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL)
      (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx)
      (ptX := PtX) (H := H) (hGRcopy := I.hGRcopy R) (hGRcounit := I.hGRcounit R)
  case hroot =>
    exact physRoot_gauge (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (gR := gRZ T R I.Z)
      (hgR := GB) (hzero := hzero) (rdF := RdF) (H := H) (crd := crd) (Fr := MFr) (tup := MTup) (hFr := rfl)
      (hGRroot := I.hGRroot R)
  case hCI => exact cutRecord_coefInclusion T I R GG hK PPt hPj hQl hQ hUe hGe hJe hAe hJLe
  case h4C => exact fun G => physH4C_gRZB I.toCutPalData T R PΦ G
  case hf => exact cutRecord_tables_entries T I R hRf GG hK hGe hJLc hQ hPGe t₀
  case hw => exact cutRecord_tables_complete T I R GG t₀
  case htrans10 => exact cutRecord_tables_closed T I R GG t₀
  case htrans4 =>
    exact fun E c₁ _ _ _ h => (congrArg (fun M => c₁ * Expr.value (pdim PΦ PL) M E () ())
      (vecMat_tableVec _ (recTagA PΦ (physLetterT T R) RdF PG t₀))).trans h

/-- **A coherent matrix-unit gauge at the cut passes between record fields**: its fields involve the record field
only through the letters and the cups of the physical record tables. -/
theorem cutGaugeM_of_field [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra extra' : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (R' : PhysRecordField P (physCover T extra'))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (h : CutGaugeM (physRoles T R') I.Pp (physLetterT T R') (cutLB T R') I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R' (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX) :
    CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX :=
  ⟨h.unitary, h.alg, h.diag_a, h.injA, h.rowsA, h.colsA, h.leftA, h.rightA, h.cupA, h.partnerA, h.injX, h.rowsX,
    h.colsX, h.leftX, h.rightX, h.projX, h.partnerX, h.livePartnerX, h.cupX1, h.cupX0, h.lines⟩

set_option hygiene false in
local notation "SG" => (cutSig Lf hdiag scale frt hr₀ hrh₀ hW₀)

open Classical in
/-- **The numbers a record field must cover for the assembly at the cut**, given a gauge `V` found on a record field
`R₁`: the entries of the gauge; along the suffixes of the words of the atoms, of the tensor maps of the fibre and of the
joinings; of the unitors of the letters; of the coupon maps at refined tags; and of the components of the controlled
projectors at the opened points of the tags. -/
def cutNums [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R₁ : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ) :
    Finset ℂ :=
  (Finset.univ.biUnion fun y : PLetter Lf.period => Finset.univ.biUnion fun l : I.J₀ =>
      Finset.univ.biUnion fun m : I.J₀ => entrySet (V y l m)) ∪
    (Finset.univ.biUnion fun a : Fin (SG).coupons =>
      sufGen (fun x w => Finset.univ.biUnion fun l : I.J₀ => Finset.univ.biUnion fun m : I.J₀ =>
          entrySet (I.Rg.J (.letter (cutLt x)) (ofList cutLt w) l m) ∪
            entrySet (I.Rg.J (ofList cutLt [x]) (ofList cutLt w) l m) ∪
              entrySet (I.Rg.map (appInv (F := BPal) cutLt [x] w) l m)) ((SG).input a) ∪
        sufGen (fun x w => Finset.univ.biUnion fun l : I.J₀ => Finset.univ.biUnion fun m : I.J₀ =>
          entrySet (I.Rg.J (.letter (cutLt x)) (ofList cutLt w) l m) ∪
            entrySet (I.Rg.J (ofList cutLt [x]) (ofList cutLt w) l m) ∪
              entrySet (I.Rg.map (appInv (F := BPal) cutLt [x] w) l m)) ((SG).output a)) ∪
    (Finset.univ.biUnion fun x : Fin (Fintype.card (CompiledLetter Lf.period)) =>
      Finset.univ.biUnion fun l : I.J₀ => Finset.univ.biUnion fun m : I.J₀ =>
        entrySet (I.Rg.map ⟨_, mem_unitR_symm (.letter (cutLt x))⟩ l m) ∪
          entrySet (I.Rg.map ⟨_, mem_unitR' (.letter (cutLt x))⟩ l m)) ∪
    (Finset.univ.biUnion fun c : Fin (physTables T R₁).signature.coupons =>
      if h : RoleParity (physRoleOf T R₁ c) then Finset.univ.biUnion fun l : I.J₀ =>
        Finset.univ.biUnion fun m : I.J₀ =>
          entrySet (I.Rg.map ⟨gRZ T R₁ I.Z c h, (gRZ_rRealB I.toCutPalData T R₁ c h).mem⟩ l m)
      else ∅) ∪
    (Finset.univ.biUnion fun x : Fin (Fintype.card (CompiledLetter Lf.period)) =>
      Finset.univ.biUnion fun v : Fin I.D => Finset.univ.biUnion fun b : I.J₀ => Finset.univ.biUnion fun c : I.J₀ =>
        entrySet (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)))

section CutNums

variable [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R₁ : PhysRecordField P (physCover T extra))
  (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)

/-- **The numbers of `cutNums` are algebraic** when the gauge is. -/
theorem isAlgebraic_of_mem_cutNums (hV : ∀ y l m i j, V y l m i j ∈ algNum) :
    ∀ z ∈ cutNums T I R₁ V, IsAlgebraic ℚ z := by
  have hEJ : ∀ (a : Fin (SG).coupons) (u : List (Fin (Fintype.card (CompiledLetter Lf.period)))),
      (u = (SG).input a ∨ u = (SG).output a) → ∀ x w, (x :: w) <:+ u →
      ∀ z ∈ Finset.univ.biUnion (fun l : I.J₀ => Finset.univ.biUnion fun m : I.J₀ =>
          entrySet (I.Rg.J (.letter (cutLt x)) (ofList cutLt w) l m) ∪
            entrySet (I.Rg.J (ofList cutLt [x]) (ofList cutLt w) l m) ∪
              entrySet (I.Rg.map (appInv (F := BPal) cutLt [x] w) l m)), IsAlgebraic ℚ z := by
    intro a u hu x w h z hz
    have h' : (x :: w) <:+ (SG).input a ∨ (x :: w) <:+ (SG).output a := by
      rcases hu with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact isAlgebraic_of_mem_entrySet (I.hJalg a x w h' l m).1 hz
      · exact isAlgebraic_of_mem_entrySet (I.hJalg a x w h' l m).2.1 hz
    · exact isAlgebraic_of_mem_entrySet (I.hJalg a x w h' l m).2.2 hz
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨y, -, hz⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
          exact isAlgebraic_of_mem_entrySet (fun i j => mem_algNum.mp (hV y l m i j)) hz
        · obtain ⟨a, -, hz⟩ := Finset.mem_biUnion.mp hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact isAlgebraic_of_mem_sufGen _ (hEJ a _ (Or.inl rfl)) hz
          · exact isAlgebraic_of_mem_sufGen _ (hEJ a _ (Or.inr rfl)) hz
      · obtain ⟨x, -, hz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact isAlgebraic_of_mem_entrySet (I.hUalg x l m).1 hz
        · exact isAlgebraic_of_mem_entrySet (I.hUalg x l m).2 hz
    · obtain ⟨c, -, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨h, hz⟩ := exists_of_mem_dite hz
      obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
      exact isAlgebraic_of_mem_entrySet (I.hgRZalg R₁ c h l m) hz
  · obtain ⟨x, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨v, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨c, -, hz⟩ := Finset.mem_biUnion.mp hz
    exact isAlgebraic_of_mem_entrySet (fun i j => I.hRQcompAlg x v b c i j) hz

variable {K : Subfield ℂ} (hG : ∀ z ∈ cutNums T I R₁ V, z ∈ K)
include hG

/-- The gauge has its entries in a subfield holding `cutNums`. -/
theorem cutNums_V (y : PLetter Lf.period) (l m : I.J₀) : EntriesIn K (V y l m) :=
  entriesIn_of_entrySet hG fun _ hz => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨l,
      Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hz⟩⟩⟩))))

/-- The tensor maps and the joinings along the suffixes of the words of the atoms have their entries in a subfield
holding `cutNums`. -/
theorem cutNums_J (a : Fin (SG).coupons) (x : Fin (Fintype.card (CompiledLetter Lf.period)))
    (w : List (Fin (Fintype.card (CompiledLetter Lf.period))))
    (h : (x :: w) <:+ (SG).input a ∨ (x :: w) <:+ (SG).output a) (l m : I.J₀) :
    EntriesIn K (I.Rg.J (.letter (cutLt x)) (ofList cutLt w) l m) ∧
      EntriesIn K (I.Rg.J (ofList cutLt [x]) (ofList cutLt w) l m) ∧
      EntriesIn K (I.Rg.map (appInv (F := BPal) cutLt [x] w) l m) := by
  have hE : ∀ z, z ∈ entrySet (I.Rg.J (.letter (cutLt x)) (ofList cutLt w) l m) ∪
      entrySet (I.Rg.J (ofList cutLt [x]) (ofList cutLt w) l m) ∪
        entrySet (I.Rg.map (appInv (F := BPal) cutLt [x] w) l m) → z ∈ K := fun z hz =>
    hG z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, h.elim
        (fun h => Finset.mem_union_left _ (subset_sufGen _ h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hz⟩⟩)))
        (fun h => Finset.mem_union_right _ (subset_sufGen _ h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hz⟩⟩)))⟩)))))
  exact ⟨fun i j => hE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_entrySet _ i j))),
    fun i j => hE _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_entrySet _ i j))),
    fun i j => hE _ (Finset.mem_union_right _ (mem_entrySet _ i j))⟩

/-- The unitors of the letters have their entries in a subfield holding `cutNums`. -/
theorem cutNums_U (x : Fin (Fintype.card (CompiledLetter Lf.period))) (l m : I.J₀) :
    EntriesIn K (I.Rg.map ⟨_, mem_unitR_symm (.letter (cutLt x))⟩ l m) ∧
      EntriesIn K (I.Rg.map ⟨_, mem_unitR' (.letter (cutLt x))⟩ l m) := by
  have hE : ∀ z, z ∈ entrySet (I.Rg.map ⟨_, mem_unitR_symm (.letter (cutLt x))⟩ l m) ∪
      entrySet (I.Rg.map ⟨_, mem_unitR' (.letter (cutLt x))⟩ l m) → z ∈ K := fun z hz =>
    hG z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hz⟩⟩⟩))))
  exact ⟨fun i j => hE _ (Finset.mem_union_left _ (mem_entrySet _ i j)),
    fun i j => hE _ (Finset.mem_union_right _ (mem_entrySet _ i j))⟩

/-- The coupon maps at refined tags on any record field have their entries in a subfield holding `cutNums`, being the
maps on `R₁` (`gRZ_congr`). -/
theorem cutNums_C {extra' : Finset ℂ} (R : PhysRecordField P (physCover T extra'))
    (c : Fin (physTables T R).signature.coupons) (h : RoleParity (physRoleOf T R c)) (l m : I.J₀) :
    EntriesIn K (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m) := by
  have e : (⟨gRZ T R₁ I.Z c h, (gRZ_rRealB I.toCutPalData T R₁ c h).mem⟩ : (BPal).homSpan _ _) =
      ⟨gRZ T R I.Z c h, (GB c h).mem⟩ :=
    Subtype.ext (gRZ_congr (T := T) (R := R) (R' := R₁) (Z := I.Z) c h)
  have hs : entrySet (I.Rg.map ⟨gRZ T R₁ I.Z c h, (gRZ_rRealB I.toCutPalData T R₁ c h).mem⟩ l m) ⊆
      cutNums T I R₁ V := fun z hz =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
      mem_dite_of h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m,
        Finset.mem_univ _, hz⟩⟩)⟩))
  exact (congrArg (fun f => EntriesIn K (I.Rg.map f l m)) e).mp (entriesIn_of_entrySet hG hs)

/-- The components of the controlled projectors at the opened points of the tags have their entries in a subfield
holding `cutNums`. -/
theorem cutNums_Q (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : I.J₀) (v : Fin I.D) :
    EntriesIn K (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) :=
  entriesIn_of_entrySet hG fun _ hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hz⟩⟩⟩⟩)

end CutNums

/-- **The numbers a record field must cover for the assembly at the cut, with the scales and the read projections**:
those of `cutNums`, the scales of the controlled projectors and the entries of the fibres of the read projections. -/
def cutNumsR [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R₁ : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ) :
    Finset ℂ :=
  cutNums T I R₁ V ∪ Finset.univ.image I.rqScale ∪
    Finset.univ.biUnion fun x : Fin (Fintype.card (CompiledLetter Lf.period)) =>
      Finset.univ.biUnion fun l : I.J₀ => Finset.univ.biUnion fun m : I.J₀ =>
        entrySet (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m)

/-- **The numbers of `cutNumsR` are algebraic** when the gauge is. -/
theorem isAlgebraic_of_mem_cutNumsR [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra : Finset ℂ} (R₁ : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hV : ∀ y l m i j, V y l m i j ∈ algNum) : ∀ z ∈ cutNumsR T I R₁ V, IsAlgebraic ℚ z := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases Finset.mem_union.mp hz with hz | hz
    · exact isAlgebraic_of_mem_cutNums T I R₁ V hV z hz
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact I.hScaleAlg x
  · obtain ⟨x, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
    exact isAlgebraic_of_mem_entrySet (fun i j => I.hRPalg x l m i j) hz

/-- **The records assembly at the cut on blocks of type Q** (the statement; Lemma 17.27, Clifford summands): every
presentation of the normal form with record tags and inputs at the cut whose corners of `A` carry a multiplicity other
than one has a typed record evaluation. -/
def CutAssemblyQStatement : Prop :=
  ∀ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T), I.μ ≠ 1 →
    Nonempty (TypedRecordEvaluation P)

/-- **The records assembly at the cut on blocks of type Q** (`CutAssemblyQStatement`) for every presentation of the
normal form. -/
def CutAssemblyQExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0},
    CutAssemblyQStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀)

/-- **The records assembly at the cut on balanced blocks of type M** (the statement; Lemma 17.27, matrix summands
with a parity): every presentation of the normal form with record tags and inputs at the cut whose corners of
`A` carry the multiplicity one and whose matrix units are not all even has a typed record evaluation. -/
def CutAssemblyOddStatement : Prop :=
  ∀ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T), I.μ = 1 →
    ¬ (∀ i p, I.upar i p = 0) → Nonempty (TypedRecordEvaluation P)

/-- **The records assembly at the cut on balanced blocks of type M** (`CutAssemblyOddStatement`) for every
presentation of the normal form. -/
def CutAssemblyOddExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0},
    CutAssemblyOddStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀)

/-- **The records assembly at the cut on blocks of type Q, with the entries at the face labels**: every presentation of
the normal form with record tags and inputs at the cut whose corners of `A` carry a multiplicity other than one has
face entries. -/
def CutAssemblyQFaceStatement : Prop :=
  ∀ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T), I.μ ≠ 1 →
    Nonempty (FaceEntries P)

/-- **The records assembly at the cut on blocks of type Q, with the entries at the face labels**
(`CutAssemblyQFaceStatement`) for every presentation of the normal form. -/
def CutAssemblyQFaceExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0},
    CutAssemblyQFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀)

/-- **The records assembly at the cut on balanced blocks of type M, with the entries at the face labels**: every
presentation of the normal form with record tags and inputs at the cut whose corners of `A` carry the multiplicity
one and whose matrix units are not all even has face entries. -/
def CutAssemblyOddFaceStatement : Prop :=
  ∀ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T), I.μ = 1 →
    ¬ (∀ i p, I.upar i p = 0) → Nonempty (FaceEntries P)

/-- **The records assembly at the cut on balanced blocks of type M, with the entries at the face labels**
(`CutAssemblyOddFaceStatement`) for every presentation of the normal form. -/
def CutAssemblyOddFaceExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0},
    CutAssemblyOddFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀)

/-- **The records assembly at the cut, with the entries at the face labels**: every presentation of the normal form
with record tags and inputs at the cut has face entries. -/
def CutAssemblyFaceStatement : Prop :=
  ∀ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀), CutRecordInputs T →
    Nonempty (FaceEntries P)

theorem CutAssemblyQFaceExists.toExists (h : CutAssemblyQFaceExists) : CutAssemblyQExists := by
  intro _ _ _ _ _ _ _ _ _ _ _ T I hμ
  exact (h T I hμ).map FaceEntries.eval

theorem CutAssemblyOddFaceExists.toExists (h : CutAssemblyOddFaceExists) : CutAssemblyOddExists := by
  intro _ _ _ _ _ _ _ _ _ _ _ T I hμ hπ
  exact (h T I hμ hπ).map FaceEntries.eval

/-- **The records assembly at the cut on blocks of type M with even matrix units, with the entries at the face
labels**: with multiplicity one on the corners of `A`, a first record field carries a coherent
matrix-unit gauge at the cut (`CutGaugeMExists`); a record field covering the numbers of `cutNumsR`, all algebraic
(`isAlgebraic_of_mem_cutNumsR`), exists, and with its section taken on the range of its embedding it carries the gauge
(`cutGaugeM_of_field`) and the entries of the finitely many tables of the assembly; so the physical record tables have
face entries (`nonempty_faceEntries_cutRecord`). -/
theorem cutAssemblyM_faceEntries (hM : CutGaugeMExists) [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 1) (hπ : ∀ i p, I.upar i p =
      0) : Nonempty (FaceEntries P) := by
  have hMA : I.M (cutL .even) = I.B * I.B := by rw [I.hMA, hμ, Nat.mul_one]
  -- a coherent matrix-unit gauge on a first record field
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hσ₁ : Function.Injective (physLetterT T R₁) := (compiledLetterIdx Lf.period).symm.injective
  have hA : MatrixUnitActs I.mL I.mR (cutL .even) := I.hmActA
  have : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩
  have hKX : ∀ (b : Bool) (l m : I.J₀), Fintype.card (I.Rg.Idx (.letter (cutL (.odd b))) l m) ≤
      I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1 := fun b l m => by
    have h := I.hM (cutL (.odd b)) (letterX_ne_A (physRoles T R₁) (physLetterT T R₁) hσ₁ b) l m
    cases b
    · exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hLd : ∀ (ℓ : LineLetter Lf.period) (a c : I.J₀),
      Fintype.card (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a c) ≤ 1 := fun ℓ a c =>
    (I.hlines ℓ a c).trans_le (by split <;> omega)
  obtain ⟨V, famA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGM₁⟩ :=
    hM (physRoles T R₁) I.Pp (physLetterT T R₁) (cutLB T R₁) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R₁ (.odd b) l m)
      (I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1) hσ₁
      (fun g l m => I.TF.adjoint _ g l m) (fun g l m => I.TF.idem _ g l m)
      (fun g h l m hgh => I.TF.orth _ g h l m hgh) (fun l m => I.TF.sum _ l m)
      (fun g l m => (I.TF.rank _ g l m).trans_eq hMA) I.halg
      (fun g l m i p q => tagBlk_comm_units I.mL I.mR hA
        (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
        (I.Tf (cutL .even)) I.blkOf I.hTagBlk (fun g i p q l m => I.hGRm (I.grOf _ g) i p q l m) g i p q l m)
      (fun g l m => tagBlk_absorb I.mL I.mR hA
        (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
        (I.Tf (cutL .even)) I.blkOf I.hTagBlk g l m)
      I.hιA I.hιblk hA I.hmActX I.hmAlg
      (fun x l m => cupKB_unitary_of_cupStandard (physRoles T R₁) I.Pp (cutLB T R₁) x (I.hcupStd x) l m)
      (I.hC2 R₁) (I.hC3 R₁) (I.hCalg R₁) (I.hmBend R₁) hKX hLd
  -- the final record field, covering the numbers of the assembly, with its section on the range of its embedding
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsR T I R₁ V) I.htag
    (isAlgebraic_of_mem_cutNumsR T I R₁ V hGM₁.alg)
  obtain ⟨R, hRf⟩ : ∃ R : PhysRecordField P (physCover T (cutNumsR T I R₁ V)),
      ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z :=
    ⟨R₀.withRange, fun z hz => rangeSection_spec R₀.L.complexEmbedding hz⟩
  have hGR : ∀ z ∈ cutNumsR T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R (Finset.mem_union_right _ hz)
  have hG : ∀ z ∈ cutNums T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  exact (nonempty_faceEntries_cutRecord T I hμ hπ R hRf V famA rowA colA blkX rowX colX multX 0 liveX πX
    (cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁) (cutNums_V T I R₁ V hG)
    (fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m) (cutNums_U T I R₁ V hG) (cutNums_C T I R₁ V hG R)
    (fun x b c v => cutNums_Q T I R₁ V hG x b c v)
    (fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)))))
    (fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        mem_entrySet _ i j⟩⟩⟩)))).1

/-- **The records assembly at the cut from coherent matrix-unit gauges, with the entries at the face labels**: on blocks of type M with even matrix units `cutAssemblyM_faceEntries`; on blocks of type Q
`CutAssemblyQFaceStatement` (`hQ`), on balanced blocks of type M with odd matrix units `CutAssemblyOddFaceStatement`
(`hO`). -/
theorem cutAssemblyFaceStatement_of_gauge (hM : CutGaugeMExists)
    (hQ : CutAssemblyQFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀))
    (hO : CutAssemblyOddFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀)) :
    CutAssemblyFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀) := by
  intro _ T I
  by_cases hμ : I.μ = 1
  swap
  · exact hQ T I hμ
  by_cases hπ : ∀ i p, I.upar i p = 0
  swap
  · exact hO T I hμ hπ
  exact cutAssemblyM_faceEntries hM T I hμ hπ

/-- **The records assembly at the cut from coherent matrix-unit gauges**: on blocks of type M, with
multiplicity one on the corners of `A`, a first record field carries a coherent matrix-unit gauge at the cut
(`CutGaugeMExists`); a record field covering the numbers of `cutNumsR`, all algebraic (`isAlgebraic_of_mem_cutNumsR`),
exists, and with its section taken on the range of its embedding it carries the gauge (`cutGaugeM_of_field`) and the
entries of the finitely many tables of the assembly; so the physical record tables have a typed record evaluation
(`cutAssemblyM_faceEntries`), with even matrix units. On blocks of type Q the assembly is
`CutAssemblyQStatement` (`hQ`), on balanced blocks of type M with odd matrix units `CutAssemblyOddStatement` (`hO`). -/
theorem cutAssemblyStatement_of_gauge (hM : CutGaugeMExists)
    (hQ : CutAssemblyQStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀))
    (hO : CutAssemblyOddStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀)) :
    CutAssemblyStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀) := by
  intro _ T I
  by_cases hμ : I.μ = 1
  swap
  · exact hQ T I hμ
  by_cases hπ : ∀ i p, I.upar i p = 0
  swap
  · exact hO T I hμ hπ
  exact (cutAssemblyM_faceEntries hM T I hμ hπ).map FaceEntries.eval

end Assembly

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
