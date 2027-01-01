module

public import SymPlGH.Evaluation.Odd.Record.ChargedBent
public import SymPlGH.Evaluation.Odd.Record.Obligations
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadPrinter
public import SymPlGH.Evaluation.Odd.Record.ChargedKeptDatum

/-!
# The odd record inputs on the charged datum

Theorems 15.1 and 15.11, Lemmas 15.23, 15.7, 13.19, 13.25, 13.27 and 17.24.

`ResolvedChargedData D period Fr Lt letterSort reader`: the data of the odd record on the charged letters of a
resolved frame `Fr` with passages `Lt`, letter sorts and readers: the complex values of the fields, the block, the
inverse root and the seeds of the leg expansion, the root and the reading of the datum; a record field `L` with the
embedding `ι` of the field of the presentation and a section `f` of its complex embedding on the entries of the
datum and at `0`, a conjugation; the laws of the datum in complex coordinates read at the letters of charge `±1`
(`chargedResolvedDataK`: the letters `V`, `V^v` that the leg expansion keeps, Lemma 15.17), the complex values of the
fields and the block those of the presentation read in `L`, the inverse root inverse to the root `√q`, and normalised
seeds. The datum read at the kept letters in `L` (`ResolvedChargedData.baseK`) satisfies the laws of the record
datum (`baseK_laws`); it has the reference of the charged datum (`base`), and at the kept letters its passages,
readers, cups and caps.

`ChargedInputData D period`: the same data on a slot resolution of a code family, the charged carriers `V`, `W` at
every grade with the readers of the letters, and the laws of the datum at every letter; they give the data on the
resolved frame of the slot resolution (`ChargedInputData.toResolved`, and back with the laws
`ChargedInputData.ofResolved`), and the inputs of Theorem 15.1 on the charged datum (`ChargedInputData.toInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

/-- **The data of the odd record on the charged letters of a resolved frame** (for Lemma 15.17): on
a resolved frame `Fr` with passages `Lt` through the charged letters, letter sorts and readers, the complex values of
the fields, the block, the inverse root and the seeds of the leg expansion, the root and the reading of the datum; a
record field `L` with the embedding `ι` of the field of the presentation and a section `f` of its complex embedding
on the entries of the datum, a conjugation; the laws of the datum in complex coordinates, the complex values of the
fields and the block those of the presentation read in `L`, the inverse root inverse to the root, and normalised
seeds. -/
structure ResolvedChargedData (D : FramedProductData P Rp) (period : ℕ) [NeZero period] {σ : Type} [Fintype σ]
    [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (Fr : ResolvedFrame (SlotPerm slots) k)
    (Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)) (letterSort : Fin (2 * period) → σ)
    (reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ)
    where
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  /-- The field of the record contains the field of the presentation: `ι` is compatible with the complex
  embeddings. -/
  hι : ∀ x, L.complexEmbedding (ι x) = D.presentation.field.complexEmbedding x
  fields : ∀ s, Fin (shoreFields (recordPresentation D ι) s).length → Fin qP → ℂ
  block : Bool → Fin qP → Fin qP → ℂ
  invRoot : ℂ
  seed : Bool → Fin qP → ℂ
  h : Fin k → ℂ
  e : Fin k → ℂ
  f : ℂ → L.K
  conj : L.K →+* L.K
  /-- `f` is a section of the complex embedding on the entries of the datum. -/
  hf : ∀ z ∈ (chargedResolvedData period (recordPresentation D ι) (recordPalette D period ι) fields block invRoot
    seed letterSort Fr Lt reader h e).entries, L.complexEmbedding (f z) = z
  /-- `f` reads `0` as `0`. -/
  hf0 : L.complexEmbedding (f 0) = 0
  /-- The conjugation of `L` is complex conjugation. -/
  hconj : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)
  /-- The laws of the datum in complex coordinates read at the letters of charge `±1` (for Lemma 15.17): the frame, the
  root and the reading, and the passages, readers, cups and caps of the kept letters. -/
  claws : (chargedResolvedDataK period (recordPresentation D ι) (recordPalette D period ι) fields block invRoot seed
    letterSort Fr Lt reader h e).Laws
  root : L.K
  invRootL : L.K
  /-- The complex values of the fields are the fields of the presentation read in `L`. -/
  hfields : ∀ s i x, L.complexEmbedding ((shoreFields (recordPresentation D ι) s).get i x) = fields s i x
  /-- The complex values of the block are the block of the presentation read in `L`. -/
  hblock : ∀ s x y, L.complexEmbedding (blockAt (recordPresentation D ι) s x y) = block s x y
  hinv : L.complexEmbedding invRootL = invRoot
  hroot : invRootL * root = 1
  /-- The seeds of the leg expansion are unit vectors. -/
  norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort reader)

/-- The charged datum in complex coordinates. -/
abbrev complexData : ComplexRecordData :=
  chargedResolvedData period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block X.invRoot
    X.seed letterSort Fr Lt reader X.h X.e

/-- **The charged datum read in the record field.** -/
abbrev base : RecordDatum X.L :=
  X.complexData.lift X.L X.f X.conj

/-- **The charged datum read at the kept letters** in complex coordinates. -/
abbrev complexDataK : ComplexRecordData :=
  chargedResolvedDataK period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block X.invRoot
    X.seed letterSort Fr Lt reader X.h X.e

/-- `f` is a section of the complex embedding on the entries of the datum read at the kept letters. -/
theorem hfK : ∀ z ∈ X.complexDataK.entries, X.L.complexEmbedding (X.f z) = z := by
  intro z hz
  rcases chargedResolvedDataK_entries period _ _ X.fields X.block X.invRoot X.seed letterSort Lt reader X.h X.e z hz
    with hz | rfl
  · exact X.hf z hz
  · exact X.hf0

/-- **The charged datum read at the kept letters in the record field** (Lemma 15.17): the reference of the charged
datum, every letter read at its kept proxy. -/
abbrev baseK : RecordDatum X.L :=
  X.complexDataK.lift X.L X.f X.conj

/-- **The charged datum read at the kept letters satisfies the laws of the record datum.** -/
theorem baseK_laws : X.baseK.Laws :=
  X.complexDataK.lift_laws X.L X.f X.conj X.hfK X.hconj X.claws

/-- At a letter of charge `±1` the passage of the datum read at the kept letters is that of the charged datum. -/
theorem baseK_passage {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a) :
    X.baseK.passage a = X.base.passage a := by
  show (Lt.pass (Charged.chargeOf period (Charged.keptProxy period a))).map X.f =
    (Lt.pass (Charged.chargeOf period a)).map X.f
  rw [Charged.keptProxy_of_kept period ha]

/-- At a letter of charge `±1` the cup of the datum read at the kept letters is that of the charged datum. -/
theorem baseK_cup {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a) :
    X.baseK.cup a = X.base.cup a :=
  congrArg (fun M => Matrix.map M X.f) (ite_eq_left ha)

/-- At a letter of charge `±1` the cap of the datum read at the kept letters is that of the charged datum. -/
theorem baseK_cap {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a) :
    X.baseK.cap a = X.base.cap a :=
  congrArg (fun M => Matrix.map M X.f) (ite_eq_left ha)

/-- The expansion table of the coupons of the charged datum read in the record field. -/
abbrev table : ExpansionTable X.base (recordPresentation D X.ι) (recordPalette D period X.ι) period
    (RingHom.id X.L.K) :=
  (chargedResolvedTable period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed letterSort Fr Lt reader X.h X.e).toTable X.f X.conj (RingHom.id X.L.K) X.invRootL

/-- The table of the inputs satisfies its laws at the root. -/
theorem table_laws : X.table.Laws X.root :=
  ComplexExpansionTable.toTable_laws _ X.f X.conj (RingHom.id X.L.K) X.invRootL X.root
    (chargedResolvedTable_laws period _ _ X.fields X.block X.invRoot X.seed letterSort Fr Lt reader X.h X.e X.norm)
    X.hf X.hfields X.hblock X.hinv X.hroot

end ResolvedChargedData

/-- **The data of the odd record on the charged letters at a support pair** (for Lemma 15.17). -/
structure ChargedInputData (D : FramedProductData P Rp) (period : ℕ) [NeZero period] {σ : Type} [Fintype σ]
    [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (V W : ℕ → F.Carrier (Fin qP)) (letterSort : Fin (2 * period) → σ)
    (rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)) where
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  /-- The field of the record contains the field of the presentation: `ι` is compatible with the complex
  embeddings. -/
  hι : ∀ x, L.complexEmbedding (ι x) = D.presentation.field.complexEmbedding x
  fields : ∀ s, Fin (shoreFields (recordPresentation D ι) s).length → Fin qP → ℂ
  block : Bool → Fin qP → Fin qP → ℂ
  invRoot : ℂ
  seed : Bool → Fin qP → ℂ
  h : Fin k → ℂ
  e : Fin k → ℂ
  f : ℂ → L.K
  conj : L.K →+* L.K
  /-- `f` is a section of the complex embedding on the entries of the datum. -/
  hf : ∀ z ∈ (chargedFrameDatum period (recordPresentation D ι) (recordPalette D period ι) R V W fields block
    invRoot seed letterSort rd h e).entries, L.complexEmbedding (f z) = z
  /-- `f` reads `0` as `0`. -/
  hf0 : L.complexEmbedding (f 0) = 0
  /-- The conjugation of `L` is complex conjugation. -/
  hconj : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)
  /-- The laws of the datum in complex coordinates. -/
  claws : (chargedFrameDatum period (recordPresentation D ι) (recordPalette D period ι) R V W fields block
    invRoot seed letterSort rd h e).Laws
  root : L.K
  invRootL : L.K
  /-- The complex values of the fields are the fields of the presentation read in `L`. -/
  hfields : ∀ s i x, L.complexEmbedding ((shoreFields (recordPresentation D ι) s).get i x) = fields s i x
  /-- The complex values of the block are the block of the presentation read in `L`. -/
  hblock : ∀ s x y, L.complexEmbedding (blockAt (recordPresentation D ι) s x y) = block s x y
  hinv : L.complexEmbedding invRootL = invRoot
  hroot : invRootL * root = 1
  /-- The seeds of the leg expansion are unit vectors. -/
  norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- **The data on the resolved frame of the slot resolution** (`ResolvedChargedData` at the resolved frame of `R`,
its old letters and the opened readers of the natural actions); every field is the same, the laws read at the kept
letters (`chargedResolvedDataK_laws_of`). -/
def toResolved : ResolvedChargedData D period R.resolvedFrame ((chargedCLetters period V W).resolvedLetters R)
    letterSort (fun a i => openedActionReader R (2 * period) (fun _ => qP) (chargedCarrier period V W) a (rd a) i) where
  L := X.L
  ι := X.ι
  hι := X.hι
  fields := X.fields
  block := X.block
  invRoot := X.invRoot
  seed := X.seed
  h := X.h
  e := X.e
  f := X.f
  conj := X.conj
  hf := X.hf
  hf0 := X.hf0
  hconj := X.hconj
  claws := chargedResolvedDataK_laws_of period _ _ X.fields X.block X.invRoot X.seed letterSort
    ((chargedCLetters period V W).resolvedLetters R)
    (fun a i => openedActionReader R (2 * period) (fun _ => qP) (chargedCarrier period V W) a (rd a) i) X.h X.e X.claws
  root := X.root
  invRootL := X.invRootL
  hfields := X.hfields
  hblock := X.hblock
  hinv := X.hinv
  hroot := X.hroot
  norm := X.norm

/-- **The data on the resolved frame of the slot resolution as data on the slot resolution**, with the laws of the
datum at every letter; every other field is the same. -/
def ofResolved (Y : ResolvedChargedData D period R.resolvedFrame ((chargedCLetters period V W).resolvedLetters R)
    letterSort (fun a i => openedActionReader R (2 * period) (fun _ => qP) (chargedCarrier period V W) a (rd a) i))
    (claws : Y.complexData.Laws) :
    ChargedInputData D period R V W letterSort rd where
  L := Y.L
  ι := Y.ι
  hι := Y.hι
  fields := Y.fields
  block := Y.block
  invRoot := Y.invRoot
  seed := Y.seed
  h := Y.h
  e := Y.e
  f := Y.f
  conj := Y.conj
  hf := Y.hf
  hf0 := Y.hf0
  hconj := Y.hconj
  claws := claws
  root := Y.root
  invRootL := Y.invRootL
  hfields := Y.hfields
  hblock := Y.hblock
  hinv := Y.hinv
  hroot := Y.hroot
  norm := Y.norm

/-- The charged datum in complex coordinates. -/
abbrev complexData : ComplexRecordData :=
  chargedFrameDatum period (recordPresentation D X.ι) (recordPalette D period X.ι) R V W X.fields X.block
    X.invRoot X.seed letterSort rd X.h X.e

/-- **The charged datum read in the record field.** -/
abbrev base : RecordDatum X.L :=
  chargedRecordDatum X.ι R V W X.fields X.block X.invRoot X.seed letterSort rd X.h X.e X.f X.conj

/-- The base datum satisfies its laws. -/
theorem base_laws : X.base.Laws :=
  X.complexData.lift_laws X.L X.f X.conj X.hf X.hconj X.claws

/-- The expansion table of the coupons of the charged datum read in the record field. -/
abbrev table : ExpansionTable X.base (recordPresentation D X.ι) (recordPalette D period X.ι) period
    (RingHom.id X.L.K) :=
  (chargedTable period (recordPresentation D X.ι) (recordPalette D period X.ι) R V W X.fields X.block
    X.invRoot X.seed letterSort rd X.h X.e).toTable X.f X.conj (RingHom.id X.L.K) X.invRootL

/-- The table of the inputs satisfies its laws at the root. -/
theorem table_laws : X.table.Laws X.root :=
  X.toResolved.table_laws

/-- The number of codes of the slot permutations and the reader slots. -/
def codeCount : ℕ :=
  Fintype.card (X.base.bendDatum (chargedLift_dual_dual period _ _ R V W X.fields X.block X.invRoot X.seed
      letterSort rd X.h X.e X.L X.f X.conj)).Perms +
    ∑ a, (X.base.bendDatum (chargedLift_dual_dual period _ _ R V W X.fields X.block X.invRoot X.seed
      letterSort rd X.h X.e X.L X.f X.conj)).readerCount a + 1

/-- **The odd record inputs of Theorem 15.1 on the charged datum.** -/
def toInputs : OddRecordInputs D period where
  L := X.L
  ι := X.ι
  base := X.base
  baseLaws := X.base_laws
  dual_dual := chargedLift_dual_dual period _ _ R V W X.fields X.block X.invRoot X.seed letterSort rd
    X.h X.e X.L X.f X.conj
  snake := chargedLift_snake period _ _ R V W X.fields X.block X.invRoot X.seed letterSort rd X.h X.e
    X.L X.f X.conj X.hf
  root := X.root
  compile := compile_of_table X.ι X.base X.base_laws
    (chargedLift_snake period _ _ R V W X.fields X.block X.invRoot X.seed letterSort rd X.h X.e X.L X.f X.conj X.hf)
    (chargedLift_dual_dual period _ _ R V W X.fields X.block X.invRoot X.seed letterSort rd X.h X.e X.L X.f X.conj)
    X.root X.table X.table_laws
  d := X.codeCount
  hd := Nat.succ_pos _
  code := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by unfold codeCount; omega))
  hr a := by
    unfold codeCount
    have := Finset.single_le_sum (f := fun a => (X.base.bendDatum (chargedLift_dual_dual period _ _ R V W
      X.fields X.block X.invRoot X.seed letterSort rd X.h X.e X.L X.f X.conj)).readerCount a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
