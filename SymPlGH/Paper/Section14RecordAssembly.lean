module

public import SymPlGH.Paper.Section14RecordRunEnd
public import SymPlGH.Paper.Section14RecordProgramRun
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordRunFoldCoverNodeShape
public import SymPlGH.Paper.Section14RecordRotSidesRun
public import SymPlGH.Paper.Section14RecordTgtShapeRun

/-!
# Lemmas 14.23 and 14.38 from their pieces

For an even datum of finite raw type, `Section14Pieces` collects what the construction of Lemma 14.23 is made of:
- the kit of the wire system at the matrix of the datum (Lemma 14.13);
- the entrance (Lemma 14.21);
- the five moves, each followed by the replacement of the detached trees (Lemmas 14.8 to 14.11 and 14.16);
- their machines, and a polynomial bound on the bits of the records of the run.

The selection of Lemma 14.5 is `selectMove`. From these pieces:
- `lemma14_17_of_pieces` gives Lemma 14.23 as printed;
- `lemma14_24Exponents_of_pieces` gives the first half of Lemma 14.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **The pieces of the construction of Lemma 14.23** at an even datum. They are:
- the kit of the wire system;
- the entrance;
- the five moves, with the replacement of the detached trees;
- the machines of the entrance, the selection and the moves, on the encoding of records by their fields;
- a polynomial bound on the bits of the records of the run;
- the number `scalars` of fixed scalars of the kit;
- the catalogue of the expansion `D⁺`, with its invariant (`PlusInv`) and the cover of the faces by the sides of their
  readings (`FaceCover`) kept from the entrance through every move (used by Lemmas 14.34 to 14.24);
- a bound on the indices of the fixed scalars of the records of the run;
- the detached trees of the expressions small (fewer than `8|G|` nodes) at the entrance and kept so by the moves;
- the maps of the rotations reading sides of rotations (`Record.RotSides`) at the entrance and kept so by the moves;
- the expressions with the shape for their targets (`ExprsTgtShape`) at the entrance and kept so by the moves. -/
structure Section14Pieces {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R) where
  K : RecordKit
  Kt : OpenKit
  letters : List ℕ
  decs : Bool → List ℕ
  PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ
  plusData : PlusData
  cat : PlusCatalogue plusData
  entrance : Input D → Record
  entrance_spec : EntranceSpec D K Kt letters decs PM cat entrance
  entranceCover : EntranceCoverSpecN D K cat entrance
  ops : MoveKind → Record → ℕ → Option Record
  moves : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind)
  movesPlus : ∀ kind, MoveSpecPlusCoverN cat K D Kt letters decs PM kind (ops kind)
  close : MovesClose D K Kt letters decs PM ops
  entranceDetached : ∀ x, (entrance x).DetachedSmall (gsize D x)
  movesDetached : ∀ kind, MoveSpecDetached D K Kt letters decs PM kind (ops kind)
  entranceRotSides : ∀ x, (entrance x).RotSides
  movesRotSides : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind)
  entranceTgtShape : ∀ x, ExprsTgtShape (entrance x).exprs
  movesTgtShape : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)
  entProgram : Program (Input D) Record (InputBits D) recordData
  entProgram_run : ∀ x, entProgram.run x = entrance x
  selP : Program Record (Option (ℕ × ℕ)) recordData (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
  selP_run : ∀ r, selP.run r = selectMove r
  opP : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding recordData natBitEncoding)
    (optionBitEncoding recordData)
  opP_run : ∀ k r e, (opP k).run (r, e) = ops k r e
  sizeCoefficient : ℕ
  sizeDegree : ℕ
  size : ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records,
    recordData.size r ≤ sizeCoefficient * ((InputBits D).size x + 1) ^ sizeDegree
  scalars : ℕ
  scalarsBound : ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records, ∀ e ∈ r.exprs, ∀ c a,
    e = .scalar c a → c < scalars

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- The run of Lemma 14.23 that the pieces make. -/
def run : Input D → RecordRun := recordRun D S.entrance selectMove S.ops

/-- **The run of the pieces** (Lemma 14.23, with what its proof keeps): at most `|E|/2` moves and one record more,
every record in normal form within the bounds of Lemma 14.23; the end `none` has the value `0`; a closed end, the
last record written, standing at the content of its first face, comes after exactly `|E|/2` moves, with
`q ≤ |E|/2` and `Z_W(G,w) = n^q Z(D)`; it keeps the invariants of the run and of the expansion, and its fixed scalars
are among the first `S.scalars`; the records, the end and the exponents of `n^q c₊` at the end are computed in
polynomial time. -/
theorem run_spec :
    (∀ x, (S.run x).moves ≤ edges D x / 2 ∧ (S.run x).records.length = (S.run x).moves + 1 ∧
      ∀ r ∈ (S.run x).records, r.TreesNormal ∧ Bounded (gsize D x) r) ∧
    (∀ x, (S.run x).outcome = none → value D x = 0) ∧
    (∀ x r root, (S.run x).outcome = some (r, root) →
      (S.run x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
        value D x = (n : ℂ) ^ r.q * r.closedValue S.K root ∧ r ∈ (S.run x).records ∧ root = r.root ∧
        RunInv S.K r ∧ PlusInv S.cat S.K r ∧ (∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < S.scalars)) ∧
    (∃ program : Program (Input D) (List Record) (InputBits D) (listBitEncoding recordData),
      ∀ x, program.run x = (S.run x).records) ∧
    (∃ program : Program (Input D) (Option (Record × ℕ)) (InputBits D)
        (optionBitEncoding (prodBitEncoding recordData natBitEncoding)),
      ∀ x, program.run x = (S.run x).outcome) ∧
    ∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
        (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
      ∀ x, program.run x = (S.run x).outcome.map fun o => (o.1.q, (List.range S.scalars).map o.1.scalarExponents) := by
  have hrun := recordRun_lemma14_17_coverN S.entrance_spec S.entranceCover S.moves S.movesPlus S.movesTgtShape
    S.entranceTgtShape S.close S.movesRotSides
  have hentP : S.entProgram.run = S.entrance := funext S.entProgram_run
  have hsize : ∀ x, ∀ r ∈ (recordRun D S.entProgram.run selectMove S.ops x).records,
      recordData.size r ≤ S.sizeCoefficient * ((InputBits D).size x + 1) ^ S.sizeDegree := by
    rw [hentP]; exact S.size
  obtain ⟨p₁, hp₁⟩ := exists_runRecordsProgram S.entProgram S.selP S.opP selectMove S.ops S.selP_run S.opP_run
    S.sizeCoefficient S.sizeDegree hsize
  obtain ⟨p₂, hp₂⟩ := exists_runOutcomeProgram selectMove S.ops S.entProgram S.selP S.opP S.selP_run S.opP_run
    S.sizeCoefficient S.sizeDegree hsize
  obtain ⟨p₃, hp₃⟩ := exists_runExponentsProgram selectMove S.ops S.entProgram S.selP S.opP S.selP_run S.opP_run
    S.sizeCoefficient S.sizeDegree S.scalars hsize
  refine ⟨fun x => ⟨(hrun.1 x).1, (hrun.1 x).2.1, fun r hr => ⟨((hrun.1 x).2.2 r hr).1, ((hrun.1 x).2.2 r hr).2.1⟩⟩,
    hrun.2.1, fun x r root h => ?_, ⟨p₁, fun x => by rw [hp₁ x, hentP]; rfl⟩,
    ⟨p₂, fun x => by rw [hp₂ x, hentP]; rfl⟩, ⟨p₃, fun x => by rw [hp₃ x, hentP]; rfl⟩⟩
  obtain ⟨hl, hcl, hq, hv, -, -, -, hmem, hinv, hplus, -, hroot⟩ := hrun.2.2 x r root h
  exact ⟨hl, hcl, hq, hv, hmem, hroot, hinv, hplus, S.scalarsBound x r hmem⟩

end Section14Pieces

/-- **Lemma 14.23 from its pieces.** -/
theorem lemma14_17_of_pieces
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
        Nonempty (Section14Pieces D)) :
    Lemma14_17 := by
  intro n P R D period C hev hraw hroots
  obtain ⟨S⟩ := pieces C hev hraw hroots
  obtain ⟨h1, h2, h3, ⟨program, hprog⟩, -⟩ := S.run_spec
  refine ⟨S.K, S.run, recordData, h1, h2, fun x r root h => ?_, program, hprog⟩
  obtain ⟨hl, hcl, hq, hv, -⟩ := h3 x r root h
  exact ⟨hl, hcl, hq, hv⟩

/-- **Lemma 14.38, first half, from the pieces of Lemma 14.23.** -/
theorem lemma14_24Exponents_of_pieces
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
        Nonempty (Section14Pieces D)) :
    Lemma14_24Exponents := by
  intro n P R D period C hev hraw hroots
  obtain ⟨S⟩ := pieces C hev hraw hroots
  obtain ⟨-, h2, h3, -, -, ⟨program, hprog⟩⟩ := S.run_spec
  refine ⟨S.K, S.scalars, S.run, h2, fun x r root h => ?_, program, hprog⟩
  obtain ⟨-, hcl, -, hv, -⟩ := h3 x r root h
  exact ⟨hcl, hv⟩

end SymPlGH.Paper.Section14Record
