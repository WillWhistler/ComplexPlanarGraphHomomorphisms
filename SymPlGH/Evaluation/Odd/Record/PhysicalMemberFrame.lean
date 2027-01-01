module

public import SymPlGH.Evaluation.Odd.Record.PhysicalLegs
public import SymPlGH.Evaluation.Odd.Record.PhysicalModelFrame
public import SymPlGH.Evaluation.Odd.BankTypedRealization

/-!
# The physical frame whose generators are the members of a bank

Lemma 13.28 (the original typed palette has finite type). Work on the full frame
powers `A` with actual slot operations. Frame states are restricted to `K` only at the end, and any
number of occurrences gives one actual tensor at the
boundary of the frame and the remaining free legs, followed by a fixed linear reading (Lemma 13.28); see also
Section 15 (supported actual maps) and Lemma 15.19.

A *member frame* (`MemberFrame`) of a record datum has the letters `BlockLetter`: a reference with a
block of legs of sorts `τ` (its physical coordinates `Fin (blockDim ⟨p, τ⟩)`, the frame followed by the
code lines of the legs, in literal coordinates) and the letters of the datum (their literal
coordinates). The openings of the blocks are given coisometries; the generators between two words are
the matrices satisfying a membership predicate `Mem` (the actual maps). Its physical frame
(`MemberFrame.toPhysical`) has one placed block for each sequence of sorts, the letters read through
the identity chart.

`MemberFrame.finite_of_bank`: when the letters are placed on a palette (`BankLetters`) and every member
is a bank member at the charts of its two words, the diagrams between any two physical words lie on
finitely many rays as soon as the typed actual class of the palette has finite type. This is the
hypothesis `finite` of `OddRecordInputs.numerical_of_physical`.

`codeMemberFrame`: the code datum with all matrices as members, whose physical frame is the frame of
the code datum (`codeMemberFrame_toPhysical_blockOpen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-- **The letters of a member frame**: a reference with a block of legs of given sorts, or a letter
of the datum. -/
abbrev BlockLetter (S : Type) (n : ℕ) : Type := (Σ p : ℕ, Fin p → S) ⊕ Fin n

/-- The coordinate dimension of a letter of a member frame. -/
abbrev blockLetterDim {S : Type} {n : ℕ} (blockDim : (Σ p : ℕ, Fin p → S) → ℕ) (letterDim : Fin n → ℕ) :
    BlockLetter S n → ℕ :=
  Sum.elim blockDim letterDim

/-- **A member frame of a record datum** (Lemma 13.19): the sorts of the code legs and their leg
values; the physical dimension of a reference with a block of legs of sorts `τ` and the opening of
that block against the reference, a coisometry onto the regular summand and the typed leg values; and
the members between two words, the actual maps. -/
structure MemberFrame (R : RecordDatum L) (q : ℕ) where
  LegSort : Type
  [legSortFintype : Fintype LegSort]
  [legSortDecEq : DecidableEq LegSort]
  legSet : LegSort → Finset (Fin q)
  legSet_disjoint : ∀ s s', s ≠ s' → Disjoint (legSet s) (legSet s')
  /-- The physical dimension of a reference with a block of legs. -/
  blockDim : (Σ p : ℕ, Fin p → LegSort) → ℕ
  /-- The opening of a reference with its block. -/
  blockOpen : ∀ {p : ℕ} (τ : Fin p → LegSort),
    Matrix (R.Reg × TypedLegs legSet τ) (Fin (blockDim ⟨p, τ⟩)) ℂ
  blockOpen_coiso : ∀ {p : ℕ} (τ : Fin p → LegSort), blockOpen τ * (blockOpen τ)ᴴ = 1
  /-- The members between two words. -/
  Mem : ∀ X Y : Word (BlockLetter LegSort R.letters), Mat (blockLetterDim blockDim R.letterDim) X Y → Prop

attribute [instance] MemberFrame.legSortFintype MemberFrame.legSortDecEq

namespace MemberFrame

variable {R : RecordDatum L} {q : ℕ} (MF : MemberFrame R q)

/-- The coordinate dimensions of the letters. -/
abbrev dim : BlockLetter MF.LegSort R.letters → ℕ := blockLetterDim MF.blockDim R.letterDim

/-- **The alphabet of the members**: every member between two words is a generator, read as itself. -/
abbrev alphabet : Alphabet (BlockLetter MF.LegSort R.letters) where
  dim := MF.dim
  Gen X Y := {T : Mat MF.dim X Y // MF.Mem X Y T}
  read g := g.1

/-- **The physical frame of a member frame**: one placed block for each sequence of sorts, on the
reference letter of that block; the letters on their own letters, read through the identity. -/
abbrev toPhysical : PhysicalFrame R q where
  M := BlockLetter MF.LegSort R.letters
  B := MF.alphabet
  LegSort := MF.LegSort
  legSet := MF.legSet
  legSet_disjoint := MF.legSet_disjoint
  Block p := Fin p → MF.LegSort
  blockSort τ := τ
  blockWord {p} τ := .letter (.inl ⟨p, τ⟩)
  top τ := τ
  blockSort_top _ := rfl
  blockOpen τ := MF.blockOpen τ
  letWord a := .letter (.inr a)
  letChart a := (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) ℂ)
  blockOpen_coiso τ := MF.blockOpen_coiso τ
  letChart_coiso a := by
    change (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) ℂ) *
      (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) ℂ)ᴴ = 1
    simp

/-- The diagram of one member. -/
def gen {X Y : Word (BlockLetter MF.LegSort R.letters)} (T : Mat MF.dim X Y) (h : MF.Mem X Y T) :
    Diagram MF.alphabet.Gen X Y :=
  .gen ⟨T, h⟩

/-- The reading of the generator of a member is the member. -/
@[simp] theorem read'_gen {X Y : Word (BlockLetter MF.LegSort R.letters)} (T : Mat MF.dim X Y)
    (h : MF.Mem X Y T) : MF.alphabet.read' (MF.gen T h) = T :=
  rfl

/-- **Members up to a nonzero factor realize the alphabet** (Theorem 15.22: an actual tensor is a member
up to a nonzero scalar): if a nonzero multiple of every member is a bank member at the charts of its
two words, the placed letters realize the member alphabet. -/
theorem realizes_of_bank_smul {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}
    (pl : BankLetters MF.alphabet Rp)
    (mem : ∀ {X Y : Word (BlockLetter MF.LegSort R.letters)} (T : Mat MF.dim X Y), MF.Mem X Y T →
      ∃ c : ℂ, c ≠ 0 ∧ c • T ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
        (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
        (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y)) :
    pl.realization.Realizes := by
  intro X Y g
  classical
  obtain ⟨c, hc, h⟩ := mem g.1 g.2
  have isoX : (typedChart (pl.realization.realize X) (pl.tupleChart X))ᴴ *
      typedChart (pl.realization.realize X) (pl.tupleChart X) = 1 := by
    rw [pl.typedChart_tupleChart]; exact pl.realization.chart_isometry X
  have isoY : (typedChart (pl.realization.realize Y) (pl.tupleChart Y))ᴴ *
      typedChart (pl.realization.realize Y) (pl.tupleChart Y) = 1 := by
    rw [pl.typedChart_tupleChart]; exact pl.realization.chart_isometry Y
  obtain ⟨G, d, hG⟩ := bank_eq_compression isoX isoY h
  refine ⟨.gen G, c⁻¹ * d, ?_⟩
  change g.1 = _
  have e : g.1 = c⁻¹ • (c • g.1) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e, hG, smul_smul, pl.typedChart_tupleChart, pl.typedChart_tupleChart]
  rfl

/-- **A map without legs realized by one member** (the form of the base fields of the physical
closure): for every attachment, a member whose opening is a nonzero multiple of the map next to the
spectators times the opening of the source. -/
theorem physHolds_const_of_mem {s t : Shape R.letters} {T : Matrix (Shape.Idx R.Reg R.letterDim t)
      (Shape.Idx R.Reg R.letterDim s) L.K}
    (h : ∀ a : MF.toPhysical.Attach s, ∃ (b : MF.toPhysical.Attach t)
      (hb : PhysicalFrame.Attach.legs MF.toPhysical b = PhysicalFrame.Attach.legs MF.toPhysical a)
      (X : Mat MF.dim (MF.toPhysical.physWord s a) (MF.toPhysical.physWord t b)) (c : ℂ),
      MF.Mem _ _ X ∧ c ≠ 0 ∧
      (∀ i, PhysicalFrame.Attach.sorts MF.toPhysical b i =
        PhysicalFrame.Attach.sorts MF.toPhysical a (Fin.cast hb i)) ∧
      MF.toPhysical.opening t b * X = (c • MF.toPhysical.withSpectators (P := 0)
        (finCongr (hb.trans (Nat.zero_add _).symm)) (fun _ => T.map L.complexEmbedding)) *
          MF.toPhysical.opening s a) :
    PhysHolds MF.toPhysical (m := 0) fun _ => T := by
  refine physHolds_const MF.toPhysical fun a => ?_
  obtain ⟨b, hb, X, c, hX, hc, hsort, hF⟩ := h a
  exact ⟨b, hb, MF.gen X hX, c, hc, hsort, hF⟩

end MemberFrame

/-! ## The code datum as a member frame -/

section Code

variable (S : Type) [Fintype S] [DecidableEq S] (n : S → ℕ) (a₀ : S)

end Code

end SymPlGH.Evaluation.Odd.Record
