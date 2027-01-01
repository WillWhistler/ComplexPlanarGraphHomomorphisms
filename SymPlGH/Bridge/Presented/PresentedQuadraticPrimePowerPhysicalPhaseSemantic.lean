module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhysicalBlockFactor
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerFieldTorsionCap

/-!
# Semantic phase rows through physical prime-power steps

The fixed-root polar printer reads the numeric Gram word.  The
paid cyclic and pair phase writers therefore preserve the
quadratic phase meaning of every surviving generator whenever the
current field phases and numeric polarizations have that meaning.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Core
open SymPlGH.Encoding.IndexRemoval

/-- The zero-default read used by the physical phase updater agrees
with the canonical root power at every position of a square Gram. -/
alias Presentation.quadraticSchurPolarRead_zero_canonical := SymPlGH.Statement.Presentation.quadraticSchurPolarRowsProgram_read

/-- Each printed field polarization is the semantic bicharacter
entry represented by the current numeric Gram word. -/
theorem Presentation.quadraticSchurPolarRowsProgram_embeds_at
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} (phase : L → ℂ)
    (embedding : P.K →+* ℂ)
    (p a width : ℕ) (root : P.K)
    (gram : List (List ℕ))
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (generator : ℕ → L)
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column)
    (row column : ℕ)
    (hrow : row < width) (hcolumn : column < width) :
    embedding
      ((((P.quadraticSchurPolarRowsProgram
        p a root).run gram)[row]?.getD [])[column]?.getD 0) =
      groupCopyPolarization L phase
        (generator row) (generator column) := by
  rw [P.quadraticSchurPolarRead_zero_canonical
    p a width root gram hgram row column hrow hcolumn,
    map_pow]
  exact (hpolarization row column hrow hcolumn).symm

/-- The cyclic physical step prints precisely the normalized phase
of each shifted surviving generator, in deletion order. -/
theorem Presentation.quadraticSchurCyclicStepProgram_phases_embeds
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (width pivot : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hpivot : pivot < width)
    (generator : ℕ → L)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column) :
    (((P.quadraticSchurCyclicStepProgram
      p a hp ha root).run
        (pivot, (gram, phases))).2).map embedding =
      (phases.mapIdx fun index _ =>
        phase (generator index +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead gram pivot pivot)
            (primePowerGramRead gram index pivot) •
              generator pivot)).eraseIdx pivot := by
  let polar :=
    (P.quadraticSchurPolarRowsProgram p a root).run gram
  have hmodulus : 0 < p ^ a := pow_pos hp.pos a
  have hb : primePowerGramRead gram pivot pivot < p ^ a :=
    primePowerGramRead_lt (p ^ a) width hmodulus
      gram hgram pivot pivot
  have hc : ∀ index, index < phases.length →
      primePowerGramRead gram index pivot < p ^ a := by
    intro index _
    exact primePowerGramRead_lt (p ^ a) width
      hmodulus gram hgram index pivot
  have hqx : embedding (phases[pivot]?.getD 0) =
      phase (generator pivot) := by
    have hindex : pivot < phases.length := by
      rw [hphases]
      exact hpivot
    rw [List.getElem?_eq_getElem hindex]
    exact hphaseRows pivot hpivot
  have hphaseRows' : ∀ index
      (hindex : index < phases.length),
      embedding phases[index] = phase (generator index) := by
    intro index hindex
    exact hphaseRows index (hphases ▸ hindex)
  have hpolarRows : ∀ index,
      index < phases.length →
      embedding ((polar[index]?.getD [])[pivot]?.getD 0) =
        groupCopyPolarization L phase
          (generator index) (generator pivot) := by
    intro index hindex
    exact P.quadraticSchurPolarRowsProgram_embeds_at
      phase embedding p a width root gram hgram
      generator hpolarization index pivot
      (hphases ▸ hindex) hpivot
  have hbxx : embedding
      ((polar[pivot]?.getD [])[pivot]?.getD 0) =
      groupCopyPolarization L phase
        (generator pivot) (generator pivot) :=
    P.quadraticSchurPolarRowsProgram_embeds_at
      phase embedding p a width root gram hgram
      generator hpolarization pivot pivot hpivot hpivot
  rw [P.quadraticSchurCyclicStepProgram_run]
  exact P.quadraticSchurPhysicalPhaseRowProgram_embeds
    phase hphase embedding p a hp ha
    pivot gram phases polar generator
    hb hc hqx hbxx hphaseRows' hpolarRows

/-- The pair physical step prints precisely the normalized phase
of each doubly shifted surviving generator, in deletion order. -/
theorem Presentation.quadraticSchurPairStepProgram_phases_embeds
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (width first second : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hfirst : first < width) (hsecond : second < width)
    (generator : ℕ → L)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column) :
    (((P.quadraticSchurPairStepProgram
      p a hp ha root).run
        ((first, second), (gram, phases))).2).map embedding =
      eraseTwo
        (phases.mapIdx fun index _ =>
          let shifts := primePowerPairSchurShiftValue
            p a hp ha
            (primePowerGramRead gram first first)
            (primePowerGramRead gram first second)
            (primePowerGramRead gram second second)
            (primePowerGramRead gram index first)
            (primePowerGramRead gram index second)
          phase (generator index +
            shifts.1 • generator first +
            shifts.2 • generator second))
        first second := by
  let polar :=
    (P.quadraticSchurPolarRowsProgram p a root).run gram
  have hpolarRows : ∀ row column,
      row < width → column < width →
      embedding ((polar[row]?.getD [])[column]?.getD 0) =
        groupCopyPolarization L phase
          (generator row) (generator column) := by
    intro row column hrow hcolumn
    exact P.quadraticSchurPolarRowsProgram_embeds_at
      phase embedding p a width root gram hgram
      generator hpolarization row column hrow hcolumn
  rw [P.quadraticSchurPairStepProgram_run]
  exact P.quadraticPairPhysicalPhaseRowProgram_embeds
    phase hphase embedding p a hp ha
    width first second gram phases polar generator
    hgram hphases hfirst hsecond hphaseRows hpolarRows

end SymPlGH.Statement
