module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhaseUpdate
public import SymPlGH.Statement.FieldListSumProgram

/-!
# Direct fixed-field sum of a cyclic quadratic block

For a fixed block order, the complete coordinate list is constant.
The presented-field phase program evaluates each natural coordinate
from its normalized generator phase and self-polarization, retaining
the binomial exponent at even order. The field list sum then
accumulates the block exactly without a primitive-root catalog.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PresentedQuadraticCyclicBlockDirectSum.N := natBitEncoding
open PresentedQuadraticCyclicBlockDirectSum
noncomputable abbrev PresentedQuadraticCyclicBlockDirectSum.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
noncomputable abbrev PresentedQuadraticCyclicBlockDirectSum.Data {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (E P) (E P)
noncomputable abbrev PresentedQuadraticCyclicBlockDirectSum.TermInput {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Data P) N

/-- One cyclic block term from `(q(x),B(x,x))` and the natural
coordinate `k`. -/
noncomputable def Presentation.quadraticCyclicBlockTermProgram
    {d : ℕ} (P : Presentation d) (m : ℕ) :
    Program ((P.K × P.K) × ℕ) P.K
      (TermInput P) (E P) := by
  let input := TermInput P
  let data : Program _ (P.K × P.K)
      input (Data P) :=
    projectFirst (Data P) N
  let k : Program _ ℕ input N :=
    projectSecond (Data P) N
  let qx : Program _ P.K input (E P) :=
    (projectFirst (E P) (E P)).comp data
  let bxx : Program _ P.K input (E P) :=
    (projectSecond (E P) (E P)).comp data
  let one : Program _ P.K input (E P) :=
    constant input (E P) 1
  exact (P.quadraticSchurPhaseProgram m).comp
    (k.fanout
      (qx.fanout (one.fanout
        (bxx.fanout one))))

/-- The cyclic block term program computes the quadratic Schur phase value at `k`. -/
theorem Presentation.quadraticCyclicBlockTermProgram_canonical
    {d : ℕ} (P : Presentation d)
    (m k : ℕ) (hk : k < m)
    (qx bxx : P.K) :
    (P.quadraticCyclicBlockTermProgram m).run
        ((qx, bxx), k) =
      quadraticSchurPhaseValue P k qx 1 bxx 1 := by
  simpa [Presentation.quadraticCyclicBlockTermProgram] using
    P.quadraticSchurPhaseProgram_canonical
      m k qx 1 bxx 1 hk

/-- Direct fixed-field sum of all `m` cyclic coordinates. -/
noncomputable def Presentation.quadraticCyclicBlockDirectSumProgram
    {d : ℕ} (P : Presentation d) (m : ℕ) :
    Program (P.K × P.K) P.K
      (Data P) (E P) := by
  let data := Program.identity (Data P)
  let coords : Program _ (List ℕ)
      (Data P) (listBitEncoding N) :=
    constant (Data P) (listBitEncoding N)
      (List.range m)
  let terms : Program _ (List P.K)
      (Data P) (listBitEncoding (E P)) :=
    (retainedWordRow
      (P.quadraticCyclicBlockTermProgram m)).comp
        (data.fanout coords)
  exact P.fieldListSum.comp terms

/-- The direct sum program sums the cyclic block terms over `k < m`. -/
@[simp] theorem Presentation.quadraticCyclicBlockDirectSumProgram_run
    {d : ℕ} (P : Presentation d)
    (m : ℕ) (qx bxx : P.K) :
    (P.quadraticCyclicBlockDirectSumProgram m).run
        (qx, bxx) =
      ((List.range m).map fun k =>
        (P.quadraticCyclicBlockTermProgram m).run
          ((qx, bxx), k)).sum := by
  simp [Presentation.quadraticCyclicBlockDirectSumProgram]

/-- For a quadratic phase and `k < m`, if `qx` and `bxx` embed as the phase of `x` and its
    polarization at `(x, x)`, the cyclic block term program at `k` embeds as the phase of `k • x`. -/
theorem Presentation.quadraticCyclicBlockTermProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (m k : ℕ) (hk : k < m)
    (x : L) (qx bxx : P.K)
    (hqx : embedding qx = phase x)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x) :
    embedding
      ((P.quadraticCyclicBlockTermProgram m).run
        ((qx, bxx), k)) = phase (k • x) := by
  have hqzero : embedding (1 : P.K) =
      phase (0 : L) := by
    simp [hphase.at_zero]
  have hzeroPolar : embedding (1 : P.K) =
      groupCopyPolarization L phase (0 : L) x := by
    simpa using (hphase.polar_nsmul_left 0 x x).symm
  rw [P.quadraticCyclicBlockTermProgram_canonical
    m k hk qx bxx]
  have h := P.quadraticSchurPhaseProgram_embeds
    phase hphase embedding m k hk
    x (0 : L) qx 1 bxx 1
    hqx hqzero hbxx hzeroPolar
  simpa [P.quadraticSchurPhaseProgram_canonical,
    hk] using h

/-- The fixed-field program embeds to the direct cyclic block sum. -/
theorem Presentation.quadraticCyclicBlockDirectSumProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (m : ℕ) (x : L) (qx bxx : P.K)
    (hqx : embedding qx = phase x)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x) :
    embedding
      ((P.quadraticCyclicBlockDirectSumProgram m).run
        (qx, bxx)) =
      ((List.range m).map fun k => phase (k • x)).sum := by
  rw [P.quadraticCyclicBlockDirectSumProgram_run,
    map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  exact P.quadraticCyclicBlockTermProgram_embeds
    phase hphase embedding m k
    (List.mem_range.mp hk) x qx bxx hqx hbxx

end SymPlGH.Statement
