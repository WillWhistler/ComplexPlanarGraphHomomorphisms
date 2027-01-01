module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairPhaseField
public import SymPlGH.Statement.FieldListSumProgram

/-!
# Direct fixed-field sum of a two-generator quadratic block

For a fixed order `m`, the `m²` block coordinates are a constant
enumeration. The standard-TM2 term program uses normalized generator
phases and three polarization values, then the costed field
list sum accumulates all terms. No primitive `2m`-th root is assumed
to lie in the presented field.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PresentedQuadraticPairBlockDirectSum.N := natBitEncoding
open PresentedQuadraticPairBlockDirectSum
abbrev PresentedQuadraticPairBlockDirectSum.Pair := prodBitEncoding N N
noncomputable abbrev PresentedQuadraticPairBlockDirectSum.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
noncomputable abbrev PresentedQuadraticPairBlockDirectSum.Triple {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (E P)
    (prodBitEncoding (E P) (E P))
noncomputable abbrev BlockData {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (Triple P)
    (prodBitEncoding (E P) (E P))
noncomputable abbrev PresentedQuadraticPairBlockDirectSum.TermInput {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (BlockData P) Pair

/-- A block term at the printed natural coordinates `(k,l)`.
The field data are `(q(x),q(y),B(x,x); B(y,y),B(x,y))`. -/
noncomputable def Presentation.quadraticPairBlockTermProgram
    {d : ℕ} (P : Presentation d) (m : ℕ) :
    Program
      (((P.K × (P.K × P.K)) × (P.K × P.K)) ×
        (ℕ × ℕ)) P.K
      (TermInput P) (E P) := by
  let input := TermInput P
  let data : Program _
      ((P.K × (P.K × P.K)) × (P.K × P.K))
      input (BlockData P) :=
    projectFirst (BlockData P) Pair
  let coords : Program _ (ℕ × ℕ)
      input Pair :=
    projectSecond (BlockData P) Pair
  let k : Program _ ℕ input N :=
    (projectFirst N N).comp coords
  let l : Program _ ℕ input N :=
    (projectSecond N N).comp coords
  let left : Program _ (P.K × (P.K × P.K))
      input (Triple P) :=
    (projectFirst (Triple P)
      (prodBitEncoding (E P) (E P))).comp data
  let right : Program _ (P.K × P.K)
      input (prodBitEncoding (E P) (E P)) :=
    (projectSecond (Triple P)
      (prodBitEncoding (E P) (E P))).comp data
  let qx : Program _ P.K input (E P) :=
    (projectFirst (E P)
      (prodBitEncoding (E P) (E P))).comp left
  let qyBxx : Program _ (P.K × P.K)
      input (prodBitEncoding (E P) (E P)) :=
    (projectSecond (E P)
      (prodBitEncoding (E P) (E P))).comp left
  let qy : Program _ P.K input (E P) :=
    (projectFirst (E P) (E P)).comp qyBxx
  let bxx : Program _ P.K input (E P) :=
    (projectSecond (E P) (E P)).comp qyBxx
  let byy : Program _ P.K input (E P) :=
    (projectFirst (E P) (E P)).comp right
  let bxy : Program _ P.K input (E P) :=
    (projectSecond (E P) (E P)).comp right
  let one : Program _ P.K input (E P) :=
    constant input (E P) 1
  exact (P.quadraticPairSchurPhaseProgram m).comp
    ((k.fanout l).fanout
      ((qx.fanout (qy.fanout (one.fanout bxx))).fanout
        (byy.fanout (bxy.fanout (one.fanout one)))))

/-- The pair block term program computes the pair Schur phase value at `(k, l)`. -/
theorem Presentation.quadraticPairBlockTermProgram_canonical
    {d : ℕ} (P : Presentation d)
    (m k l : ℕ) (hk : k < m) (hl : l < m)
    (qx qy bxx byy bxy : P.K) :
    (P.quadraticPairBlockTermProgram m).run
        (((qx, (qy, bxx)), (byy, bxy)),
          (k, l)) =
      quadraticPairSchurPhaseValue P k l
        qx qy 1 bxx byy bxy 1 1 := by
  simpa [Presentation.quadraticPairBlockTermProgram] using
    P.quadraticPairSchurPhaseProgram_canonical
      m k l qx qy 1 bxx byy bxy 1 1 hk hl

/-- All block coordinates are a fixed list compiled with `m`. -/
def quadraticPairBlockCoordinates (m : ℕ) :
    List (ℕ × ℕ) :=
  (List.range m).product (List.range m)

/-- Root-independent direct evaluator of a fixed two-generator
quadratic block in the actual presented field. -/
noncomputable def Presentation.quadraticPairBlockDirectSumProgram
    {d : ℕ} (P : Presentation d) (m : ℕ) :
    Program
      ((P.K × (P.K × P.K)) × (P.K × P.K))
      P.K (BlockData P) (E P) := by
  let data := Program.identity (BlockData P)
  let coords : Program _ (List (ℕ × ℕ))
      (BlockData P) (listBitEncoding Pair) :=
    constant (BlockData P) (listBitEncoding Pair)
      (quadraticPairBlockCoordinates m)
  let terms : Program _ (List P.K)
      (BlockData P) (listBitEncoding (E P)) :=
    (retainedWordRow
      (P.quadraticPairBlockTermProgram m)).comp
        (data.fanout coords)
  exact P.fieldListSum.comp terms

/-- The pair direct sum program sums the pair block terms over the coordinates. -/
@[simp] theorem Presentation.quadraticPairBlockDirectSumProgram_run
    {d : ℕ} (P : Presentation d)
    (m : ℕ) (qx qy bxx byy bxy : P.K) :
    (P.quadraticPairBlockDirectSumProgram m).run
        ((qx, (qy, bxx)), (byy, bxy)) =
      ((quadraticPairBlockCoordinates m).map fun pair =>
        (P.quadraticPairBlockTermProgram m).run
          (((qx, (qy, bxx)), (byy, bxy)),
            pair)).sum := by
  simp [Presentation.quadraticPairBlockDirectSumProgram]

/-- Every term embeds to its exact quadratic phase. The two
coordinates are natural representatives, so even-order binomial
self-polarization terms are retained. -/
theorem Presentation.quadraticPairBlockTermProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (m k l : ℕ) (hk : k < m) (hl : l < m)
    (x y : L) (qx qy bxx byy bxy : P.K)
    (hqx : embedding qx = phase x)
    (hqy : embedding qy = phase y)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x)
    (hbyy : embedding byy =
      groupCopyPolarization L phase y y)
    (hbxy : embedding bxy =
      groupCopyPolarization L phase x y) :
    embedding
      ((P.quadraticPairBlockTermProgram m).run
        (((qx, (qy, bxx)), (byy, bxy)),
          (k, l))) =
      phase (k • x + l • y) := by
  have hqzero : embedding (1 : P.K) =
      phase (0 : L) := by
    simp [hphase.at_zero]
  have hzeroPolarX :
      embedding (1 : P.K) =
        groupCopyPolarization L phase (0 : L) x := by
    simpa using (hphase.polar_nsmul_left 0 x x).symm
  have hzeroPolarY :
      embedding (1 : P.K) =
        groupCopyPolarization L phase (0 : L) y := by
    simpa using (hphase.polar_nsmul_left 0 y y).symm
  rw [P.quadraticPairBlockTermProgram_canonical
    m k l hk hl qx qy bxx byy bxy]
  have h := P.quadraticPairSchurPhaseProgram_embeds
    phase hphase embedding m k l hk hl
    x y (0 : L)
    qx qy 1 bxx byy bxy 1 1
    hqx hqy hqzero hbxx hbyy hbxy
    hzeroPolarX hzeroPolarY
  simpa [P.quadraticPairSchurPhaseProgram_canonical,
    hk, hl] using h

/-- The direct sum embeds to the complete list sum over the fixed
pair coordinates, without a field root catalog. -/
theorem Presentation.quadraticPairBlockDirectSumProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (m : ℕ) (x y : L)
    (qx qy bxx byy bxy : P.K)
    (hqx : embedding qx = phase x)
    (hqy : embedding qy = phase y)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x)
    (hbyy : embedding byy =
      groupCopyPolarization L phase y y)
    (hbxy : embedding bxy =
      groupCopyPolarization L phase x y) :
    embedding
      ((P.quadraticPairBlockDirectSumProgram m).run
        ((qx, (qy, bxx)), (byy, bxy))) =
      ((quadraticPairBlockCoordinates m).map fun pair =>
        phase (pair.1 • x + pair.2 • y)).sum := by
  rw [P.quadraticPairBlockDirectSumProgram_run,
    map_list_sum]
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair hpair
  rcases pair with ⟨k, l⟩
  obtain ⟨hk, hl⟩ : k < m ∧ l < m := by
    simpa [quadraticPairBlockCoordinates,
      List.mem_range] using hpair
  exact P.quadraticPairBlockTermProgram_embeds
    phase hphase embedding m k l
    hk hl x y qx qy bxx byy bxy
    hqx hqy hbxx hbyy hbxy

end SymPlGH.Statement
