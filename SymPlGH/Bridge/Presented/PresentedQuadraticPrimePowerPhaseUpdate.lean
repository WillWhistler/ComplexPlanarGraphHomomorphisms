module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurRow
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTwoGeneratorReconstruction
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Field-valued generator phase after a cyclic Schur shift

The Gram update replaces a surviving generator `y` by `y + k • x`,
where `x` is the selected cyclic pivot and `k` is a canonical residue.
At even order its new phase needs both the original value of `x` and
its self-polarization. A fixed-residue marker table makes each power
source-paid in the presented field.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPhaseUpdate := natBitEncoding
abbrev PresentedQuadraticPrimePowerPhaseUpdate.Pair := prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate N_presentedQuadraticPrimePowerPhaseUpdate
open PresentedQuadraticPrimePowerPhaseUpdate

/-- The canonical coefficient of the orthogonal generator shift
`y + k • x`, where `b` is the unit pivot and `c` its cross Gram entry. -/
def primePowerSchurShiftValue
    (p a : ℕ) (_hp : p.Prime) (_ha : 0 < a)
    (b c : ℕ) : ℕ := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos _hp.pos a)⟩
  exact (-(b : ZMod (p ^ a))⁻¹ * (c : ZMod (p ^ a))).val

/-- The Schur shift value is a reduced residue. -/
theorem primePowerSchurShiftValue_lt
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) :
    primePowerSchurShiftValue p a hp ha b c < p ^ a := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  exact ZMod.val_lt _

/-- Modulo `p ^ a`, the Schur shift value is `-b⁻¹ c`. -/
theorem primePowerSchurShiftValue_cast
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) :
    (primePowerSchurShiftValue p a hp ha b c :
      ZMod (p ^ a)) =
      -(b : ZMod (p ^ a))⁻¹ * (c : ZMod (p ^ a)) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  simp [primePowerSchurShiftValue]

/-- The Schur shift makes the updated generator orthogonal to the pivot. -/
theorem primePowerSchurShiftValue_orthogonal
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) (hb : IsUnit (b : ZMod (p ^ a))) :
    (b : ZMod (p ^ a)) *
        (primePowerSchurShiftValue p a hp ha b c :
          ZMod (p ^ a)) + (c : ZMod (p ^ a)) = 0 := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  rw [primePowerSchurShiftValue_cast]
  calc
    (b : ZMod (p ^ a)) *
        (-(b : ZMod (p ^ a))⁻¹ * (c : ZMod (p ^ a))) +
        (c : ZMod (p ^ a)) =
      -((b : ZMod (p ^ a)) *
        (b : ZMod (p ^ a))⁻¹) * (c : ZMod (p ^ a)) +
        (c : ZMod (p ^ a)) := by ring
    _ = 0 := by simp [ZMod.mul_inv_of_unit _ hb]

/-- A fixed pair table pays for the chosen pivot and cross residues;
its output is the exact orthogonal shift coefficient. -/
noncomputable def primePowerSchurShiftProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (ℕ × ℕ) ℕ Pair N_presentedQuadraticPrimePowerPhaseUpdate :=
  fixedFiniteValueTableProgram Pair N_presentedQuadraticPrimePowerPhaseUpdate
    ((List.range (p ^ a)).product (List.range (p ^ a)))
    (fun pair => primePowerSchurShiftValue p a hp ha
      pair.1 pair.2) 0

/-- The Schur shift program computes the Schur shift value. -/
theorem primePowerSchurShiftProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) (hb : b < p ^ a) (hc : c < p ^ a) :
    (primePowerSchurShiftProgram p a hp ha).run (b, c) =
      primePowerSchurShiftValue p a hp ha b c := by
  apply fixedFiniteValueTableProgram_mem Pair N_presentedQuadraticPrimePowerPhaseUpdate
    ((List.range (p ^ a)).product (List.range (p ^ a)))
    (fun pair => primePowerSchurShiftValue p a hp ha
      pair.1 pair.2) 0 (b, c)
  simp [List.mem_range, hb, hc]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith

namespace SymPlGH.Statement

open SymPlGH.Bridge SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPhaseUpdate := natBitEncoding
abbrev PresentedQuadraticPrimePowerPhaseUpdate.Markers := listBitEncoding unitBitEncoding
open PresentedQuadraticPrimePowerPhaseUpdate
variable {d : ℕ}
noncomputable abbrev PresentedQuadraticPrimePowerPhaseUpdate.E (P : Presentation d) := P.bitEncoding
noncomputable abbrev PhaseData (P : Presentation d) :=
  prodBitEncoding (E P)
    (prodBitEncoding (E P)
      (prodBitEncoding (E P) (E P)))
noncomputable abbrev PresentedQuadraticPrimePowerPhaseUpdate.PhaseInput (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate (PhaseData P)
noncomputable abbrev GramPhaseInput
    (P : Presentation d) :=
  prodBitEncoding (prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate N_presentedQuadraticPrimePowerPhaseUpdate) (PhaseData P)
noncomputable abbrev ShiftControl
    (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate (prodBitEncoding (E P) (E P))
noncomputable abbrev ShiftPacket
    (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate (prodBitEncoding (E P) (E P))
noncomputable abbrev ShiftPacketInput
    (P : Presentation d) :=
  prodBitEncoding (ShiftControl P) (ShiftPacket P)
noncomputable abbrev ShiftRowInput
    (P : Presentation d) :=
  prodBitEncoding (ShiftControl P)
    (listBitEncoding (ShiftPacket P))

/-- Compile a fixed finite table of unary exponent markers. The
source provides `k`; the fixed function `exponent` may be the identity
or `k.choose 2`. -/
noncomputable def fixedSchurPowerMarkersProgram
    (bound : ℕ) (exponent : ℕ → ℕ) :
    Program ℕ (List Unit) N_presentedQuadraticPrimePowerPhaseUpdate Markers :=
  fixedFiniteValueTableProgram N_presentedQuadraticPrimePowerPhaseUpdate Markers
    (List.range bound)
    (fun k => List.replicate (exponent k) ()) []

/-- The power markers program writes the markers of an exponent. -/
theorem fixedSchurPowerMarkersProgram_canonical
    (bound : ℕ) (exponent : ℕ → ℕ)
    (k : ℕ) (hk : k < bound) :
    (fixedSchurPowerMarkersProgram bound exponent).run k =
      List.replicate (exponent k) () := by
  exact fixedFiniteValueTableProgram_mem N_presentedQuadraticPrimePowerPhaseUpdate Markers
    (List.range bound)
    (fun k => List.replicate (exponent k) ()) []
    k (List.mem_range.mpr hk)

/-- The exact field value required after shifting a generator by
`k` copies of the selected cyclic pivot. The four field inputs are
`q(x)`, `q(y)`, `B(x,x)`, and `B(y,x)` in that order. -/
def quadraticSchurPhaseValue
    {d : ℕ} (P : Presentation d)
    (k : ℕ) (qx qy bxx byx : P.K) : P.K :=
  qy * (qx ^ k * bxx ^ (k.choose 2)) * byx ^ k

/-- Standard-TM2 fixed-field update of a surviving generator phase.
The residue modulus is compiled into the two finite marker tables;
each field operation uses the supplied presentation programs. -/
noncomputable def Presentation.quadraticSchurPhaseProgram
    {d : ℕ} (P : Presentation d) (modulus : ℕ) :
    Program (ℕ × (P.K × (P.K × (P.K × P.K))))
      P.K (PhaseInput P) (E P) := by
  let input := PhaseInput P
  let dataEncoding := PhaseData P
  let k : Program _ ℕ input N_presentedQuadraticPrimePowerPhaseUpdate :=
    projectFirst N_presentedQuadraticPrimePowerPhaseUpdate dataEncoding
  let data : Program _ (P.K × (P.K × (P.K × P.K)))
      input dataEncoding :=
    projectSecond N_presentedQuadraticPrimePowerPhaseUpdate dataEncoding
  let qx : Program _ P.K input (E P) :=
    (projectFirst (E P)
      (prodBitEncoding (E P) (prodBitEncoding (E P) (E P)))).comp
        data
  let rest : Program _ (P.K × (P.K × P.K))
      input (prodBitEncoding (E P)
        (prodBitEncoding (E P) (E P))) :=
    (projectSecond (E P)
      (prodBitEncoding (E P) (prodBitEncoding (E P) (E P)))).comp
        data
  let qy : Program _ P.K input (E P) :=
    (projectFirst (E P)
      (prodBitEncoding (E P) (E P))).comp rest
  let polar : Program _ (P.K × P.K)
      input (prodBitEncoding (E P) (E P)) :=
    (projectSecond (E P)
      (prodBitEncoding (E P) (E P))).comp rest
  let bxx : Program _ P.K input (E P) :=
    (projectFirst (E P) (E P)).comp polar
  let byx : Program _ P.K input (E P) :=
    (projectSecond (E P) (E P)).comp polar
  let markers : Program _ (List Unit) input Markers :=
    (fixedSchurPowerMarkersProgram modulus id).comp k
  let chooseMarkers : Program _ (List Unit)
      input Markers :=
    (fixedSchurPowerMarkersProgram modulus
      (fun n => n.choose 2)).comp k
  let qxPower : Program _ P.K input (E P) :=
    P.fieldPowerMarkersProgram.comp (qx.fanout markers)
  let bxxPower : Program _ P.K input (E P) :=
    P.fieldPowerMarkersProgram.comp (bxx.fanout chooseMarkers)
  let byxPower : Program _ P.K input (E P) :=
    P.fieldPowerMarkersProgram.comp (byx.fanout markers)
  let pivotPhase : Program _ P.K input (E P) :=
    P.multiplicationProgram.comp (qxPower.fanout bxxPower)
  let shifted : Program _ P.K input (E P) :=
    P.multiplicationProgram.comp (qy.fanout pivotPhase)
  exact P.multiplicationProgram.comp
    (shifted.fanout byxPower)

/-- The Schur phase program computes the canonical phase. -/
theorem Presentation.quadraticSchurPhaseProgram_canonical
    {d : ℕ} (P : Presentation d) (modulus k : ℕ)
    (qx qy bxx byx : P.K) (hk : k < modulus) :
    (P.quadraticSchurPhaseProgram modulus).run
        (k, (qx, (qy, (bxx, byx)))) =
      quadraticSchurPhaseValue P k qx qy bxx byx := by
  simp [Presentation.quadraticSchurPhaseProgram,
    fixedSchurPowerMarkersProgram_canonical,
    quadraticSchurPhaseValue, hk]

/-- The printed field update embeds to the exact quadratic phase of
the shifted generator. The even-order self-polarization term is
retained explicitly. -/
theorem Presentation.quadraticSchurPhaseProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus k : ℕ) (hk : k < modulus)
    (x y : L) (qx qy bxx byx : P.K)
    (hqx : embedding qx = phase x)
    (hqy : embedding qy = phase y)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x)
    (hbyx : embedding byx =
      groupCopyPolarization L phase y x) :
    embedding ((P.quadraticSchurPhaseProgram modulus).run
      (k, (qx, (qy, (bxx, byx))))) =
        phase (y + k • x) := by
  rw [P.quadraticSchurPhaseProgram_canonical
    modulus k qx qy bxx byx hk]
  simp only [quadraticSchurPhaseValue, map_mul, map_pow,
    hqx, hqy, hbxx, hbyx]
  rw [hphase.phase_add y (k • x),
    hphase.phase_nsmul k x,
    hphase.polar_nsmul_right k y x]

/-- Select the orthogonal cyclic shift from its two printed Gram
residues, then compute the updated generator phase in the fixed
presented field. -/
noncomputable def Presentation.quadraticSchurPhaseFromGramProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × ℕ) ×
      (P.K × (P.K × (P.K × P.K))))
      P.K (GramPhaseInput P) (E P) := by
  let gram : Program _ (ℕ × ℕ)
      (GramPhaseInput P) (prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate N_presentedQuadraticPrimePowerPhaseUpdate) :=
    projectFirst (prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate N_presentedQuadraticPrimePowerPhaseUpdate) (PhaseData P)
  let phaseData : Program _ (P.K × (P.K × (P.K × P.K)))
      (GramPhaseInput P) (PhaseData P) :=
    projectSecond (prodBitEncoding N_presentedQuadraticPrimePowerPhaseUpdate N_presentedQuadraticPrimePowerPhaseUpdate) (PhaseData P)
  let shift : Program _ ℕ (GramPhaseInput P) N_presentedQuadraticPrimePowerPhaseUpdate :=
    (FiniteNetworkCyclicSmith.primePowerSchurShiftProgram
      p a hp ha).comp gram
  exact (P.quadraticSchurPhaseProgram (p ^ a)).comp
    (shift.fanout phaseData)

/-- The Schur phase from Gram program computes the canonical phase. -/
theorem Presentation.quadraticSchurPhaseFromGramProgram_canonical
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) (hb : b < p ^ a) (hc : c < p ^ a)
    (qx qy bxx byx : P.K) :
    (P.quadraticSchurPhaseFromGramProgram p a hp ha).run
        ((b, c), (qx, (qy, (bxx, byx)))) =
      quadraticSchurPhaseValue P
        (FiniteNetworkCyclicSmith.primePowerSchurShiftValue
          p a hp ha b c) qx qy bxx byx := by
  simp [Presentation.quadraticSchurPhaseFromGramProgram,
    FiniteNetworkCyclicSmith.primePowerSchurShiftProgram_canonical,
    P.quadraticSchurPhaseProgram_canonical,
    FiniteNetworkCyclicSmith.primePowerSchurShiftValue_lt,
    hb, hc]

/-- If the inputs embed to the phases of `x`, `y` and the polarizations at `(x, x)` and `(y, x)`,
    the Schur phase program embeds to the phase of `y + s • x`, with `s` the prime power Schur
    shift of `(b, c)`. -/
theorem Presentation.quadraticSchurPhaseFromGramProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) (hb : b < p ^ a) (hc : c < p ^ a)
    (x y : L) (qx qy bxx byx : P.K)
    (hqx : embedding qx = phase x)
    (hqy : embedding qy = phase y)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x)
    (hbyx : embedding byx =
      groupCopyPolarization L phase y x) :
    embedding ((P.quadraticSchurPhaseFromGramProgram p a hp ha).run
        ((b, c), (qx, (qy, (bxx, byx))))) =
      phase (y +
        FiniteNetworkCyclicSmith.primePowerSchurShiftValue
          p a hp ha b c • x) := by
  rw [P.quadraticSchurPhaseFromGramProgram_canonical
    p a hp ha b c hb hc qx qy bxx byx]
  simp only [quadraticSchurPhaseValue, map_mul, map_pow,
    hqx, hqy, hbxx, hbyx]
  rw [hphase.phase_add y
      (FiniteNetworkCyclicSmith.primePowerSchurShiftValue
        p a hp ha b c • x),
    hphase.phase_nsmul
      (FiniteNetworkCyclicSmith.primePowerSchurShiftValue
        p a hp ha b c) x,
    hphase.polar_nsmul_right
      (FiniteNetworkCyclicSmith.primePowerSchurShiftValue
        p a hp ha b c) y x]

/-- A paid client for one surviving generator packet. The retained
control is the pivot Gram residue, its phase and self-polarization;
the packet prints a cross Gram residue, generator phase and cross
polarization. -/
noncomputable def Presentation.quadraticSchurPhasePacketProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × (P.K × P.K)) ×
      (ℕ × (P.K × P.K))) P.K
      (ShiftPacketInput P) (E P) := by
  let control : Program _ (ℕ × (P.K × P.K))
      (ShiftPacketInput P) (ShiftControl P) :=
    projectFirst (ShiftControl P) (ShiftPacket P)
  let packet : Program _ (ℕ × (P.K × P.K))
      (ShiftPacketInput P) (ShiftPacket P) :=
    projectSecond (ShiftControl P) (ShiftPacket P)
  let b : Program _ ℕ (ShiftPacketInput P) N_presentedQuadraticPrimePowerPhaseUpdate :=
    (projectFirst N_presentedQuadraticPrimePowerPhaseUpdate (prodBitEncoding (E P) (E P))).comp
      control
  let pivotPhase : Program _ (P.K × P.K)
      (ShiftPacketInput P) (prodBitEncoding (E P) (E P)) :=
    (projectSecond N_presentedQuadraticPrimePowerPhaseUpdate (prodBitEncoding (E P) (E P))).comp
      control
  let qx : Program _ P.K (ShiftPacketInput P) (E P) :=
    (projectFirst (E P) (E P)).comp pivotPhase
  let bxx : Program _ P.K (ShiftPacketInput P) (E P) :=
    (projectSecond (E P) (E P)).comp pivotPhase
  let c : Program _ ℕ (ShiftPacketInput P) N_presentedQuadraticPrimePowerPhaseUpdate :=
    (projectFirst N_presentedQuadraticPrimePowerPhaseUpdate (prodBitEncoding (E P) (E P))).comp
      packet
  let survivingPhase : Program _ (P.K × P.K)
      (ShiftPacketInput P) (prodBitEncoding (E P) (E P)) :=
    (projectSecond N_presentedQuadraticPrimePowerPhaseUpdate (prodBitEncoding (E P) (E P))).comp
      packet
  let qy : Program _ P.K (ShiftPacketInput P) (E P) :=
    (projectFirst (E P) (E P)).comp survivingPhase
  let byx : Program _ P.K (ShiftPacketInput P) (E P) :=
    (projectSecond (E P) (E P)).comp survivingPhase
  exact (P.quadraticSchurPhaseFromGramProgram p a hp ha).comp
    ((b.fanout c).fanout
      (qx.fanout (qy.fanout (bxx.fanout byx))))

/-- The Schur phase packet program computes the phase packet. -/
@[simp] theorem Presentation.quadraticSchurPhasePacketProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) (qx bxx qy byx : P.K) :
    (P.quadraticSchurPhasePacketProgram p a hp ha).run
        ((b, (qx, bxx)), (c, (qy, byx))) =
      (P.quadraticSchurPhaseFromGramProgram p a hp ha).run
        ((b, c), (qx, (qy, (bxx, byx)))) := by
  simp [Presentation.quadraticSchurPhasePacketProgram]

/-- A framed row map updates all surviving normalized generator
phases from the retained pivot data and supplied source packets. -/
noncomputable def Presentation.quadraticSchurPhaseRowProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × (P.K × P.K)) ×
      List (ℕ × (P.K × P.K)))
      (List P.K) (ShiftRowInput P)
      (listBitEncoding (E P)) :=
  retainedWordRow (P.quadraticSchurPhasePacketProgram
    p a hp ha)

/-- The Schur phase row program computes the phase row. -/
@[simp] theorem Presentation.quadraticSchurPhaseRowProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (control : ℕ × (P.K × P.K))
    (packets : List (ℕ × (P.K × P.K))) :
    (P.quadraticSchurPhaseRowProgram p a hp ha).run
        (control, packets) =
      packets.map fun packet =>
        (P.quadraticSchurPhasePacketProgram
          p a hp ha).run (control, packet) := by
  simp [Presentation.quadraticSchurPhaseRowProgram]

end SymPlGH.Statement
