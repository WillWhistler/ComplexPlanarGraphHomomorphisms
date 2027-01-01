module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticBlockTraceCap
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Statement.FieldListProductProgram
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Group.TypeTags.Pointwise

/-!
# Fixed-field caps for torsion phase entries

For a fixed positive exponent, the presented coefficient field has
only finitely many roots of unity of that exponent. Consequently
their canonical rational-coordinate encodings have a uniform
constant size bound. The physical Schur phase formulas preserve this
torsion condition, including the self-polarization factors needed at
two-primary order.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Encoding.IndexRemoval

noncomputable abbrev PresentedQuadraticPrimePowerFieldTorsionCap.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerFieldTorsionCap
abbrev N_presentedQuadraticPrimePowerFieldTorsionCap := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerFieldTorsionCap := listBitEncoding N_presentedQuadraticPrimePowerFieldTorsionCap
abbrev NLL_presentedQuadraticPrimePowerFieldTorsionCap := listBitEncoding NL_presentedQuadraticPrimePowerFieldTorsionCap
noncomputable abbrev PresentedQuadraticPrimePowerFieldTorsionCap.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerFieldTorsionCap.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerFieldTorsionCap (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerFieldTorsionCap.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerFieldTorsionCap.CappedTrace {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (Trace P)

/-- The canonical encodings of all roots of unity of fixed positive
order have a finite maximum in the presented field. -/
theorem Presentation.exists_torsion_bit_bound
    {d : ℕ} (P : Presentation d)
    (order : ℕ) (horder : 0 < order) :
    ∃ bound : ℕ, ∀ phase : P.K,
      phase ^ order = 1 →
        (E P).size phase ≤ bound := by
  classical
  let roots : Finset P.K :=
    (Polynomial.nthRoots order (1 : P.K)).toFinset
  refine ⟨roots.sup (fun phase => (E P).size phase), ?_⟩
  intro phase hphase
  apply Finset.le_sup
  simp only [roots, Multiset.mem_toFinset,
    Polynomial.mem_nthRoots horder]
  exact hphase

/-- The algebraic torsion invariant is closed under a fixed Schur
shift. The binomial self-polarization is retained explicitly. -/
theorem quadraticSchurPhaseValue_pow_of_torsion
    {d : ℕ} (P : Presentation d)
    (order k : ℕ) (qx qy bxx byx : P.K)
    (hqx : qx ^ order = 1)
    (hqy : qy ^ order = 1)
    (hbxx : bxx ^ order = 1)
    (hbyx : byx ^ order = 1) :
    (quadraticSchurPhaseValue P k qx qy bxx byx) ^
      order = 1 := by
  have power_torsion (x : P.K) (hx : x ^ order = 1)
      (exponent : ℕ) : (x ^ exponent) ^ order = 1 := by
    rw [← pow_mul, mul_comm exponent order, pow_mul,
      hx, one_pow]
  simp [quadraticSchurPhaseValue, mul_pow,
    power_torsion qx hqx,
    power_torsion bxx hbxx,
    power_torsion byx hbyx, hqy]

/-- A pair Schur shift is two successive torsion-preserving cyclic
shifts, with the cross polarization multiplied by a fixed power. -/
theorem quadraticPairSchurPhaseValue_pow_of_torsion
    {d : ℕ} (P : Presentation d)
    (order k l : ℕ)
    (qx qy qv bxx byy bxy bvx bvy : P.K)
    (hqx : qx ^ order = 1)
    (hqy : qy ^ order = 1)
    (hqv : qv ^ order = 1)
    (hbxx : bxx ^ order = 1)
    (hbyy : byy ^ order = 1)
    (hbxy : bxy ^ order = 1)
    (hbvx : bvx ^ order = 1)
    (hbvy : bvy ^ order = 1) :
    (quadraticPairSchurPhaseValue P k l
      qx qy qv bxx byy bxy bvx bvy) ^ order = 1 := by
  unfold quadraticPairSchurPhaseValue
  apply quadraticSchurPhaseValue_pow_of_torsion
    P order l qy
      (quadraticSchurPhaseValue P k qx qv bxx bvx)
      byy (bvy * bxy ^ k)
      hqy
  · exact quadraticSchurPhaseValue_pow_of_torsion
      P order k qx qv bxx bvx hqx hqv hbxx hbvx
  · exact hbyy
  · have hpow : (bxy ^ k) ^ order = 1 := by
      rw [← pow_mul, mul_comm k order, pow_mul,
        hbxy, one_pow]
    simp [mul_pow, hbvy, hpow]

/-- The paid cyclic Schur row preserves a common torsion order when
its physical packets are canonical and every input field entry has
that order. -/
theorem Presentation.quadraticSchurPhaseRowProgram_torsion
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (order b : ℕ) (qx bxx : P.K)
    (packets : List (ℕ × (P.K × P.K)))
    (hb : b < p ^ a)
    (hqx : qx ^ order = 1)
    (hbxx : bxx ^ order = 1)
    (hpackets : ∀ packet ∈ packets,
      packet.1 < p ^ a ∧
      packet.2.1 ^ order = 1 ∧
      packet.2.2 ^ order = 1) :
    ∀ q ∈ (P.quadraticSchurPhaseRowProgram
      p a hp ha).run ((b, (qx, bxx)), packets),
      q ^ order = 1 := by
  rw [P.quadraticSchurPhaseRowProgram_run]
  intro q hq
  obtain ⟨packet, hpacket, rfl⟩ := List.mem_map.mp hq
  rcases packet with ⟨c, qy, byx⟩
  obtain ⟨hc, hqy, hbyx⟩ := hpackets
    (c, (qy, byx)) hpacket
  rw [P.quadraticSchurPhasePacketProgram_run,
    P.quadraticSchurPhaseFromGramProgram_canonical
      p a hp ha b c hb hc]
  exact quadraticSchurPhaseValue_pow_of_torsion
    P order
    (primePowerSchurShiftValue p a hp ha b c)
    qx qy bxx byx hqx hqy hbxx hbyx

/-- A canonical paid pair phase packet preserves the common torsion
order for all eight field entries it reads. -/
theorem Presentation.quadraticPairSchurPhaseFromGramProgram_torsion
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (order b c d0 u v : ℕ)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d0 < p ^ a) (hu : u < p ^ a)
    (hv : v < p ^ a)
    (qx qy qv bxx byy bxy bvx bvy : P.K)
    (hqx : qx ^ order = 1)
    (hqy : qy ^ order = 1)
    (hqv : qv ^ order = 1)
    (hbxx : bxx ^ order = 1)
    (hbyy : byy ^ order = 1)
    (hbxy : bxy ^ order = 1)
    (hbvx : bvx ^ order = 1)
    (hbvy : bvy ^ order = 1) :
    ((P.quadraticPairSchurPhaseFromGramProgram
      p a hp ha).run
        (((b, (c, (d0, u))), v),
          ((qx, (qy, (qv, bxx))),
            (byy, (bxy, (bvx, bvy)))))) ^
      order = 1 := by
  rw [P.quadraticPairSchurPhaseFromGramProgram_canonical
    p a hp ha b c d0 u v hb hc hd hu hv]
  exact quadraticPairSchurPhaseValue_pow_of_torsion
    P order
    (primePowerPairSchurShiftValue
      p a hp ha b c d0 u v).1
    (primePowerPairSchurShiftValue
      p a hp ha b c d0 u v).2
    qx qy qv bxx byy bxy bvx bvy
    hqx hqy hqv hbxx hbyy hbxy hbvx hbvy

/-- A fixed cyclic block has only finitely many possible values when
its phase and polarization inputs have fixed torsion order. This
bounds its canonical field encoding without estimating cancellation
or rational-coordinate arithmetic inside the sum. -/
theorem Presentation.exists_cyclicBlock_bit_bound_of_torsion
    {d : ℕ} (P : Presentation d)
    (order m : ℕ) (horder : 0 < order) :
    ∃ bound : ℕ, ∀ qx bxx : P.K,
      qx ^ order = 1 → bxx ^ order = 1 →
        (E P).size
          ((P.quadraticCyclicBlockDirectSumProgram m).run
            (qx, bxx)) ≤ bound := by
  classical
  let roots : Finset P.K :=
    (Polynomial.nthRoots order (1 : P.K)).toFinset
  let inputs := roots.product roots
  refine ⟨inputs.sup (fun pair =>
      (E P).size
        ((P.quadraticCyclicBlockDirectSumProgram m).run
          pair)), ?_⟩
  intro qx bxx hqx hbxx
  have hmem : (qx, bxx) ∈ inputs := by
    have hqx' : qx ∈ roots := by
      simpa only [roots, Multiset.mem_toFinset,
        Polynomial.mem_nthRoots horder] using hqx
    have hbxx' : bxx ∈ roots := by
      simpa only [roots, Multiset.mem_toFinset,
        Polynomial.mem_nthRoots horder] using hbxx
    exact Finset.mk_mem_product hqx' hbxx'
  exact Finset.le_sup (s := inputs)
    (f := fun pair => (E P).size
      ((P.quadraticCyclicBlockDirectSumProgram m).run pair))
    hmem

/-- The same finite-catalog argument bounds the complete direct
two-generator block sum, including all two-primary cross phases. -/
theorem Presentation.exists_pairBlock_bit_bound_of_torsion
    {d : ℕ} (P : Presentation d)
    (order m : ℕ) (horder : 0 < order) :
    ∃ bound : ℕ, ∀ qx qy bxx byy bxy : P.K,
      qx ^ order = 1 → qy ^ order = 1 →
      bxx ^ order = 1 → byy ^ order = 1 →
      bxy ^ order = 1 →
        (E P).size
          ((P.quadraticPairBlockDirectSumProgram m).run
            ((qx, (qy, bxx)), (byy, bxy))) ≤ bound := by
  classical
  let roots : Finset P.K :=
    (Polynomial.nthRoots order (1 : P.K)).toFinset
  let inputs :=
    (roots.product (roots.product roots)).product
      (roots.product roots)
  refine ⟨inputs.sup (fun pair =>
      (E P).size
        ((P.quadraticPairBlockDirectSumProgram m).run
          pair)), ?_⟩
  intro qx qy bxx byy bxy hqx hqy hbxx hbyy hbxy
  have hmem (x : P.K) (hx : x ^ order = 1) :
      x ∈ roots := by
    simpa only [roots, Multiset.mem_toFinset,
      Polynomial.mem_nthRoots horder] using hx
  have htuple : ((qx, (qy, bxx)), (byy, bxy)) ∈
      inputs := by
    exact Finset.mk_mem_product
      (Finset.mk_mem_product (hmem qx hqx)
        (Finset.mk_mem_product
          (hmem qy hqy) (hmem bxx hbxx)))
      (Finset.mk_mem_product
        (hmem byy hbyy) (hmem bxy hbxy))
  exact Finset.le_sup (s := inputs)
    (f := fun pair => (E P).size
      ((P.quadraticPairBlockDirectSumProgram m).run pair))
    htuple

/-- Powers of a fixed `m`-th root belong to the common `2m`-torsion
catalog used for generator phases, also at the prime two. -/
theorem primePowerPolar_pow_two_modulus
    {d : ℕ} (P : Presentation d)
    (m residue : ℕ) (root : P.K)
    (hroot : root ^ m = 1) :
    (root ^ residue) ^ (2 * m) = 1 := by
  have htwo : root ^ (2 * m) = 1 := by
    rw [show 2 * m = m * 2 by omega,
      pow_mul, hroot, one_pow]
  rw [← pow_mul, mul_comm residue (2 * m),
    pow_mul, htwo, one_pow]

/-- A physical polarization-table read with in-bounds row and
column indices is exactly the fixed root raised to the Gram entry.
The packet readers use zero as their out-of-bounds default, so both
bounds are made explicit here. -/
theorem Presentation.quadraticSchurPolarRowsProgram_read
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (root : P.K)
    (gram : List (List ℕ))
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (row column : ℕ)
    (hrow : row < width)
    (hcolumn : column < width) :
    (((P.quadraticSchurPolarRowsProgram
      p a root).run gram)[row]?.getD [])[column]?.getD
        0 =
      root ^ primePowerGramRead gram row column := by
  have hrow' : row < gram.length := by
    rw [hgram.1]
    exact hrow
  have hcolumn' : column < gram[row].length := by
    rw [(hgram.2 gram[row]
      (List.getElem_mem hrow')).1]
    exact hcolumn
  have hbounds : ∀ r ∈ gram,
      ∀ value ∈ r, value < p ^ a := by
    intro r hr value hv
    exact (hgram.2 r hr).2 value hv
  rw [P.quadraticSchurPolarRowsProgram_canonical
    p a root gram hbounds]
  simp [primePowerGramRead,
    List.getElem?_eq_getElem hrow',
    List.getElem?_eq_getElem hcolumn']

/-- The complete physical cyclic phase row retains the fixed
`2m`-torsion condition when its input row does. The proof includes
all physical packet reads, so no unbounded phase word enters through
an out-of-range default. -/
theorem Presentation.quadraticSchurPhysicalPhaseRowProgram_torsion
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1)
    (pivot : ℕ) (hpivot : pivot < width)
    (gram : List (List ℕ))
    (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hphase : ∀ q ∈ phases,
      q ^ (2 * (p ^ a)) = 1) :
    ∀ q ∈ (P.quadraticSchurPhysicalPhaseRowProgram
      p a hp ha).run
      (pivot, (gram, (phases,
        (P.quadraticSchurPolarRowsProgram
          p a root).run gram))),
      q ^ (2 * (p ^ a)) = 1 := by
  let polar :=
    (P.quadraticSchurPolarRowsProgram
      p a root).run gram
  have hpivotPhase :
      (phases[pivot]?.getD 0) ^
        (2 * (p ^ a)) = 1 := by
    have hpivot' : pivot < phases.length := by
      rw [hphases]
      exact hpivot
    rw [List.getElem?_eq_getElem hpivot']
    simpa only [Option.getD_some] using
      hphase phases[pivot]
        (List.getElem_mem hpivot')
  have hpolarRead (row column : ℕ)
      (hrow : row < width)
      (hcolumn : column < width) :
      ((polar[row]?.getD [])[column]?.getD
        0) ^ (2 * (p ^ a)) = 1 := by
    rw [P.quadraticSchurPolarRowsProgram_read
      p a width root gram hgram
      row column hrow hcolumn]
    exact primePowerPolar_pow_two_modulus P
      (p ^ a) (primePowerGramRead gram row column)
      root hroot
  have hpivotGram :
      (gram[pivot]?.getD [])[pivot]?.getD 0 <
        p ^ a := by
    exact primePowerGramRead_lt
      (p ^ a) width (pow_pos hp.pos a)
      gram hgram pivot pivot
  rw [P.quadraticSchurPhysicalPhaseRowProgram_run]
  apply P.quadraticSchurPhaseRowProgram_torsion
    p a hp ha (2 * (p ^ a))
    ((gram[pivot]?.getD [])[pivot]?.getD 0)
    (phases[pivot]?.getD 0)
    ((polar[pivot]?.getD [])[pivot]?.getD 0)
    (quadraticSchurPhysicalPackets
      pivot gram phases polar)
    hpivotGram hpivotPhase
    (hpolarRead pivot pivot hpivot hpivot)
  intro packet hpacket
  have hraw : packet ∈ phases.mapIdx
      (fun index qy =>
        ((gram[index]?.getD [])[pivot]?.getD 0,
          (qy,
            (polar[index]?.getD [])[pivot]?.getD 0))) := by
    exact List.eraseIdx_subset hpacket
  rw [List.mapIdx_eq_ofFn, List.mem_ofFn'] at hraw
  obtain ⟨index, rfl⟩ := hraw
  have hindex : (index : ℕ) < width := by
    rw [← hphases]
    exact index.isLt
  constructor
  · exact primePowerGramRead_lt
      (p ^ a) width (pow_pos hp.pos a)
      gram hgram index pivot
  constructor
  · exact hphase phases[index]
      (List.getElem_mem index.isLt)
  · exact hpolarRead index pivot hindex hpivot

/-- The complete physical pair phase row retains `2m` torsion,
including the cross factor used by a two-primary unit pair. -/
theorem Presentation.quadraticPairPhysicalPhaseRowProgram_torsion
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1)
    (first second : ℕ)
    (hfirst : first < width) (hsecond : second < width)
    (gram : List (List ℕ))
    (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hphase : ∀ q ∈ phases,
      q ^ (2 * (p ^ a)) = 1) :
    ∀ q ∈ (P.quadraticPairPhysicalPhaseRowProgram
      p a hp ha).run
      ((first, second), (gram, (phases,
        (P.quadraticSchurPolarRowsProgram
          p a root).run gram))),
      q ^ (2 * (p ^ a)) = 1 := by
  let polar :=
    (P.quadraticSchurPolarRowsProgram
      p a root).run gram
  have hphaseRead (index : ℕ)
      (hindex : index < width) :
      (phases[index]?.getD 0) ^
        (2 * (p ^ a)) = 1 := by
    have hindex' : index < phases.length := by
      rw [hphases]
      exact hindex
    rw [List.getElem?_eq_getElem hindex']
    simpa only [Option.getD_some] using
      hphase phases[index]
        (List.getElem_mem hindex')
  have hpolarRead (row column : ℕ)
      (hrow : row < width)
      (hcolumn : column < width) :
      ((polar[row]?.getD [])[column]?.getD
        0) ^ (2 * (p ^ a)) = 1 := by
    rw [P.quadraticSchurPolarRowsProgram_read
      p a width root gram hgram
      row column hrow hcolumn]
    exact primePowerPolar_pow_two_modulus P
      (p ^ a) (primePowerGramRead gram row column)
      root hroot
  have hgramRead (row column : ℕ) :
      primePowerGramRead gram row column < p ^ a :=
    primePowerGramRead_lt
      (p ^ a) width (pow_pos hp.pos a)
      gram hgram row column
  rw [P.quadraticPairPhysicalPhaseRowProgram_run]
  intro q hq
  obtain ⟨packet, hpacket, rfl⟩ := List.mem_map.mp hq
  have hraw : packet ∈ phases.mapIdx
      (fun index qv =>
        quadraticPairPhysicalPacket
          first second gram phases polar index qv) := by
    exact eraseTwo_subset _ first second hpacket
  rw [List.mapIdx_eq_ofFn, List.mem_ofFn'] at hraw
  obtain ⟨index, rfl⟩ := hraw
  have hindex : (index : ℕ) < width := by
    rw [← hphases]
    exact index.isLt
  simpa only [quadraticPairPhysicalPacket,
    primePowerGramRead] using
    (P.quadraticPairSchurPhaseFromGramProgram_torsion
      p a hp ha (2 * (p ^ a))
      (primePowerGramRead gram first first)
      (primePowerGramRead gram first second)
      (primePowerGramRead gram second second)
      (primePowerGramRead gram index first)
      (primePowerGramRead gram index second)
      (hgramRead first first)
      (hgramRead first second)
      (hgramRead second second)
      (hgramRead index first)
      (hgramRead index second)
      (phases[first]?.getD 0)
      (phases[second]?.getD 0)
      (phases.get index)
      ((polar[first]?.getD [])[first]?.getD 0)
      ((polar[second]?.getD [])[second]?.getD 0)
      ((polar[first]?.getD [])[second]?.getD 0)
      ((polar[index.val]?.getD [])[first]?.getD 0)
      ((polar[index.val]?.getD [])[second]?.getD 0)
      (hphaseRead first hfirst)
      (hphaseRead second hsecond)
      (by
        simpa only [List.get_eq_getElem] using
          (hphase (phases[index.val])
            (List.getElem_mem index.isLt)))
      (hpolarRead first first hfirst hfirst)
      (hpolarRead second second hsecond hsecond)
      (hpolarRead first second hfirst hsecond)
      (hpolarRead index first hindex hfirst)
      (hpolarRead index second hindex hsecond))

/-- The explicit physical trace cap is a fixed natural-coefficient
quadratic polynomial in the source Gram row count. -/
noncomputable def Presentation.quadraticAutomaticBlockTraceCapPolynomial
    {d : ℕ} (_P : Presentation d)
    (p a phaseBound blockBound : ℕ) : Polynomial ℕ :=
  let numericBound := N_presentedQuadraticPrimePowerFieldTorsionCap.size (p ^ a)
  Polynomial.C (16 * (numericBound + 1)) *
      Polynomial.X ^ 2 +
    Polynomial.C
      (24 + 4 * (phaseBound + 1) +
        2 * (blockBound + 1)) * Polynomial.X +
    Polynomial.C 17

/-- The block trace cap polynomial at a width is the block trace cap at that width. -/
theorem Presentation.quadraticAutomaticBlockTraceCapPolynomial_eval
    {d : ℕ} (P : Presentation d)
    (p a phaseBound blockBound width : ℕ) :
    (P.quadraticAutomaticBlockTraceCapPolynomial
      p a phaseBound blockBound).eval width =
      P.quadraticAutomaticBlockTraceCap
        p a width phaseBound blockBound := by
  simp only [Presentation.quadraticAutomaticBlockTraceCapPolynomial,
    Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X,
    Presentation.quadraticAutomaticBlockTraceCap]
  ring

/-- A standard-TM2 machine reads the physical framed source Gram
rows and prints the explicit quadratic cap in unary. The two field
entry bounds are fixed when this machine is constructed. -/
noncomputable def Presentation.quadraticAutomaticBlockTraceCapProgram
    {d : ℕ} (P : Presentation d)
    (p a phaseBound blockBound : ℕ) :
    Program (List (List ℕ)) ℕ NLL_presentedQuadraticPrimePowerFieldTorsionCap
      unaryNatBitEncoding :=
  (fixedNaturalPolynomialEval
    (P.quadraticAutomaticBlockTraceCapPolynomial
      p a phaseBound blockBound)).comp
    (framedListLengthUnary NL_presentedQuadraticPrimePowerFieldTorsionCap)

/-- The block trace cap program returns the block trace cap for the number of Gram rows and the two
    bounds. -/
@[simp] theorem Presentation.quadraticAutomaticBlockTraceCapProgram_run
    {d : ℕ} (P : Presentation d)
    (p a phaseBound blockBound : ℕ)
    (gram : List (List ℕ)) :
    (P.quadraticAutomaticBlockTraceCapProgram
      p a phaseBound blockBound).run gram =
      P.quadraticAutomaticBlockTraceCap
        p a gram.length phaseBound blockBound := by
  simp [Presentation.quadraticAutomaticBlockTraceCapProgram,
    P.quadraticAutomaticBlockTraceCapPolynomial_eval]

/-- Print the source-paid unary cap from the framed Gram width,
initialize an empty ordered block-value list, and run the capped
homogeneous pivot trace. This is a standard-TM2 program on every
input, including malformed physical states. -/
noncomputable def Presentation.quadraticAutomaticHomogeneousTraceProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (phaseBound blockBound : ℕ) :
    Program (List (List ℕ) × List P.K)
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (State P) (CappedTrace P) := by
  let input := State P
  let gram : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerFieldTorsionCap :=
    projectFirst NLL_presentedQuadraticPrimePowerFieldTorsionCap (EL P)
  let cap : Program _ ℕ input unaryNatBitEncoding :=
    (P.quadraticAutomaticBlockTraceCapProgram
      p a phaseBound blockBound).comp gram
  let values : Program _ (List P.K) input (EL P) :=
    constant input (EL P) []
  let trace : Program _
      ((List (List ℕ) × List P.K) × List P.K)
      input (Trace P) :=
    (Program.identity input).fanout values
  exact (P.quadraticAutomaticBlockTraceCappedFoldProgram
    p a hp ha root).comp (cap.fanout trace)

/-- The homogeneous trace program runs the capped block trace fold. -/
@[simp] theorem Presentation.quadraticAutomaticHomogeneousTraceProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (phaseBound blockBound : ℕ)
    (gram : List (List ℕ)) (phases : List P.K) :
    (P.quadraticAutomaticHomogeneousTraceProgram
      p a hp ha root phaseBound blockBound).run
        (gram, phases) =
      (P.quadraticAutomaticBlockTraceCappedFoldProgram
        p a hp ha root).run
          (P.quadraticAutomaticBlockTraceCap
              p a gram.length phaseBound blockBound,
            ((gram, phases), [])) := by
  change
    (P.quadraticAutomaticBlockTraceCappedFoldProgram
      p a hp ha root).run
        ((P.quadraticAutomaticBlockTraceCapProgram
            p a phaseBound blockBound).run gram,
          ((gram, phases), [])) = _
  rw [P.quadraticAutomaticBlockTraceCapProgram_run]

/-- The costed homogeneous evaluator multiplies the selected direct
cyclic and pair block values in their physical order. It uses the
field-list product, which runs in polynomial time for variable-length
lists in the fixed presented field. -/
noncomputable def Presentation.quadraticAutomaticHomogeneousProductProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (phaseBound blockBound : ℕ) :
    Program (List (List ℕ) × List P.K) P.K
      (State P) (E P) := by
  let traced : Program _
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (State P) (CappedTrace P) :=
    P.quadraticAutomaticHomogeneousTraceProgram
      p a hp ha root phaseBound blockBound
  let trace : Program _
      ((List (List ℕ) × List P.K) × List P.K)
      (State P) (Trace P) :=
    (projectSecond unaryNatBitEncoding (Trace P)).comp
      traced
  let blocks : Program _ (List P.K)
      (State P) (EL P) :=
    (projectSecond (State P) (EL P)).comp trace
  exact P.fieldListProduct.comp blocks

/-- The homogeneous product program multiplies the block values of the trace. -/
@[simp] theorem Presentation.quadraticAutomaticHomogeneousProductProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (phaseBound blockBound : ℕ)
    (gram : List (List ℕ)) (phases : List P.K) :
    (P.quadraticAutomaticHomogeneousProductProgram
      p a hp ha root phaseBound blockBound).run
        (gram, phases) =
      ((P.quadraticAutomaticHomogeneousTraceProgram
        p a hp ha root phaseBound blockBound).run
          (gram, phases)).2.2.prod := by
  change P.fieldListProduct.run
    (((P.quadraticAutomaticHomogeneousTraceProgram
      p a hp ha root phaseBound blockBound).run
        (gram, phases)).2.2) = _
  rw [P.fieldListProduct_run]

end SymPlGH.Statement
