module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapLast
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareReading

/-!
# The last class union and the averaged entry

See Lemmas 17.26 and 17.27 and Section 12.

For an input `G` let `d_z(x)` be the value of the labelled template of its compiled expression at the tuple of tags `z`
with the labelled table at the exterior label `x` (`entryAt`), `N(z) = Σ_x σ(d_z(x)) d_z(x)` the last summed norm
(`normSumL_last_avg`) and `H(z, w) = Σ_x σ(d_z(x)) d_w(x)` the last comparison kernel (`lastKernel`, on joined tuples).
After a complex embedding `κ` turning `σ` into conjugation put `v_z = (κ d_z(x))_x` and `M_z = v_z v_z*`. Then
`Tr M_z = κ N(z)`, `Tr(M_z M_w) = κ H(z, w) · conj(κ H(z, w))`, and the sum of the entries of `M_z` is
`|κ Σ_x d_z(x)|²`.

* **The programs**: the comparison of two tuples sums over the enumerated exterior labels the conjugate of the strand
  value of a template at the first tuple times its strand value at the second tuple (`refPairSumProgramL`), and tests
  the sum for nonzero; the test sums the strand values at one tuple over the exterior labels and tests the sum for
  nonzero; the averaged entry multiplies that sum by a fixed scale. Their context is the input, whose template they
  read from the group codes (`lastSameProgramL`, `lastKeepProgramL`, `avgEntryProgramL`, `compiledTemplateP`).
* **The class union hypotheses of the last step** (`lastUnion_hypotheses`): on the support of the last summed norm, with
  the constant key, the matrices `M_z`, the bound `|J₀|` and the operation of the family, the comparison decides
  equality of the matrices and the test decides `Σ_x d_z(x) ≠ 0`, when the last summed norm, the last comparison kernel
  and the sum of the entries are scaled members of the family.
* **The final witness** (`lastWitness`, `lastWitness_isSupportWitness`): the class union of the last step after the cap
  rule up to the last summed norm is a support witness of the record `|J₀|⁻¹ Σ_x d_z(x)`, and **the averaged entry**
  computes it (`avgEntry`, `avgEntry_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.GHStatement PlanarCounting.Statement
open SymPlGH.Evaluation.Odd.Record LabelProp

/-! ## Squared absolute values -/

/-- A sum of squared absolute values vanishes only if every term does. -/
theorem sum_star_mul_self_eq_zero_iff {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ∑ x, star (v x) * v x = 0 ↔ ∀ x, v x = 0 := by
  have h : ∀ x, star (v x) * v x = (Complex.normSq (v x) : ℂ) := fun x => by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  simp only [h]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, Complex.normSq_eq_zero]

/-- `s * star s` is nonzero iff `s` is nonzero. -/
theorem mul_star_ne_zero_iff (s : ℂ) : s * star s ≠ 0 ↔ s ≠ 0 :=
  ⟨fun h hs => h (by rw [hs, zero_mul]), fun hs => mul_ne_zero hs (star_ne_zero.mpr hs)⟩

/-- The rank-one positive matrix of a vector vanishes only with the vector. -/
theorem vecMulVec_star_eq_zero_iff {ι : Type} (v : ι → ℂ) : vecMulVec v (star v) = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    have hx := congrFun (congrFun h x) x
    rw [vecMulVec_apply, Matrix.zero_apply, Pi.star_apply] at hx
    rcases mul_eq_zero.mp hx with h' | h'
    · exact h'
    · exact star_eq_zero.mp h'
  · rintro rfl
    ext x y
    simp [vecMulVec_apply]

/-- **The trace of a product of two rank-one positive matrices**. -/
theorem trace_vecMulVec_star_mul {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    (vecMulVec v (star v) * vecMulVec w (star w)).trace = (∑ x, star (v x) * w x) * ∑ x, star (w x) * v x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **The sum of the entries of a rank-one positive matrix** is the squared absolute value of the sum of the vector. -/
theorem sum_vecMulVec_star {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ∑ x, ∑ y, vecMulVec v (star v) x y = (∑ x, v x) * star (∑ x, v x) := by
  rw [star_sum, Finset.sum_mul_sum]
  simp only [vecMulVec_apply, Pi.star_apply]

/-- The first half of an appended tuple is the first tuple. -/
theorem halfTuple_append_false {n d : ℕ} (a b : Fin n → Fin d) : halfTuple false (Fin.append a b) = a := by
  funext i
  exact Fin.append_left a b i

/-- The second half of an appended tuple is the second tuple. -/
theorem halfTuple_append_true {n d : ℕ} (a b : Fin n → Fin d) : halfTuple true (Fin.append a b) = b := by
  funext i
  exact Fin.append_right a b i

/-- The exchange of the two halves of `Fin (n + n)`. -/
def swapHalves (n : ℕ) : Fin (n + n) → Fin (n + n) := Fin.append (Fin.natAdd n) (Fin.castAdd n)

/-- Swapping the halves of an appended tuple swaps the tuples. -/
theorem append_comp_swapHalves {n d : ℕ} (a b : Fin n → Fin d) : Fin.append a b ∘ swapHalves n = Fin.append b a := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · show Fin.append a b (swapHalves n (Fin.castAdd n i)) = Fin.append b a (Fin.castAdd n i)
    rw [swapHalves, Fin.append_left, Fin.append_right, Fin.append_left]
  · show Fin.append a b (swapHalves n (Fin.natAdd n i)) = Fin.append b a (Fin.natAdd n i)
    rw [swapHalves, Fin.append_right, Fin.append_left, Fin.append_right]

namespace Strand

/-! ## The programs of the last class union and of the averaged entry -/

section Pair

variable {m R D nA nC nJ : ℕ} [NeZero D]
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (T : Fin m → Matrix (Fin d) (Fin d) L.K)
  (σ : L.K →+* L.K)

/-- **The comparison sum of a template of labelled atoms at two tuples**: the sum over the enumerated exterior labels
of the conjugate of its strand value at the first tuple, read twice, times its strand value at the second tuple, read
twice. -/
def refPairSumProgramL :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) L.K
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC)))
      L.toValueCodecPresentation.bitEncoding := by
  let I := prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC))
  let labels := constant I (listBitEncoding (finBitEncoding nJ)) (List.finRange nJ)
  let ctx := projectFirst I (finBitEncoding nJ)
  let j := projectSecond I (finBitEncoding nJ)
  let zs := (projectFirst (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC))).comp ctx
  let tp := (projectSecond (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC))).comp ctx
  let a := (projectFirst (listBitEncoding (finBitEncoding D)) (listBitEncoding (finBitEncoding D))).comp zs
  let b := (projectSecond (listBitEncoding (finBitEncoding D)) (listBitEncoding (finBitEncoding D))).comp zs
  let atA := (refValueProgramLAt tabP L par T).comp ((j.fanout (a.fanout a)).fanout tp)
  let atB := (refValueProgramLAt tabP L par T).comp ((j.fanout (b.fanout b)).fanout tp)
  let conj := SymPlGH.Statement.rationalLinearProgram L.toValueCodecPresentation L.toValueCodecPresentation
    σ.toRatAlgHom.toLinearMap
  exact L.toValueCodecPresentation.fieldListSum.comp ((retainedWordRow
    (L.toValueCodecPresentation.multiplicationProgram.comp ((conj.comp atA).fanout atB))).comp
      ((Program.identity I).fanout labels))

set_option backward.isDefEq.respectTransparency false in
/-- The pair sum program computes the labelled pair value sum. -/
theorem refPairSumProgramL_run (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    (refPairSumProgramL tabP L par T σ).run (z, P) =
      ∑ j : Fin nJ, σ ((strandValueProgram L par T).run (P.map (instantiateRefL (tabOfProgramAt tabP j) (z.1, z.1)))) *
        (strandValueProgram L par T).run (P.map (instantiateRefL (tabOfProgramAt tabP j) (z.2, z.2))) := by
  rw [Fin.sum_univ_def]
  simp [refPairSumProgramL, refValueProgramLAt_run]
  rfl

open Classical in
/-- **The nonzero test of the comparison sum of a template of labelled atoms at two tuples.** -/
def refPairNonzeroProgramL :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) Bool
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC))) boolBitEncoding :=
  lessThan.comp ((constant _ natBitEncoding 0).fanout
    (L.toValueCodecPresentation.fieldNonzeroFlagProgram.comp (refPairSumProgramL tabP L par T σ)))

set_option backward.isDefEq.respectTransparency false in
/-- The pair nonzero program decides whether the labelled pair value sum is nonzero. -/
theorem refPairNonzeroProgramL_run (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    (refPairNonzeroProgramL tabP L par T σ).run (z, P) = true ↔ (refPairSumProgramL tabP L par T σ).run (z, P) ≠ 0 := by
  classical
  unfold refPairNonzeroProgramL
  simp only [Program.comp_run, Program.fanout_run, constant_run, lessThan_run,
    SymPlGH.Statement.Presentation.fieldNonzeroFlagProgram_run]
  split_ifs with h <;> simp [h]

variable {C : Type} (bits : BitEncoding C)
  (template : Program C (List (RefEntryL m R nA nC)) bits (listBitEncoding (refEntryLBits m R nA nC)))

/-- **The comparison of the last class union**: the comparison sum of the template of the context at the two tuples is
nonzero. -/
def lastSameProgramL : Program (C × (List (Fin D) × List (Fin D))) Bool
    (prodBitEncoding bits (prodBitEncoding (SymPlGH.Evaluation.Summation.wordBits D)
      (SymPlGH.Evaluation.Summation.wordBits D))) boolBitEncoding :=
  (refPairNonzeroProgramL tabP L par T σ).comp
    ((projectSecond bits (tuplesBits D)).fanout (template.comp (projectFirst bits (tuplesBits D))))

set_option backward.isDefEq.respectTransparency false in
/-- The last same-step program returns `true` iff the sum over labels `j` of `σ` of the value of
    the instantiated template at `(a, a)` times its value at `(b, b)` is nonzero. -/
theorem lastSameProgramL_run (c : C) (a b : List (Fin D)) :
    (lastSameProgramL tabP L par T σ bits template).run (c, (a, b)) = true ↔
      ∑ j : Fin nJ, σ ((strandValueProgram L par T).run ((template.run c).map
          (instantiateRefL (tabOfProgramAt tabP j) (a, a)))) *
        (strandValueProgram L par T).run ((template.run c).map (instantiateRefL (tabOfProgramAt tabP j) (b, b))) ≠
          0 := by
  rw [lastSameProgramL, Program.comp_run]
  simp only [Program.fanout_run, projectSecond_run, projectFirst_run, Program.comp_run]
  rw [refPairNonzeroProgramL_run, refPairSumProgramL_run]

/-- **The test of the last class union**: the strand value of the template of the context at the tuple, read twice and
summed over the exterior labels, is nonzero. -/
def lastKeepProgramL : Program (C × List (Fin D)) Bool
    (prodBitEncoding bits (SymPlGH.Evaluation.Summation.wordBits D)) boolBitEncoding :=
  (refSumNonzeroProgramL tabP L par T).comp
    (((projectSecond bits (SymPlGH.Evaluation.Summation.wordBits D)).fanout
      (projectSecond bits (SymPlGH.Evaluation.Summation.wordBits D))).fanout
      (template.comp (projectFirst bits (SymPlGH.Evaluation.Summation.wordBits D))))

set_option backward.isDefEq.respectTransparency false in
/-- The last keep-step program decides whether the last value is nonzero. -/
theorem lastKeepProgramL_run (c : C) (a : List (Fin D)) :
    (lastKeepProgramL tabP L par T bits template).run (c, a) = true ↔
      ∑ j : Fin nJ, (strandValueProgram L par T).run ((template.run c).map
        (instantiateRefL (tabOfProgramAt tabP j) (a, a))) ≠ 0 := by
  rw [lastKeepProgramL, Program.comp_run]
  simp only [Program.fanout_run, projectSecond_run, projectFirst_run, Program.comp_run]
  exact refSumNonzeroProgramL_run tabP L par T (a, a) (template.run c)

/-- **The averaged entry**: a fixed scale times the strand value of the template of the context at the tuple, read
twice and summed over the exterior labels. -/
def avgEntryProgramL (scale : L.K) : Program (C × List (Fin D)) L.K
    (prodBitEncoding bits (listBitEncoding (finBitEncoding D))) L.toValueCodecPresentation.bitEncoding :=
  L.toValueCodecPresentation.multiplicationProgram.comp
    ((constant _ L.toValueCodecPresentation.bitEncoding scale).fanout
      ((refValueSumProgramL tabP L par T).comp
        (((projectSecond bits (listBitEncoding (finBitEncoding D))).fanout
          (projectSecond bits (listBitEncoding (finBitEncoding D)))).fanout
          (template.comp (projectFirst bits (listBitEncoding (finBitEncoding D)))))))

set_option backward.isDefEq.respectTransparency false in
/-- The averaged entry program computes the averaged entry of the template. -/
theorem avgEntryProgramL_run (scale : L.K) (c : C) (a : List (Fin D)) :
    (avgEntryProgramL tabP L par T bits template scale).run (c, a) =
      scale * ∑ j : Fin nJ, (strandValueProgram L par T).run ((template.run c).map
        (instantiateRefL (tabOfProgramAt tabP j) (a, a))) := by
  rw [avgEntryProgramL]
  simp only [Program.comp_run, Program.fanout_run, constant_run, projectSecond_run, projectFirst_run,
    SymPlGH.Statement.Presentation.multiplicationProgram_run]
  rw [refValueSumProgramL_run]

end Pair

end Strand

namespace Ribbon

open Strand SymPlGH.Geometry SymPlGH.Evaluation.Summation

section Last

variable {L : ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters]
  {N : ℕ} {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (D : ℕ) [NeZero D] (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (κ : L.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x)) (hσ : ∀ x, σc (σc x) = x) (hJ : Nonempty J₀)

/-- **The entry at a label**: the value of the labelled template of the compiled expression of an input at a tuple of
tags, with the labelled table at the exterior label `x`. -/
abbrev entryAt (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀) : L.K :=
  refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
    (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
    (compiledTemplateSL ρ (stdConfig ρ.words) (sOf ρ) (couponLLc ρ roleOf (d := D) (nJ := nJ))
      (readerLLc ρ roleOf (d := D) (nJ := nJ)) (compiledGroupsOf hN ρ.words collect (code G)))

/-- **The last comparison kernel** of an input on joined tuples: `H(z, w) = Σ_x σ(entryAt G z x) entryAt G w x`. -/
abbrev lastKernel (G : NonemptyConnectedPublicGraphInput)
    (u : Fin (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G))) →
      Fin D) : L.K :=
  ∑ x : J₀, σc (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G
      (halfTuple false u) x) *
    entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G (halfTuple true u) x

/-- **The labelled template of the compiled expression of an input**, printed from its group codes. -/
abbrev compiledTemplateP : Program NonemptyConnectedPublicGraphInput
    (List (RefEntryL (lettersOfL 2 (closedSlots N Tb) D nJ) (closedSlots N Tb * posBound ρ roleOf (d := D))
      (withReaders Tb.signature).coupons (1 + 2 * N))) nonemptyConnectedPublicGraphBits
    (listBitEncoding (refEntryLBits (lettersOfL 2 (closedSlots N Tb) D nJ)
      (closedSlots N Tb * posBound ρ roleOf (d := D)) (withReaders Tb.signature).coupons (1 + 2 * N))) :=
  (compiledTemplateSLProgram ρ roleCode (sOf ρ) (couponLLc ρ roleOf (d := D) (nJ := nJ))
    (readerLLc ρ roleOf (d := D) (nJ := nJ))).comp groupsP

include hcollect hcode hgroups hcov hpar hfrL hfrRL hplainL in
/-- **At the enumerated label of `x` the strand value of the printed template of an input is the entry at `x`.** -/
theorem strandValue_compiledTemplateP (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀) :
    (strandValueProgram L par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
      (((compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)).run G).map
        (instantiateRefL (tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (eJ x)) (List.ofFn z, List.ofFn z))) =
      entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x := by
  have hfit := compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  rw [Program.comp_run, hgroups, compiledTemplateSLProgram_run, tabOfProgramAt_tabLabc]
  exact strandValue_compiledTemplateSL ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par parI hpar hfrL
    hfrRL hplainL hcov (stdConfig ρ.words) _ hfit _

include hcollect hcode hcov hpar hfrL hfrRL hplainL hσ in
/-- **The last summed norm is the sum over the labels of the squared entries**. -/
theorem lastNorm_eq (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) :
    lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z =
      ∑ x : J₀, σc (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) *
        entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x :=
  normSumL_last_avg ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov (stdConfig ρ.words) hσ parI hpar
    hfrL hfrRL hplainL (compiledGroupsOf hN ρ.words collect (code G))
    (compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all) z

include hcollect hcode hcov hpar hfrL hfrRL hplainL hσ hκ in
/-- **A tuple with a nonzero sum of the entries has a nonzero last summed norm.** -/
theorem lastNorm_ne_zero_of_sum (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (h : ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x ≠ 0) :
    lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z ≠ 0 := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  intro h0
  have h1 := congrArg κ h0
  rw [lastNorm_eq ρ hN collect hcollect code hcode D roleOf hcov tagTr lineR trXL eJ crd frL frRL frSh plainML σc par
    parI hpar hfrL hfrRL hplainL hσ G z, map_zero, map_sum] at h1
  simp only [map_mul, hκ] at h1
  exact hx (κ.injective (by rw [(sum_star_mul_self_eq_zero_iff _).mp h1 x, map_zero]))

include hcollect hcode hgroups hcov hpar hfrL hfrRL hplainL hκ hσ hJ in
/-- **The class union hypotheses of the last step** (the last class union): on the support of the last
summed norm, with the constant key and the classes of the matrices `M_z = v_z v_z*`, `v_z = (κ d_z(x))_x`, the
comparison decides equality of the matrices (`Tr(M_z M_w) = κ H(z, w) · conj(κ H(z, w))`) and the test decides
`Σ_x d_z(x) ≠ 0`, which is constant on the classes (the sum of the entries of `M_z` is `|κ Σ_x d_z(x)|²`); at most
`|J₀|` classes occur. The last summed norm, the last comparison kernel and the sum of the entries are scaled members of
the family. -/
theorem lastUnion_hypotheses (G : NonemptyConnectedPublicGraphInput)
    (hNm : (fun z => lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G))))
    (hH : (fun u => lastKernel ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G u) ∈
      family.scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G))))
    (hS : (fun z => ∑ x : J₀,
        entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G)))) :
    ∃ cls : (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Fin (Fintype.card J₀),
      ClassUnionHypotheses nonemptyConnectedPublicGraphBits
        (lastSameProgramL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
          (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) σc nonemptyConnectedPublicGraphBits
          (compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)))
        (lastKeepProgramL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
          (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) nonemptyConnectedPublicGraphBits
          (compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)))
        (Fintype.card J₀) (familyOp (L.toMatrixValuePresentation D) family hfin) G
        (fun z => lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z ≠ 0) cls
        (fun z => ∑ x : J₀,
          entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x ≠ 0) := by
  classical
  have : Nonempty J₀ := hJ
  set kt := tagCount (compiledExprOf ρ hN collect (code G)) with hkt
  set d := entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G with hd
  set v : (Fin kt → Fin D) → J₀ → ℂ := fun z x => κ (d z x) with hv
  set Mz : (Fin kt → Fin D) → Matrix J₀ J₀ ℂ := fun z => vecMulVec (v z) (star (v z)) with hMz
  have hop := familyOp_spec (L.toMatrixValuePresentation D) family hfin
  have pos : ∀ z, IsGram (Mz z) := fun z => isGram_vecMulVec (v z)
  -- the last summed norm, the comparison kernel and the matrices
  have hκN : ∀ z, κ (lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z) =
      ∑ x, star (v z x) * v z x := by
    intro z
    rw [lastNorm_eq ρ hN collect hcollect code hcode D roleOf hcov tagTr lineR trXL eJ crd frL frRL frSh plainML σc par
      parI hpar hfrL hfrRL hplainL hσ G z, map_sum]
    simp only [map_mul, hκ, hv]
    rfl
  have hsupp : ∀ z, lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z ≠ 0 ↔
      Mz z ≠ 0 := by
    intro z
    rw [hMz, Ne, Ne, vecMulVec_star_eq_zero_iff, ← map_eq_zero_iff κ κ.injective, hκN z,
      sum_star_mul_self_eq_zero_iff, funext_iff]
    rfl
  have hHval : ∀ a b, lastKernel ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G
      (Fin.append a b) = ∑ x, σc (d a x) * d b x := by
    intro a b
    simp only [lastKernel, halfTuple_append_false, halfTuple_append_true, hd]
  have hκH : ∀ a b, κ (∑ x, σc (d a x) * d b x) = ∑ x, star (v a x) * v b x := by
    intro a b
    rw [map_sum]
    simp only [map_mul, hκ, hv]
  have hstar : ∀ a b, ∑ x, star (v b x) * v a x = star (∑ x, star (v a x) * v b x) := by
    intro a b
    rw [star_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star]
  have htr : ∀ a b, (Mz a * Mz b).trace = (∑ x, star (v a x) * v b x) * star (∑ x, star (v a x) * v b x) := by
    intro a b
    rw [hMz, trace_vecMulVec_star_mul, hstar a b]
  -- the field kernel `H(z, w) H(w, z)` on the joined tuples
  set f : (Fin (kt + kt) → Fin D) → L.K := fun u =>
    lastKernel ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G u *
      lastKernel ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G (u ∘ swapHalves kt)
    with hf
  have hfmem : f ∈ family.scaled.functions (kt + kt) := family.scaled.mul hH (family.scaled.reindex hH (swapHalves kt))
  have hfM : ∀ a b, κ (f (Fin.append a b)) = (Mz a * Mz b).trace := by
    intro a b
    rw [hf]
    beta_reduce
    rw [append_comp_swapHalves, hHval, hHval, map_mul, hκH, hκH, htr, hstar a b]
  have R1 := oneNonzeroValue_of_mem family hfin κ Mz pos f hfmem hfM
  have hpresF : PreservesRelation (familyOp (L.toMatrixValuePresentation D) family hfin) fun u => f u ≠ 0 :=
    hop.2 _ f hfmem
  -- the sum of the entries
  have hκS : ∀ z, κ (∑ x, d z x) = ∑ x, v z x := fun z => by rw [map_sum]
  have hpass : ∀ z, (∑ x, d z x ≠ 0) ↔ (∑ x, v z x) * star (∑ x, v z x) ≠ 0 := by
    intro z
    rw [mul_star_ne_zero_iff, ← hκS, Ne, Ne, map_eq_zero_iff κ κ.injective]
  refine classUnion_of_prefixStep nonemptyConnectedPublicGraphBits _ _ (Fintype.card J₀)
    (familyOp (L.toMatrixValuePresentation D) family hfin) G Mz (fun _ => ()) pos R1 hsupp ?_ (by simp)
    Fintype.card_pos hop.1 (hop.2 _ _ hNm) ?_ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (labelCongruence_of_mem (P := L.toMatrixValuePresentation D) κ
      (familyOp (L.toMatrixValuePresentation D) family hfin) Mz pos R1 f hpresF hfM _ hsupp) ?_ ?_
  · -- passing is constant on a class
    intro a b _ _ _ hab
    rw [hpass a, hpass b, ← sum_vecMulVec_star, ← sum_vecMulVec_star]
    exact Iff.of_eq (congrArg (· ≠ 0) (congrArg (fun A : Matrix J₀ J₀ ℂ => ∑ x, ∑ y, A x y) hab))
  · -- the passing union is preserved
    intro a b c ha hb hc
    have hp := hop.2 _ _ hS a b c ha.2 hb.2 hc.2
    exact ⟨lastNorm_ne_zero_of_sum ρ hN collect hcollect code hcode D roleOf hcov tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par parI hpar hfrL hfrRL hplainL κ hκ hσ G _ hp, hp⟩
  · -- the comparison
    intro a b _ _
    rw [lastSameProgramL_run, ← Equiv.sum_comp eJ]
    simp only [strandValue_compiledTemplateP ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov
      tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G]
    rw [htr, mul_star_ne_zero_iff, ← hκH, Ne, Ne, map_eq_zero_iff κ κ.injective]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  · -- the test
    intro a _
    rw [lastKeepProgramL_run, ← Equiv.sum_comp eJ]
    simp only [strandValue_compiledTemplateP ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov
      tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G]
    exact Iff.rfl

variable (Wd : CapWitnessData D (fun G => tagCount (compiledExprOf ρ hN collect (code G)))
    (fun G => lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G))

include hJ in
/-- **The final support witness**: the class union of the last step, with the input as its context, after
the cap rule up to the last summed norm. -/
def lastWitness : Program NonemptyConnectedPublicGraphInput (RecordFrameCode D) nonemptyConnectedPublicGraphBits
    (recordFrameCodeBits D) :=
  (classUnionProgram nonemptyConnectedPublicGraphBits
      (lastSameProgramL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) σc nonemptyConnectedPublicGraphBits
        (compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)))
      (lastKeepProgramL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) nonemptyConnectedPublicGraphBits
        (compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)))
      (Fintype.card J₀) (@Fintype.card_pos J₀ _ hJ) 0 (familyOp (L.toMatrixValuePresentation D) family hfin)).comp
    ((Program.identity nonemptyConnectedPublicGraphBits).fanout
      (capWitness Wd.ebits Wd.same Wd.keep Wd.r Wd.positive Wd.fallback Wd.operation nonemptyConnectedPublicGraphBits
        Wd.start Wd.steps))

/-- **The averaged entry**: `|J₀|⁻¹` times the sum over the exterior labels of the strand values
of the printed template of the input at the tuple, read twice. -/
def avgEntry : Program (RecordEntryQuery NonemptyConnectedPublicGraphInput D) L.K
    (recordEntryQueryBits nonemptyConnectedPublicGraphBits) L.toValueCodecPresentation.bitEncoding :=
  avgEntryProgramL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
    (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) nonemptyConnectedPublicGraphBits
    (compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)) (Fintype.card J₀ : L.K)⁻¹

end Last

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
