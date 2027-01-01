module

public import Mathlib.GroupTheory.Coset.Basic
public import SymPlGH.Bridge.Presented.PresentedQuadraticAffineCosetSamples
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetGeneratorEquations
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicFinalEvaluator
public import SymPlGH.Bridge.Presented.PresentedQuadraticSupportedCosetGauge
public import SymPlGH.Bridge.Presented.PresentedQuadraticCoefficientWordSemantic
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Exact quadratic summation from values on the Smith coset
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

private theorem sum_over_generatorFibres
    {A B K : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [Semiring K]
    (f : A →+ B) [Fintype f.range] (g : f.range → K) :
    (∑ a : A, g (f.rangeRestrict a)) = (Nat.card f.ker : K) * ∑ b : f.range, g b := by
  have surj : Function.Surjective f.rangeRestrict := by
    intro b
    obtain ⟨a,ha⟩ := b.property
    exact ⟨a,Subtype.ext ha⟩
  have sameKernel : f.rangeRestrict.ker = f.ker := by
    ext a
    simp only [AddMonoidHom.mem_ker]
    exact ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩
  rw [← Fintype.sum_fiberwise f.rangeRestrict,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have fibreNat : Nat.card {a // f.rangeRestrict a = b} = Nat.card f.ker := by
    change Nat.card (f.rangeRestrict ⁻¹' {b} : Set A) = Nat.card f.ker
    rw [Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective surj b),sameKernel]
  have fibre : Fintype.card {a // f.rangeRestrict a = b} = Nat.card f.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact fibreNat
  have constant (a : {a // f.rangeRestrict a = b}) :
      g (f.rangeRestrict a.val) = g b := congrArg g a.property
  simp only [constant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fibre]

variable {d : ℕ} (P : Presentation d) (modulus : ℕ) (positive : 0 < modulus)
  (embedding : P.K →+* ℂ)

/-- An everywhere-quadratic table restricts quadratically to any
affine support system in its coefficient space. -/
theorem fixedCyclicQuadraticNetworkEasy_of_fullPhase
    (input : FixedCyclicQuadraticNetworkWord P)
    (phase : (⊤ : AddSubgroup (Fin input.1.1 → ZMod modulus)) → ℂ)
    (quadratic : GroupCopyQuadraticPhase (⊤ : AddSubgroup (Fin input.1.1 → ZMod modulus)) phase)
    (read : ∀ x : Fin input.1.1 → ZMod modulus,
      embedding ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (List.ofFn (fun i => (x i).val),input.2.2)) = phase ⟨x,trivial⟩) :
    FixedCyclicQuadraticNetworkEasy P modulus positive embedding input := by
  intro coset solve
  obtain ⟨width,valid,_⟩ := fixedCyclicQuadraticSupportProgram_some_exact P modulus positive input coset solve
  rcases coset with ⟨size,offset,generators⟩
  change size = input.1.1 at width
  subst size
  exact fixedProductSupportedFieldLaw_cosetGauge P embedding modulus _ valid ⊤ phase quadratic
    ([],(1,input.2.2)) trivial (fun _ => trivial) (fun w => read w.val)

private theorem unit_word_read (word : List ℕ) (canonical : ∀ a ∈ word, a < modulus) :
    (P.fieldQuadraticCoefficientWordProgram modulus).run (word,([],[])) = 1 := by
  rw [fieldQuadraticCoefficientWordProgram_eq_polynomial P modulus word [] [] canonical]
  simp [fixedProductQuadraticPolynomial]

/-- The same exact quadratic evaluator counts the multiplicity
of the representation by printed generators by using phase one
on the kernel equations. -/
theorem cosetGeneratorKernel_quadNetwork_count (coset : CosetWord) (valid : CosetValid modulus coset) :
    let input : FixedCyclicQuadraticNetworkWord P :=
      (cosetGeneratorKernelSystemProgram.run coset,(1,([],[])))
    FixedCyclicQuadraticNetworkEasy P modulus positive embedding input ∧
    fixedCyclicQuadraticNetworkValue P modulus positive input =
      (Nat.card (cosetTypedGeneratorHom modulus coset).ker : P.K) := by
  intro input
  have : NeZero modulus := ⟨positive.ne'⟩
  refine ⟨fixedCyclicQuadraticNetworkEasy_of_fullPhase P modulus positive embedding input
    (fun _ => 1) groupCopyQuadraticPhase_one (fun x => ?_),?_⟩
  · rw [show input.2.2 = ([],[]) from rfl,unit_word_read P modulus _ (by
      intro a mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact ZMod.val_lt _),map_one]
  · unfold fixedCyclicQuadraticNetworkValue
    have width : input.1.1 = coset.2.2.length := by
      simp only [input,cosetGeneratorKernelSystemProgram_run]
    let cast (c : Fin coset.2.2.length → ZMod modulus) := fun i : Fin input.1.1 => c (Fin.cast width i)
    have typedWord (c : Fin coset.2.2.length → ZMod modulus) :
        (List.ofFn fun i => (cast c i).val) = List.ofFn (fun i => (c i).val) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,width]
      · intro index hleft hright
        simp only [List.getElem_ofFn,cast]
        rfl
    let labelsEquiv : (Fin coset.2.2.length → ZMod modulus) ≃ (Fin input.1.1 → ZMod modulus) :=
      (finCongr width).arrowCongr (Equiv.refl _)
    rw [← labelsEquiv.sum_comp]
    have read (c : Fin coset.2.2.length → ZMod modulus) :
        (if SystemSolution modulus input.1
            (List.ofFn fun i => ((labelsEquiv c) i).val) then
          input.2.1 * (P.fieldQuadraticCoefficientWordProgram modulus).run
            ((List.ofFn fun i => ((labelsEquiv c) i).val),input.2.2) else 0) =
        if cosetTypedGeneratorHom modulus coset c = 0 then (1 : P.K) else 0 := by
      have listRead : (List.ofFn fun i => ((labelsEquiv c) i).val) = List.ofFn (fun i => (c i).val) :=
        typedWord c
      rw [listRead]
      change (if SystemSolution modulus (cosetGeneratorKernelSystemProgram.run coset)
          (List.ofFn fun i => (c i).val) then
            1 * (P.fieldQuadraticCoefficientWordProgram modulus).run
              (List.ofFn fun i => (c i).val,([],[])) else 0) = _
      rw [if_congr (cosetGeneratorKernelSystemProgram_solution_iff modulus coset valid c)
        rfl rfl]
      rw [unit_word_read P modulus _ (by
        intro a mem
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
        exact ZMod.val_lt _),mul_one]
    simp_rw [read]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    congr 1
    exact (Fintype.card_of_subtype _ (fun c => by simp [AddMonoidHom.mem_ker])).symm

section Program

abbrev N_presentedQuadraticAffineCosetSum := natBitEncoding
private abbrev U := unaryNatBitEncoding
abbrev Word_presentedQuadraticAffineCosetSum := listBitEncoding N_presentedQuadraticAffineCosetSum
abbrev PresentedQuadraticAffineCosetSum.Generators := listBitEncoding Word_presentedQuadraticAffineCosetSum
open PresentedQuadraticAffineCosetSum
abbrev Rows_presentedQuadraticAffineCosetSum := listBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding N_presentedQuadraticAffineCosetSum N_presentedQuadraticAffineCosetSum)) N_presentedQuadraticAffineCosetSum)
abbrev Fields_presentedQuadraticAffineCosetSum (P : Presentation d) :=
  prodBitEncoding P.bitEncoding (prodBitEncoding (listBitEncoding P.bitEncoding)
    (listBitEncoding (listBitEncoding P.bitEncoding)))

variable {X : Type} (bits : BitEncoding X)
  (read : Program (X × List ℕ) P.K (prodBitEncoding bits Word_presentedQuadraticAffineCosetSum) P.bitEncoding)

def sampledFreeNetworkProgram :
    Program (X × CosetWord) (FixedCyclicQuadraticNetworkWord P)
      (prodBitEncoding bits cosetEncoding) (fixedCyclicQuadraticNetworkEncoding P) := by
  let input := prodBitEncoding bits cosetEncoding
  let coset := projectSecond bits cosetEncoding
  let tail := (projectSecond N_presentedQuadraticAffineCosetSum (prodBitEncoding Word_presentedQuadraticAffineCosetSum Generators)).comp coset
  let generators := (projectSecond Word_presentedQuadraticAffineCosetSum Generators).comp tail
  let width := (framedListLengthUnary Word_presentedQuadraticAffineCosetSum).comp generators
  let rows := width.fanout (constant input Rows_presentedQuadraticAffineCosetSum [])
  exact rows.fanout (cosetReadPhaseTableProgram bits P read modulus)

private theorem sampledFreeNetworkProgram_run (x : X) (coset : CosetWord) :
    (sampledFreeNetworkProgram P modulus bits read).run (x,coset) =
      ((coset.2.2.length,[]),(cosetReadPhaseTableProgram bits P read modulus).run (x,coset)) := by
  simp [sampledFreeNetworkProgram]

def kernelCountNetworkProgram :
    Program CosetWord (FixedCyclicQuadraticNetworkWord P) cosetEncoding (fixedCyclicQuadraticNetworkEncoding P) :=
  cosetGeneratorKernelSystemProgram.fanout (constant cosetEncoding (Fields_presentedQuadraticAffineCosetSum P) (1,([],[])))

/-- Use the same fixed-cyclic evaluator for the sampled quadratic
word and for its generator multiplicity. Both input widths are paid
by the original generator list. -/
def affineCosetReadSumProgram
    (evaluate : Program (FixedCyclicQuadraticNetworkWord P) P.K
      (fixedCyclicQuadraticNetworkEncoding P) P.bitEncoding) :
    Program (X × CosetWord) P.K (prodBitEncoding bits cosetEncoding) P.bitEncoding :=
  P.divisionProgram.comp
    ((evaluate.comp (sampledFreeNetworkProgram P modulus bits read)).fanout
      ((evaluate.comp (kernelCountNetworkProgram P)).comp (projectSecond bits cosetEncoding)))

set_option backward.isDefEq.respectTransparency false in
/-- The sampled evaluator sums over each feasible assignment once.
Its two calls use the same exact evaluator, even when the Smith
generators are redundant. -/
theorem affineCosetReadSumProgram_exact
    [NeZero modulus]
    (evaluate : Program (FixedCyclicQuadraticNetworkWord P) P.K
      (fixedCyclicQuadraticNetworkEncoding P) P.bitEncoding)
    (exactEvaluate : ∀ input, FixedCyclicQuadraticNetworkEasy P modulus positive embedding input →
      evaluate.run input = fixedCyclicQuadraticNetworkValue P modulus positive input)
    (x : X) (coset : CosetWord) (valid : CosetValid modulus coset)
    (phase : (cosetTypedGeneratorHom modulus coset).range → P.K)
    (quadratic : GroupCopyQuadraticPhase (cosetTypedGeneratorHom modulus coset).range
      (fun k => embedding (phase k)))
    (baseLive : read.run (x,coset.2.1) ≠ 0)
    (exactPhase : ∀ (word : List ℕ) (kernel : (cosetTypedGeneratorHom modulus coset).range),
      word.length = coset.1 → (∀ a ∈ word, a < modulus) →
      cosetTypedVector modulus coset.1 word =
        cosetTypedVector modulus coset.1 coset.2.1 + kernel.val →
      read.run (x,word) = read.run (x,coset.2.1) * phase kernel) :
    (affineCosetReadSumProgram P modulus bits read evaluate).run (x,coset) =
      read.run (x,coset.2.1) * ∑ kernel : (cosetTypedGeneratorHom modulus coset).range, phase kernel := by
  let d := coset.2.2.length
  let f := cosetTypedGeneratorHom modulus coset
  let lift := f.rangeRestrict
  let shape : AddSubgroup (Fin d → ZMod modulus) := ⊤
  let onTop := lift.comp shape.subtype
  let a := read.run (x,coset.2.1)
  let q := (List.finRange d).map fun i => phase (lift (groupCopyCyclicUnit modulus d i))
  let B := (List.finRange d).map fun i => (List.finRange d).map fun j =>
    let v := lift (groupCopyCyclicUnit modulus d i)
    let w := lift (groupCopyCyclicUnit modulus d j)
    phase (v+w) / (phase v * phase w)
  let active : FixedCyclicQuadraticNetworkWord P := ((d,[]),(a,(q,B)))
  have activeRead : (sampledFreeNetworkProgram P modulus bits read).run (x,coset) = active := by
    rw [sampledFreeNetworkProgram_run,cosetReadPhaseTableProgram_exact bits P read modulus
      x coset valid phase baseLive exactPhase]
  have fieldRead (v : Fin d → ZMod modulus) :
      embedding ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (List.ofFn (fun i => (v i).val),active.2.2)) = embedding (phase (lift v)) := by
    apply Presentation.fieldQuadraticCoefficientWordProgram_embeds_cyclicWord P embedding quadratic modulus d lift
    · intro i
      simp [q]
      rfl
    · intro i j
      simp [B,groupCopyPolarization]
      rfl
  have activeEasy : FixedCyclicQuadraticNetworkEasy P modulus positive embedding active :=
    fixedCyclicQuadraticNetworkEasy_of_fullPhase P modulus positive embedding active
      (fun k : shape => embedding (phase (onTop k))) (quadratic.comp onTop) fieldRead
  have activeValue : fixedCyclicQuadraticNetworkValue P modulus positive active =
      a * ∑ v : Fin d → ZMod modulus, phase (lift v) := by
    unfold fixedCyclicQuadraticNetworkValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have bound : ∀ value ∈ (List.ofFn fun i => (v i).val), value < modulus := by
      intro _ mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact ZMod.val_lt _
    have satisfies : SystemSolution modulus active.1 (List.ofFn fun i => (v i).val) :=
      ⟨⟨positive,by simp [active]⟩,List.length_ofFn,bound,by simp [active]⟩
    rw [ite_eq_left satisfies,embedding.injective (fieldRead v)]
  have kernelRead : (kernelCountNetworkProgram P).run coset =
      (cosetGeneratorKernelSystemProgram.run coset,(1,([],[]))) := by
    simp [kernelCountNetworkProgram]
  obtain ⟨kernelEasy,kernelValue⟩ := cosetGeneratorKernel_quadNetwork_count P modulus positive embedding coset valid
  have kernelPos : 0 < Nat.card f.ker := Nat.card_pos
  have : CharZero P.K := charZero_of_inj_zero (fun n zero => Nat.cast_eq_zero.mp (by
    simpa only [map_natCast,map_zero] using congrArg embedding zero))
  have kernelNonzero : (Nat.card (cosetTypedGeneratorHom modulus coset).ker : P.K) ≠ 0 :=
    Nat.cast_ne_zero.mpr kernelPos.ne'
  simp only [affineCosetReadSumProgram,Program.comp_run,Program.fanout_run,projectSecond_run,
    P.divisionProgram_run, activeRead, kernelRead, exactEvaluate _ activeEasy, exactEvaluate _ kernelEasy, activeValue,
        kernelValue]
  rw [sum_over_generatorFibres (cosetTypedGeneratorHom modulus coset) phase,mul_left_comm]
  exact mul_div_cancel_left₀ _ kernelNonzero

end Program

end SymPlGH.Bridge
