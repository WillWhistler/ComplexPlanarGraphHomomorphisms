module

public import SymPlGH.Problem.FixedPowerExtension
public import SymPlGH.Problem.Native.NativeAtomProbeChart
public import SymPlGH.Problem.Native.NativeOwnerBankChart
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers

/-!
# Fixed square roots for the original regular bank

The roots can be chosen before the source banks or the input
diagram. Every subsequent atom rank and right-class width is
bounded by the fixed number of physical colours on its shore.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.ExactFieldPresentation

open SymPlGH.CopyPartition
open scoped Classical

/-- One fixed extension supplies every positive natural square root
through the chosen bound, with the original conjugation law. -/
theorem exists_conjugateExtension_sqrtThrough (F : ExactFieldPresentation) (q : ℕ) :
    ∃ (L : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] L.K),
      (∀ z, L.intoQbar (lift z) = F.intoQbar z) ∧
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      ∀ n ≤ q, ∃ root : L.K, L.complexEmbedding root = balancedCopyScale n := by
  obtain ⟨L,lift,keep,conjugation,values,_,square,_⟩ := F.exists_fixed_powerExtension_withConjugation
    (by decide : 0 < 2) Nat.one_pos (fun i : Fin (q+1) => (i.val : F.K)) (fun _ : Unit => 1)
  refine ⟨L,lift,keep,conjugation,fun n hn => ?_⟩
  let i : Fin (q+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have raw : L.complexEmbedding (values i)^2 = (n : ℂ) := by
    rw [← map_pow,square i,map_natCast,map_natCast]
  have target : (balancedCopyScale n)^2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (raw.trans target.symm) with same | reverse
  · exact ⟨values i,same⟩
  · exact ⟨-values i,by rw [map_neg,reverse,neg_neg]⟩

end PlanarCounting.Statement.ExactFieldPresentation

namespace SymPlGH.SplitExpectationModel

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {T : Matrix (I × I) (I × I) ℂ}

/-- A block size is at most the dimension of the represented shore. -/
theorem size_le_physicalCard (D : SplitExpectationModel I T) (a : Fin D.blockCount) :
    D.size a ≤ Fintype.card I := by
  have same :
      (Fintype.card (SplitBlockCarrier D.size D.multiplicity) : ℂ) = Fintype.card I := by
    calc
      _ = (D.unitaryᴴ * D.unitary).trace := by rw [D.isometry,Matrix.trace_one]
      _ = (D.unitary * D.unitaryᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [D.coisometry,Matrix.trace_one]
  have cardEq : Fintype.card (SplitBlockCarrier D.size D.multiplicity) = Fintype.card I := by exact_mod_cast same
  let within (i : Fin (D.size a)) : SplitBlockCarrier D.size D.multiplicity :=
    ⟨a,i,⟨0,D.multiplicity_pos a⟩⟩
  have injective : Function.Injective within := by
    intro i j equal
    exact congrArg Prod.fst (Sigma.mk.inj_iff.mp equal).2.eq
  rw [← cardEq,← Fintype.card_fin (D.size a)]
  exact Fintype.card_le_of_injective within injective

end SymPlGH.SplitExpectationModel

namespace SymPlGH.TwoSorted.NativeCarryChart

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ} {d : R.PortCurrent}

omit [DecidableEq I] in
/-- The actual fine-class width counts a subset of the original
physical colours. -/
theorem fineWidth_le_physicalCard (T : NativeCarryChart side R colour emb d J C) :
    T.fineWidth ≤ Fintype.card I := by
  let y := Classical.choice ‹Nonempty I›
  rw [← T.fineCount (T.fine y),← Finset.card_univ]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end SymPlGH.TwoSorted.NativeCarryChart

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {QL : NativeUniformCodeModel D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {QR : NativeUniformCodeModel D.residuePalette true (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (BL : NativeBankShoreData QL) (BR : NativeBankShoreData QR)
  (C : D.RightEntranceCarriers BR.control period phasePeriod)

variable [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2))]
local notation "emb" => D.presentation.field.complexEmbedding
local notation "T" => (rightCarryChartForControl (half := 1) D (NativeBankShoreData.control BR)
  (RightEntranceCarriers.positive C) (RightEntranceCarriers.hadamard C)
  (RightEntranceCarriers.fine C) (RightEntranceCarriers.fine C))

/-- Select the three required field lengths from the one fixed
source presentation, at the actual two atoms and fine width. -/
theorem exists_originalBankRootCoefficients
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, emb root = balancedCopyScale n) :
    ∃ lRoot rRoot dRoot : D.presentation.field.K,
      emb lRoot = QL.codeAtomLength BL.root ∧ emb rRoot = QR.codeAtomLength BR.root ∧
      emb dRoot = balancedCopyScale (T).fineWidth := by
  let _ : Nonempty (Fin q) := ⟨⟨0,C.positive⟩⟩
  have leftBound : QL.split.size BL.root ≤ q := by
    simpa only [Fintype.card_fin] using QL.split.size_le_physicalCard BL.root
  have rightBound : QR.split.size BR.root ≤ q := by
    simpa only [Fintype.card_fin] using QR.split.size_le_physicalCard BR.root
  have fineBound : (T).fineWidth ≤ q := by
    simpa only [Fintype.card_fin] using (T).fineWidth_le_physicalCard
  obtain ⟨lRoot,lRead⟩ := fixed (QL.split.size BL.root) leftBound
  obtain ⟨rRoot,rRead⟩ := fixed (QR.split.size BR.root) rightBound
  obtain ⟨dRoot,dRead⟩ := fixed (T).fineWidth fineBound
  exact ⟨lRoot,rRoot,dRoot,lRead,rRead,dRead⟩

end SymPlGH.TwoSorted.FramedProductData
