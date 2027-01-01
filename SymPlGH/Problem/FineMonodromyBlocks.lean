module

public import SymPlGH.Problem.NativeFine.NativeFineMonodromyChannel

/-!
# The fine code contains both monodromy block families

Read the scalar for each code atom by tracing the corresponding
original matrix block. Applying the second host channel puts
each such coefficient matrix in the same code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)

/-- Membership of both slice families implies membership of
the entire operator in the tensor product of the atom spans. -/
theorem exists_fineMonodromy_atomExpansion
    (T : Matrix (I × I) (I × I) ℂ) (one : ∀ a, D.multiplicity a = 1)
    (left : ∀ p : I × I, D.commutantChannel *ᵥ entries (adjacentKraus (unitaryHostKraus T) p) =
      entries (adjacentKraus (unitaryHostKraus T) p))
    (right : ∀ p : I × I, D.commutantChannel *ᵥ
      entries (adjacentKraus (unitaryHostKraus (T.submatrix (Equiv.prodComm I I) (Equiv.prodComm I I))) p) =
      entries (adjacentKraus (unitaryHostKraus (T.submatrix (Equiv.prodComm I I) (Equiv.prodComm I I))) p)) :
    ∃ c : Fin D.blockCount → Fin D.blockCount → ℂ,
      T = ∑ a, ∑ b, c a b • (D.codeAtom a ⊗ₖ D.codeAtom b) := by
  let K := adjacentKraus (unitaryHostKraus T)
  let L := adjacentKraus (unitaryHostKraus (T.submatrix (Equiv.prodComm I I) (Equiv.prodComm I I)))
  let W (a : Fin D.blockCount) : Matrix I I ℂ :=
    Matrix.of fun i j => (D.size a : ℂ)⁻¹ * (D.codeAtom a * K (i,j)).trace
  have trace (a : Fin D.blockCount) : (D.codeAtom a).trace = (D.size a : ℂ) := by
    rw [D.codeAtom_trace,one,mul_one]
  have expand : T = ∑ a, D.codeAtom a ⊗ₖ W a := by
    ext ⟨i,p⟩ ⟨j,q⟩
    obtain ⟨c,h⟩ := D.coefficients_of_code_fixed one (K (p,q)) (left (p,q))
    have read (a : Fin D.blockCount) : W a p q = c a := by
      have mass : (D.size a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.size_pos a).ne'
      change (D.size a : ℂ)⁻¹ * (D.codeAtom a * K (p,q)).trace = c a
      rw [h,Matrix.mul_sum,Matrix.trace_sum]
      simp only [Matrix.mul_smul,D.codeAtom_mul,smul_ite,smul_zero,apply_ite Matrix.trace,Matrix.trace_smul,
        Matrix.trace_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,trace,smul_eq_mul]
      rw [mul_left_comm,inv_mul_cancel₀ mass,mul_one]
    have value := congrArg (fun M : Matrix I I ℂ => M i j) h
    simpa only [K,unitaryHostKraus_adjacent,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.kronecker_apply,read,mul_comm] using value
  have expansion (a : Fin D.blockCount) :
      W a = (D.size a : ℂ)⁻¹ • ∑ p : I × I, D.codeAtom a p.1 p.2 • L (p.2,p.1) := by
    ext i j
    simp only [W,Matrix.of_apply,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Fintype.sum_prod_type]
    rfl
  have keep (a : Fin D.blockCount) : D.commutantChannel *ᵥ entries (W a) = entries (W a) := by
    have vector : entries (W a) = (D.size a : ℂ)⁻¹ •
        ∑ p : I × I, D.codeAtom a p.1 p.2 • entries (L (p.2,p.1)) := by
      rw [expansion]
      funext p
      simp only [entries,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Pi.smul_apply,Finset.sum_apply]
    rw [vector,Matrix.mulVec_smul,Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul,right,L]
  choose c reads using fun a => D.coefficients_of_code_fixed one (W a) (keep a)
  refine ⟨c,expand.trans (Finset.sum_congr rfl ?_)⟩
  intro a _
  rw [reads a]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

namespace NativeNeutralProbeFamily

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] (F : NativeNeutralProbeFamily R V)

local notation "emb" => P.field.complexEmbedding

/-- Both coefficient tests put the original squared exchange
in the tensor product of the two copies of its common code. -/
theorem selfMonodromy_atomExpansion (i : Z)
    {G : Matrix (V i × V i) (V i × V i) ℂ} (S : SplitExpectationModel (V i) G)
    (one : ∀ a, S.multiplicity a = 1)
    (common : ∀ U, SupportedAnchoredExpectation (I := V i) R (neutralChannelWord (F.shore i)) 0
      (orderedProductChart (F.chart i) (F.chart i)) U → U * G = G)
    (real : ∀ x a, star (F.chart i x a) = F.chart i x a)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord (F.shore i)) (neutralChannelWord (F.shore i)))).Finite) :
    let A := (F.exchange i i).exchange
    ∃ c : Fin S.blockCount → Fin S.blockCount → ℂ,
      A * A = ∑ a, ∑ b, c a b • (S.codeAtom a ⊗ₖ S.codeAtom b) := by
  intro A
  let T := A * A
  let swap := Equiv.prodComm (V i) (V i)
  obtain ⟨front,back⟩ := F.selfMonodromy_expectations i real M conj keep edge left right finite
  apply exists_fineMonodromy_atomExpansion S T one
  · exact SupportedAnchoredExpectation.kraus_mem_commonCode S common (unitaryHostKraus T)
      Fintype.card_pos front
  · exact SupportedAnchoredExpectation.kraus_mem_commonCode S common
      (unitaryHostKraus (T.submatrix swap swap)) Fintype.card_pos back

end NativeNeutralProbeFamily
end SymPlGH.TwoSorted
