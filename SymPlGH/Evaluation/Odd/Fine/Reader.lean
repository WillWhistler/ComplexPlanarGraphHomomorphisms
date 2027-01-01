module

public import SymPlGH.Evaluation.Odd.Fine.CodeFamily
public import SymPlGH.Evaluation.Frames.CarrierCoupons
public import SymPlGH.Core.Code.CodeProjectionReaderVacuum

/-!
# The reader of a fine code is natural for the code passages (Section 15)

Lemma 15.16 (the restrictions gamma_Y : K (x) Y -> Y (x) K of the code passages are
unitary and natural for the code product, unit, adjoint and cup, and the opened readers
Pi_k := F(rho)(delta_k (x) I), with rho the whole code reader, rho(e_a (x) v) = P_a v, are
covariant at the same position by naturality of rho), and Lemma 13.19 (a reader is a natural
dagger action of a code).

The reader `ρ(e_x ⊗ v) = P_x v` of the maximal code of a fine strand `p` is natural for the passage
of every fine code `t`: `γ_t (1 ⊗ ρ) = (ρ ⊗ 1) (σ_(t,p) then γ_t)` (`pass_reader`). The
naturality of the reader for the passage of the code and the strand `p` through the strand `t`
(`fineMixedCode_natural`) is inverted, cabled over the pair of `t` and compressed to the atoms of `t`.
So the atoms of the maximal code of `p` form a `Reader` of the fine code family on the strand `p`
(`FineCodeData.strandReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped Classical Matrix Kronecker

section Kron

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α]
  [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Matrices acting on different Kronecker factors commute: `M ⊗ 1` and `1 ⊗ N` may be applied in
    either order. -/
theorem kron_one_one_kron_comm (M : Matrix α β ℂ) (N : Matrix γ δ ℂ) :
    (M ⊗ₖ (1 : Matrix γ γ ℂ)) * ((1 : Matrix β β ℂ) ⊗ₖ N) =
      ((1 : Matrix α α ℂ) ⊗ₖ N) * (M ⊗ₖ (1 : Matrix δ δ ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

end Kron

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

section Blocks

variable {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V]
  [DecidableEq V]

/-- **Naturality of a reader in blocks**: if a passage `P` of `U` through `Y` is natural for the
action `ρ(y, (x, y')) = κ R_x(y, y')` of a code with points `V`, with `U` crossing the code by `C`,
then `P_(a c) R_x = ∑ C((x', b), (c, x)) R_(x') P_(a b)`. -/
theorem reader_blocks (P : Matrix (Y × U) (U × Y) ℂ) (C : Matrix (V × U) (U × V) ℂ)
    (R : V → Matrix Y Y ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (h : P * ((1 : Matrix U U ℂ) ⊗ₖ (Matrix.of fun y (xy : V × Y) => κ * R xy.1 y xy.2)) =
      ((Matrix.of fun y (xy : V × Y) => κ * R xy.1 y xy.2) ⊗ₖ (1 : Matrix U U ℂ)) *
        successiveCarrierPassage C P) (a c : U) (x : V) :
    passageBlock P a c * R x = ∑ b, ∑ x', passageBlock C b c x' x • (R x' * passageBlock P a b) := by
  ext y y'
  have e := congrFun (congrFun h (y, a)) (c, (x, y'))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock]
  apply mul_left_cancel₀ hκ
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at e
  have lhs : κ * ∑ j, P (y, a) (c, j) * R x j y' = ∑ j, P (y, a) (c, j) * (κ * R x j y') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have rhs : κ * ∑ c₁, ∑ c₂, C (c₂, c₁) (c, x) * ∑ j, R c₂ y j * P (j, a) (c₁, y') =
      ∑ x₁, ∑ x₂, κ * R x₁ y x₂ * ∑ h, C (x₁, h) (c, x) * P (x₂, a) (h, y') := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun h _ => ?_
    ring
  rw [lhs, rhs]
  exact e

end Blocks

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The reader of the maximal code of the strand `p`, `ρ(e_x ⊗ v) = P_x v / √size`. -/
abbrev reader (p : Bool) : Matrix (FineProbeLabel S T p) (Fin (d.s p) × FineProbeLabel S T p) ℂ :=
  projectionCodeReader (d.B p)

set_option maxHeartbeats 1000000 in
/-- The strand `t` passes the reader of `p` (inverted form of `fineMixedCode_natural`). -/
theorem strand_reader (t p : Bool) :
    d.exch t p * ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ d.reader p) =
      (d.reader p ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) *
        successiveCarrierPassage (d.strandPass t p) (d.exch t p) := by
  have := d.nonempty
  obtain ⟨_, _, _, reader, _⟩ := d.F.fineMixedCode_natural t p (d.D p) (d.root p) (d.one p)
    (fun a => d.sizes p a (d.root p)) (d.code p) X.mirror X.conj X.keep X.edge X.left X.right
    (d.finite_word p)
  set Xe := d.exch t p
  set S₀ := successiveCablePassage (d.pass p t) Xeᴴ
  have reader' : Xeᴴ * (d.reader p ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ d.reader p) * S₀ := reader
  have xIso : Xe * Xeᴴ = 1 := (d.F.exchange t p).coiso
  have sUnit := successiveCablePassage_unitary (d.pass p t) Xeᴴ (d.pass_unitary p t).1
    (d.pass_unitary p t).2 (by rw [Matrix.conjTranspose_conjTranspose]; exact xIso)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (d.F.exchange t p).iso)
  have sAdj : S₀ᴴ = successiveCarrierPassage (d.strandPass t p) Xe := by
    simp only [S₀, successiveCarrierPassage, pass]
  rw [← sAdj]
  have h1 : (d.reader p ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) =
      Xe * ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ d.reader p) * S₀ := by
    rw [Matrix.mul_assoc, ← reader', ← Matrix.mul_assoc, xIso, Matrix.one_mul]
  rw [h1, Matrix.mul_assoc _ S₀, sUnit.2, Matrix.mul_one]

/-- The cable of the strand `t` through the code of `p`, compressed to the atoms of `t`, is the
crossing of the two codes. -/
theorem strandPass_cable (t p : Bool) :
    successiveCablePassage (d.strandPass t p) (d.strandPass t p) *
        (d.B t ⊗ₖ (1 : Matrix (Fin (d.s p)) (Fin (d.s p)) ℂ)) =
      ((1 : Matrix (Fin (d.s p)) (Fin (d.s p)) ℂ) ⊗ₖ d.B t) * d.cross t p := by
  -- the strand passage slides along the chart of the code of `p`
  have vUnit := successiveCarrierPassage_unitary (d.exch t p) (d.exch t p) (d.F.exchange t p).iso
    (d.F.exchange t p).coiso (d.F.exchange t p).iso (d.F.exchange t p).coiso
  have r := restrictBetweenCurrentCharts_of_projection (d.B p) (d.B p) (d.B_isometry p) (d.B_isometry p)
    _ vUnit.1 (by rw [d.B_projection]; have := d.strand_transport t p; rwa [d.B_projection] at this)
  have slide : successiveCarrierPassage (d.exch t p) (d.exch t p) *
      ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ d.B p) =
      (d.B p ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) * d.strandPass t p := by
    rw [strandPass, mixedProbePassage_eq_carrierPassage]
    exact r.1
  have cabled := successiveCablePassage_carrierNaturality _ _ _ _ (d.B p) slide slide
  rw [← pairedCable_eq] at cabled
  have natural : pairedCable (d.exch t p) * (d.B t ⊗ₖ (1 : Matrix (FineProbeLabel S T p × FineProbeLabel S T p)
      (FineProbeLabel S T p × FineProbeLabel S T p) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T p × FineProbeLabel S T p)
        (FineProbeLabel S T p × FineProbeLabel S T p) ℂ) ⊗ₖ d.B t) *
        successiveCarrierPassage (d.pass t p) (d.pass t p) :=
    (d.pass_forward t p).successiveCarrier (d.pass_forward t p)
  let L := d.B p ⊗ₖ (1 : Matrix (FineProbeLabel S T t × FineProbeLabel S T t)
    (FineProbeLabel S T t × FineProbeLabel S T t) ℂ)
  have lIso : Lᴴ * L = 1 := by
    simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, d.B_isometry, Matrix.one_kronecker_one]
  have key : L * (successiveCablePassage (d.strandPass t p) (d.strandPass t p) *
      (d.B t ⊗ₖ (1 : Matrix (Fin (d.s p)) (Fin (d.s p)) ℂ))) =
      L * (((1 : Matrix (Fin (d.s p)) (Fin (d.s p)) ℂ) ⊗ₖ d.B t) * d.cross t p) := by
    calc
      _ = pairedCable (d.exch t p) * ((1 : Matrix (FineProbeLabel S T t × FineProbeLabel S T t)
            (FineProbeLabel S T t × FineProbeLabel S T t) ℂ) ⊗ₖ d.B p) *
            (d.B t ⊗ₖ (1 : Matrix (Fin (d.s p)) (Fin (d.s p)) ℂ)) := by
        rw [← Matrix.mul_assoc, ← cabled]
      _ = pairedCable (d.exch t p) * (d.B t ⊗ₖ (1 : Matrix (FineProbeLabel S T p × FineProbeLabel S T p)
            (FineProbeLabel S T p × FineProbeLabel S T p) ℂ)) *
            ((1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ) ⊗ₖ d.B p) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, kron_one_one_kron_comm]
      _ = ((1 : Matrix (FineProbeLabel S T p × FineProbeLabel S T p)
            (FineProbeLabel S T p × FineProbeLabel S T p) ℂ) ⊗ₖ d.B t) *
            (successiveCarrierPassage (d.pass t p) (d.pass t p) *
              ((1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ) ⊗ₖ d.B p)) := by
        rw [natural, Matrix.mul_assoc]
      _ = _ := by
        rw [d.pass_pair_slide t p, ← Matrix.mul_assoc, ← kron_one_one_kron_comm, Matrix.mul_assoc]
  have cut := congrArg (Lᴴ * ·) key
  simpa only [← Matrix.mul_assoc Lᴴ L, lIso, Matrix.one_mul] using cut

set_option maxHeartbeats 1000000 in
/-- **The reader of the code of `p` is natural for the passage of every fine code `t`**:
`γ_t (1 ⊗ ρ) = (ρ ⊗ 1) (σ_(t,p) then γ_t)`. -/
theorem pass_reader (t p : Bool) :
    d.pass t p * ((1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ) ⊗ₖ d.reader p) =
      (d.reader p ⊗ₖ (1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ)) *
        successiveCarrierPassage (d.cross t p) (d.pass t p) := by
  have one := d.strand_reader t p
  have cabled := successiveCablePassage_carrierNaturality _ _ _ _ (d.reader p) one one
  rw [← successiveCarrierPassage_successiveCablePassage] at cabled
  have src : MatrixPassNatural (successiveCarrierPassage (d.cross t p) (d.pass t p))
      (successiveCarrierPassage (successiveCablePassage (d.strandPass t p) (d.strandPass t p))
        (successiveCablePassage (d.exch t p) (d.exch t p))) (d.B t) :=
    MatrixPassNatural.successiveCarrier (d.strandPass_cable t p) (d.pass_forward t p)
  unfold MatrixPassNatural at src
  have fwd := d.pass_forward t p
  unfold MatrixPassNatural at fwd
  let L := (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ d.B t
  have lIso : Lᴴ * L = 1 := by
    simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, d.B_isometry, Matrix.one_kronecker_one]
  have key : L * (d.pass t p * ((1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ) ⊗ₖ d.reader p)) =
      L * ((d.reader p ⊗ₖ (1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ)) *
        successiveCarrierPassage (d.cross t p) (d.pass t p)) := by
    calc
      _ = successiveCablePassage (d.exch t p) (d.exch t p) *
            (d.B t ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
            ((1 : Matrix (Fin (d.s t)) (Fin (d.s t)) ℂ) ⊗ₖ d.reader p) := by
        rw [← Matrix.mul_assoc, fwd]
      _ = successiveCablePassage (d.exch t p) (d.exch t p) *
            ((1 : Matrix (FineProbeLabel S T t × FineProbeLabel S T t)
              (FineProbeLabel S T t × FineProbeLabel S T t) ℂ) ⊗ₖ d.reader p) *
            (d.B t ⊗ₖ (1 : Matrix (Fin (d.s p) × FineProbeLabel S T p) (Fin (d.s p) × FineProbeLabel S T p) ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, kron_one_one_kron_comm]
      _ = (d.reader p ⊗ₖ (1 : Matrix (FineProbeLabel S T t × FineProbeLabel S T t)
              (FineProbeLabel S T t × FineProbeLabel S T t) ℂ)) *
            (successiveCarrierPassage (successiveCablePassage (d.strandPass t p) (d.strandPass t p))
              (successiveCablePassage (d.exch t p) (d.exch t p)) *
            (d.B t ⊗ₖ (1 : Matrix (Fin (d.s p) × FineProbeLabel S T p) (Fin (d.s p) × FineProbeLabel S T p) ℂ))) := by
        rw [cabled, Matrix.mul_assoc]
      _ = _ := by
        rw [src, ← Matrix.mul_assoc, kron_one_one_kron_comm, Matrix.mul_assoc]
  have cut := congrArg (Lᴴ * ·) key
  simpa only [← Matrix.mul_assoc Lᴴ L, lIso, Matrix.one_mul] using cut


/-- The reader of a fine code at `(v, (x, w))` is the inverse root atom column length times the
    entry of the code atom `x` at `(v, w)`. -/
theorem reader_eq (p : Bool) : d.reader p = Matrix.of fun v (xw : Fin (d.s p) × FineProbeLabel S T p) =>
    ((d.D p).atomColumnLength (d.root p))⁻¹ * (d.D p).codeAtom xw.1 v xw.2 := by
  ext v ⟨x, w⟩
  simp only [reader, projectionCodeReader, B, SplitExpectationModel.uniformAtomChart, Matrix.smul_apply,
    smul_eq_mul, SplitExpectationModel.atomColumnMatrix, Matrix.of_apply]

/-- **The atoms of the maximal code of a fine strand are a reader of the fine code family on that
strand** (Lemma 15.16). -/
def strandReader (p : Bool) : d.codeFamily.Reader (d.strandCarrier p) p where
  proj x := (d.D p).codeAtom x
  herm x := (d.D p).codeAtom_hermitian x
  orth x x' := (d.D p).codeAtom_mul x x'
  sum := (d.D p).codeAtom_sum
  natural t a c x := by
    have h := d.pass_reader t p
    rw [reader_eq] at h
    exact reader_blocks (d.pass t p) (d.cross t p) (fun x => (d.D p).codeAtom x) _
      (inv_ne_zero ((d.D p).atomColumnLength_ne_zero (d.root p))) h a c x

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
