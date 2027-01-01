module

public import SymPlGH.Paper.Section15CentreWireHostPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The summand columns of the centre wire on the native host

At the centre wire `W` of a component `c` of the fine opening, the summand column of a copy is `Ψ = 1 ⊗ φ` of its
wire column (`CentreTowerData.summand_eq_Ψ`), `φ` the multiplicative embedding of the centre into the host. The
embedding lands in the centre of the vacuum of the host, which the vacuum projection and the loop projection of the
whole host fix, and the native passage of a fine strand through the host carries the passage of the strand through
the centre along it. Hence:

* `FineCut.hvac_native`: **the summand columns lie in the vacuum of the host**, `(1 ⊗ P₀) s_i = s_i`;
* `FineCut.hloop_native`: **the summand columns are fixed by the loop projection of the whole host**;
* `FineCut.hnat_native`: **the summand columns are passed unchanged by each fine strand** through the stage and the
  host (15.summandpass).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace CentreTowerData

variable {D : CentreTowerData}

theorem mark_eq_Ψt {n : ℕ} (A : CentreStage D n) : A.mark = D.Ψt (A.X × D.N) * A.newWire := by
  ext ⟨⟨x, a⟩, h⟩ u
  rw [one_kron_mul_apply]
  simp only [CentreStage.mark, CentreStage.newWire, CentreTowerData.hostCup, Matrix.of_apply]
  rw [one_kron_mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lift_Ψt {n : ℕ} (A : CentreStage D n) (w : Matrix (A.X × D.N) Unit ℂ) :
    (A.E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.Ψt A.X * w) =
      D.Ψt (A.X × D.N) * ((A.E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * w) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- **The summand column of a copy is `Ψ = 1 ⊗ φ` of its wire column.** -/
theorem summand_eq_Ψ : ∀ (n : ℕ) (i : Fin n), (D.stage n).summand i = D.Ψ n * D.wireCol n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      have h1 : (D.stage (n + 1)).summand (Fin.last n) = (D.stage n).mark := (D.stage n).succ_summand_last
      have h2 : D.wireCol (n + 1) (Fin.last n) = (D.stage n).newWire := (D.stage n).succ_wire_last
      rw [h1, h2]
      exact mark_eq_Ψt (D.stage n)
    | cast i =>
      have h1 : (D.stage (n + 1)).summand i.castSucc =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.stage n).summand i :=
        (D.stage n).succ_summand_castSucc i
      have h2 : D.wireCol (n + 1) i.castSucc =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).wire i := (D.stage n).succ_wire_castSucc i
      rw [h1, h2, summand_eq_Ψ n i]
      exact lift_Ψt (D.stage n) ((D.stage n).wire i)

/-- **A host map fixing the embedding fixes every summand column.** -/
theorem summand_fixed {M : Matrix D.H D.H ℂ} (hM : M * D.emb = D.emb) (n : ℕ) (i : Fin n) :
    ((1 : Matrix (D.stage n).X (D.stage n).X ℂ) ⊗ₖ M) * (D.stage n).summand i = (D.stage n).summand i := by
  rw [summand_eq_Ψ, ← Matrix.mul_assoc]
  congr 1
  show ((1 : Matrix (D.stage n).X (D.stage n).X ℂ) ⊗ₖ M) * ((1 : Matrix (D.stage n).X (D.stage n).X ℂ) ⊗ₖ D.emb) =
    (1 : Matrix (D.stage n).X (D.stage n).X ℂ) ⊗ₖ D.emb
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hM]

/-- **The summand column of a copy is passed unchanged by a letter** through the stage and a passage `C` of the
letter through the host that carries the passage of the letter through the algebra along the embedding. -/
theorem summand_letterPass (a : D.L)
    {C : Matrix ((D.ℓ₀ a).Y × D.H) (D.H × (D.ℓ₀ a).Y) ℂ}
    (hC : MatrixPassNatural (D.pass a).cN C D.emb) (n : ℕ) (i : Fin n) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage ((D.stage n).c a) C) ((D.stage n).summand i) := by
  rw [summand_eq_Ψ n i]
  exact ((MatrixPassNatural.one ((D.stage n).c a)).kronecker hC).mul (wire_letterPass n i a)

end CentreTowerData

namespace FineCut

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- The loop projection of the whole host as a matrix on the native host. -/
abbrev loopMat : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    (FineProbeLabel S T true × FineProbeLabel S T false) ℂ := PassedCarrier.mat c.cLoop

/-- The native passage of a fine strand through the host, as a matrix. -/
abbrev strandHostMat (p : Bool) : Matrix ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p)
    (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ :=
  PassedCarrier.mat (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)

/-- The summand column of a copy at the centre wire, on the native host. -/
abbrev summandNat (i : Fin (FineCut.centreWire c).z) :
    Matrix ((FineCut.centreWire c).centreRef.X × (FineProbeLabel S T true × FineProbeLabel S T false)) Unit ℂ :=
  (FineCut.centreWire c).summandCol i

theorem natE_centreHostEmb : FineCut.natE c * FineCut.centreHostEmb c = FineCut.centreHostEmb c := by
  rw [FineCut.centreHostEmb, Matrix.mul_smul, natE_zEmb]

/-- The centre projection of the vacuum is the loop projection of the whole host on the vacuum, natively. -/
theorem natZ_eq_loop : FineCut.natZ c = loopMat c * FineCut.natE c := by
  have h := c.vacuum.sepMorW_eq_vac_loopProjH
  have hh := Opens.eq c.r_pos (FineCut.opens_Z c) (c.opens_vacE.comp c.opens_loop) h
  exact congrArg PassedCarrier.mat hh

theorem loop_centreHostEmb : loopMat c * FineCut.centreHostEmb c = FineCut.centreHostEmb c := by
  rw [← natE_centreHostEmb c, ← Matrix.mul_assoc, ← natZ_eq_loop, FineCut.centreHostEmb, Matrix.mul_smul,
    Matrix.mul_smul, natZ_zEmb, natE_zEmb]

/-- **The summand columns lie in the vacuum of the host**: `(1 ⊗ P₀) s_i = s_i`. -/
theorem hvac_native (i : Fin (FineCut.centreWire c).z) :
    ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ
        FineCut.natE c) * summandNat c i = summandNat c i :=
  CentreTowerData.summand_fixed (D := (FineCut.centreWire c).towerData) (natE_centreHostEmb c) _ i

/-- **The summand columns are fixed by the loop projection of the whole host.** -/
theorem hloop_native (i : Fin (FineCut.centreWire c).z) :
    ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ
        loopMat c) * summandNat c i = summandNat c i :=
  CentreTowerData.summand_fixed (D := (FineCut.centreWire c).towerData) (loop_centreHostEmb c) _ i

/-- **The native passage of a host through a strand carries the passage of the strand through the centre along the
embedding of the centre.** -/
theorem strandHost_centreHostEmb (p : Bool) :
    MatrixPassNatural (FineCut.zStrand c p) (strandHostMat c p)ᴴ
      (FineCut.centreHostEmb c) := by
  have hz : ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ FineCut.natZ c) *
      (strandHostMat c p)ᴴ =
      (strandHostMat c p)ᴴ *
        (FineCut.natZ c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := by
    have h := congrArg conjTranspose (congrArg PassedCarrier.mat (FineCut.cPass_natZ c p))
    change (strandHostMat c p *
        ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ FineCut.natZ c))ᴴ =
      ((FineCut.natZ c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        strandHostMat c p)ᴴ at h
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      FineCut.natZ_herm] at h
    exact h
  have hs : FineCut.zStrand c p =
      ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) *
        (strandHostMat c p)ᴴ *
          (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := rfl
  unfold MatrixPassNatural
  rw [hs, FineCut.centreHostEmb, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, FineCut.zEmb_proj c, hz,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, natZ_zEmb]

/-- **15.summandpass for a fine strand**: the summand columns are passed unchanged by the strand `p` through the
centre-refined reference and the host. -/
theorem hnat_native (i : Fin (FineCut.centreWire c).z) (p : Bool) :
    MatrixPassNatural unitCarrierPassage
      (successiveCablePassage ((FineCut.centreWire c).centreRef.c (some p))
        (strandHostMat c p)ᴴ)
      ((FineCut.centreWire c).summandCol i) :=
  CentreTowerData.summand_letterPass (D := (FineCut.centreWire c).towerData) (some p)
    (strandHost_centreHostEmb c p) _ i

end FineCut

end SymPlGH.Paper.Section15
