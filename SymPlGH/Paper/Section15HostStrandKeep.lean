module

public import SymPlGH.Paper.Section15HostAmbient

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages through the word of the host keep the host

At a component `c` of the fine opening the chart of the host in the word `Tup × (D_R × D_L)` has the range
`W Wᴴ ⊗ 1`, `W = ι V` the corner of the reference in the slot tuples (`FineCut.hostChart_range`). The passage of
a carrier `P` of the fine codes through the slot tuples is the inverse of the frame passage of the tuples
through `P`. It commutes with `W Wᴴ` when the component passes `P`:

* the range `ι ιᴴ` of the coordinates of the slot resolution commutes with the frame passage (the regular
  projection is natural for the cable, `SlotResolution.comm`);
* a central projection of the reference that passes a carrier is natural for its compressed passage
  (`natural_of_passesCarrier`, the converse of `passesCarrier_of_natural`), so `V Vᴴ` commutes with the
  compressed passage.

The component passes the two fine strands (`FineCut.pass`) and every code line (`line_passes`). So:

* `FineCut.strand_keep`: the passages of the fine strands through the word keep the host;
* `FineCut.code_keep`: the passages of the fine codes through the word keep the host;
* `FineCut.hostCarrier`: **the host is a carrier of the fine codes**, by the compressions of the passages of
  the word;
* `FineCut.hostStrandPass_exch`: **the cable of the passages of two fine strands through the host is natural
  for the exchange of the two strands.**
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

section Generic

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {m : Matrix X (X × X) ℂ}
  {η : Matrix X Unit ℂ}

/-- **A central element of the reference passing a carrier is natural for its passage**: when the right
action of `z` on the opening is its left action, the passage carries `z ⊗ 1` to `1 ⊗ z`. -/
theorem natural_of_passesCarrier (laws : SpecialDaggerFrobeniusMatrix m η 1) {e : Matrix (Y × X) (X × Y) ℂ}
    (hcoiso : e * eᴴ = 1) {z : Matrix X X ℂ} (hcen : ∀ T ∈ regularAlg m laws, z * T = T * z)
    (h : PassesCarrier m η e z) :
    e * (z ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ z) * e := by
  have hR : frobRight m (z * η) = z :=
    (eq_frobRight_of_comm laws z fun a => hcen _ (frobeniusLeftAction_intertwines _ _ laws.assoc)).symm
  unfold PassesCarrier openedRight at h
  rw [hR] at h
  calc e * (z ⊗ₖ (1 : Matrix Y Y ℂ)) = e * (eᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ z) * e) := by rw [h]
    _ = (e * eᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ z) * e := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcoiso, Matrix.one_mul]

/-- The blocks of a passage natural for a matrix on its carrier commute with it. -/
theorem passageBlock_comm_of_carrierNatural {Z U : Type} [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
    (G : Matrix (Z × U) (U × Z) ℂ) (Q : Matrix Z Z ℂ)
    (h : G * ((1 : Matrix U U ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix U U ℂ)) * G) (a b : U) :
    passageBlock G a b * Q = Q * passageBlock G a b :=
  (matrixCarrierNaturality_iff_block G G Q).mp h a b

/-- The blocks of a successive passage commute with a matrix on the first carrier when those of the first
passage do. -/
theorem passageBlock_successiveCarrier_comm {Z W D : Type} [Fintype Z] [DecidableEq Z] [Fintype W]
    [DecidableEq W] [Fintype D] [DecidableEq D] (A : Matrix (Z × D) (D × Z) ℂ) (B : Matrix (W × D) (D × W) ℂ)
    (Q : Matrix Z Z ℂ) (hA : ∀ a b, passageBlock A a b * Q = Q * passageBlock A a b) (a b : D) :
    passageBlock (successiveCarrierPassage A B) a b * (Q ⊗ₖ (1 : Matrix W W ℂ)) =
      (Q ⊗ₖ (1 : Matrix W W ℂ)) * passageBlock (successiveCarrierPassage A B) a b := by
  rw [passageBlock_successiveCarrierPassage, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, Matrix.mul_one, Matrix.one_mul]

/-- An isometric chart whose range projection commutes with a matrix is kept by it. -/
theorem keep_of_range_comm {Z U : Type} [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
    (J : Matrix Z U ℂ) (iso : Jᴴ * J = 1) (B : Matrix Z Z ℂ) (h : B * (J * Jᴴ) = J * Jᴴ * B) :
    B * J = J * (Jᴴ * B * J) := by
  calc B * J = B * (J * (Jᴴ * J)) := by rw [iso, Matrix.mul_one]
    _ = B * (J * Jᴴ) * J := by simp only [Matrix.mul_assoc]
    _ = J * Jᴴ * B * J := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem kron_one_mul_kron_one {A B C Z : Type} [Fintype B] [Fintype Z] [DecidableEq Z]
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    (M ⊗ₖ (1 : Matrix Z Z ℂ)) * (N ⊗ₖ (1 : Matrix Z Z ℂ)) = (M * N) ⊗ₖ (1 : Matrix Z Z ℂ) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]

theorem one_kron_mul_one_kron {A B C Z : Type} [Fintype B] [Fintype Z] [DecidableEq Z]
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ M) * ((1 : Matrix Z Z ℂ) ⊗ₖ N) = (1 : Matrix Z Z ℂ) ⊗ₖ (M * N) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]

/-- **A passage natural for the range of an isometry and, compressed, for a matrix, is natural for the image
of the matrix.** -/
theorem passNatural_image {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (Fp : Matrix (Y × T) (T × Y) ℂ) (ι : Matrix T K ℂ) (p : Matrix K K ℂ) (iso : ιᴴ * ι = 1)
    (hcomm : Fp * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * Fp)
    (hnat : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (p ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ p) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)))) :
    Fp * ((ι * p * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * p * ιᴴ)) * Fp := by
  have hA : Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    have e1 : ι ⊗ₖ (1 : Matrix Y Y ℂ) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [kron_one_mul_kron_one, Matrix.mul_assoc, iso, Matrix.mul_one]
    calc Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = Fp * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [Matrix.mul_assoc, ← e1]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [hcomm]
      _ = _ := by rw [← one_kron_mul_one_kron]; simp only [Matrix.mul_assoc]
  have hlast : ι * p * ιᴴ * (ι * ιᴴ) = ι * p * ιᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ιᴴ ι ιᴴ, iso, Matrix.one_mul]
  calc Fp * ((ι * p * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))
      = Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((p ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [kron_one_mul_kron_one p ιᴴ, Matrix.mul_assoc Fp, kron_one_mul_kron_one ι, Matrix.mul_assoc ι]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) * ((p ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by rw [hA]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (p ⊗ₖ (1 : Matrix Y Y ℂ))) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * (((1 : Matrix Y Y ℂ) ⊗ₖ p) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * Fp * (ι ⊗ₖ (1 : Matrix Y Y ℂ)))) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [hnat]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * p * ιᴴ)) * (Fp * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← kron_one_mul_kron_one ι ιᴴ, ← one_kron_mul_one_kron (ι * p) ιᴴ, ← one_kron_mul_one_kron ι p]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * p * ιᴴ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * Fp) := by rw [hcomm]
    _ = _ := by rw [← Matrix.mul_assoc, one_kron_mul_one_kron, hlast]

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

namespace FineCut

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The frame passage through a carrier passed by the component commutes with the corner in the slot
tuples.** -/
theorem framePassage_cornerNatural (P : d.codeFamily.Carrier Y)
    (hP : PassesCarrier (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol
      (d.codeFamily.compPass P c.sort c.R.ι) (c.V * c.Vᴴ)) :
    d.codeFamily.framePassage P c.sort * ((FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ)) *
        d.codeFamily.framePassage P c.sort := by
  have hnat := natural_of_passesCarrier c.R.specialDaggerFrobenius (c.R.compPass_unitary' P).2
    (fun T hT => c.hV.central T hT) hP
  have hW : FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ = c.R.ι * (c.V * c.Vᴴ) * c.R.ιᴴ := by
    simp only [cornerTup, conjTranspose_mul, Matrix.mul_assoc]
  rw [hW]
  exact passNatural_image _ c.R.ι (c.V * c.Vᴴ) c.R.iso (c.R.comm (P := P)) hnat

/-- The passage of a carrier passed by the component through the slot tuples commutes with the corner. -/
theorem tupPass_block_comm (P : d.codeFamily.Carrier Y)
    (hP : PassesCarrier (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol
      (d.codeFamily.compPass P c.sort c.R.ι) (c.V * c.Vᴴ)) (a b : Y) :
    passageBlock (d.codeFamily.framePassage P c.sort)ᴴ a b * (FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ) =
      (FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ) * passageBlock (d.codeFamily.framePassage P c.sort)ᴴ a b := by
  refine passageBlock_comm_of_carrierNatural _ _ ?_ a b
  have h := congrArg Matrix.conjTranspose (FineCut.framePassage_cornerNatural c P hP)
  have hs : (FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ)ᴴ = FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [conjTranspose_mul (d.codeFamily.framePassage P c.sort)
      ((FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)),
    conjTranspose_mul ((1 : Matrix Y Y ℂ) ⊗ₖ (FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ))
      (d.codeFamily.framePassage P c.sort),
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, hs] at h
  exact h.symm

/-- **The passages of the fine strands through the word keep the host.** -/
theorem strand_keep (p : Bool) : FineCut.StrandKeep c p := by
  intro a b
  refine keep_of_range_comm _ (FineCut.hostChart_iso c) _ ?_
  rw [FineCut.hostChart_range]
  have h := FineCut.tupPass_block_comm c (d.strandCarrier p) (c.pass p)
  rw [← FineCut.tupStrand_eq] at h
  exact passageBlock_successiveCarrier_comm (FineCut.tupStrand c p) _ _ h a b

/-- **The passages of the fine codes through the word keep the host.** -/
theorem code_keep : FineCut.CodeKeep c := by
  intro s a b
  refine keep_of_range_comm _ (FineCut.hostChart_iso c) _ ?_
  rw [FineCut.hostChart_range]
  have h := FineCut.tupPass_block_comm c (d.codeFamily.lineCarrier s) (line_passes c.R c.full s c.hV c.hp)
  rw [← tupCarrier_pass] at h
  exact passageBlock_successiveCarrier_comm ((tupCarrier d.codeFamily c.sort).pass s) _ _ h a b

/-- **The host of the component is a carrier of the fine codes**: the compressions of the passages of the
fine codes through the word of the host. -/
def hostCarrier : d.codeFamily.Carrier (FineCut.hostι c) :=
  FineCut.hostCarrierOf c (FineCut.code_keep c)

theorem passageBlock_hostCarrier (s : Bool) (a b : Fin (d.s s)) :
    passageBlock ((FineCut.hostCarrier c).pass s) a b =
      (FineCut.hostChart c)ᴴ * passageBlock ((FineCut.ambCarrier c).pass s) a b * FineCut.hostChart c := rfl

/-- **The cable of the passages of two fine strands through the host is natural for the exchange of the two
strands.** -/
theorem hostStrandPass_exch (p' p : Bool) :
    MatrixPassNatural (successiveCablePassage (FineCut.hostStrandPass c p') (FineCut.hostStrandPass c p))
      (successiveCablePassage (FineCut.hostStrandPass c p) (FineCut.hostStrandPass c p')) (d.exch p' p) :=
  FineCut.hostStrandPass_exch_of_keep c p' p (FineCut.strand_keep c p') (FineCut.strand_keep c p)

end FineCut

end SymPlGH.Paper.Section15
