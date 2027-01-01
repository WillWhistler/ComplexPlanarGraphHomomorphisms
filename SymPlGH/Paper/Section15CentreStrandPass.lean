module

public import SymPlGH.Evaluation.Odd.Fine.CentreRealization

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the centre through a carrier of the fine codes, with any self-crossing of the centre

The centre of the grade-zero algebra is a code `G` on one sort whose labels lie in a carrier `Y₀` of the fine
codes through an isometry `emb`. The passages of the fine codes through `G` are the restrictions of their
passages through `Y₀`, which keep the range of `emb`. The self-crossing of `G` need not be the literal exchange.

A carrier `Xc` of the fine codes with a passage `c` of `Y₀` through it (`CentreStrandData`) gives a passage of
`G` through `Xc`, the compression `passCompress emb c`. It is a carrier of `G` (`CentreStrandData.gcarrier`)
when `c` is unitary, keeps the range of `emb`, and on the labels of `G` is a magic array braided with the
self-crossing of `G`. The braid follows from a passage of `Xc` through any space `Y₂` of pairs of labels
that is natural for a self-passage of `Y₂` compressing to the self-crossing (`braid_of_pairs`): this covers the
balanced square of the host. It is braided with the passages of the fine codes through `G` when `c` is
braided with the passages of the fine codes through `Y₀` and `Xc` (`CentreStrandData.braid_on`, `CentreStrandData.braid_no`). Then `Xc` is a
carrier of the family of the fine codes and the centre (`CentreStrandData.carrier`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

section Pairs

variable {Xc I Y₂ : Type} [Fintype Xc] [DecidableEq Xc] [Fintype I] [DecidableEq I] [Fintype Y₂] [DecidableEq Y₂]

/-- **A self-crossing read on a space of pairs braids with a passage.** Let `g` be a passage of labels `I`
through `Xc`, and `c₂` a passage of a space `Y₂` through `Xc` that restricts on an isometry `E₂` of the pairs
`I × I` into `Y₂` to the cable of `g` with itself. If `c₂` is natural for a matrix `s₂` on `Y₂` that `E₂`
carries to the crossing `C` of the pairs, then `C` followed by two copies of `g` is the half-braid. -/
theorem braid_of_pairs (g : Matrix (Xc × I) (I × Xc) ℂ) (C : Matrix (I × I) (I × I) ℂ) (E₂ : Matrix Y₂ (I × I) ℂ)
    (iso : E₂ᴴ * E₂ = 1) (c₂ : Matrix (Xc × Y₂) (Y₂ × Xc) ℂ) (s₂ : Matrix Y₂ Y₂ ℂ)
    (hslide : MatrixPassNatural (successiveCablePassage g g) c₂ E₂) (hnat : MatrixPassNatural c₂ c₂ s₂)
    (hs : s₂ * E₂ = E₂ * C) : ProbeHalfBraid C g g := by
  rw [probeHalfBraid_iff_cableNatural]
  unfold MatrixPassNatural at hslide hnat ⊢
  have key : ((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂) * (successiveCablePassage g g * (C ⊗ₖ (1 : Matrix Xc Xc ℂ))) =
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂) * (((1 : Matrix Xc Xc ℂ) ⊗ₖ C) * successiveCablePassage g g) := by
    calc ((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂) * (successiveCablePassage g g * (C ⊗ₖ (1 : Matrix Xc Xc ℂ)))
        = c₂ * (E₂ ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (C ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
          rw [hslide, Matrix.mul_assoc]
      _ = c₂ * (s₂ ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (E₂ ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hs, Matrix.mul_one]
      _ = ((1 : Matrix Xc Xc ℂ) ⊗ₖ s₂) * (c₂ * (E₂ ⊗ₖ (1 : Matrix Xc Xc ℂ))) := by
          rw [hnat, Matrix.mul_assoc]
      _ = ((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂) * (((1 : Matrix Xc Xc ℂ) ⊗ₖ C) * successiveCablePassage g g) := by
          rw [hslide, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hs,
            Matrix.mul_one]
  have hl : ((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂)ᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, iso, one_kronecker_one]
  have := congrArg (((1 : Matrix Xc Xc ℂ) ⊗ₖ E₂)ᴴ * ·) key
  simp only [← Matrix.mul_assoc, hl, Matrix.one_mul] at this
  exact this

end Pairs

/-- **The labels of a centre code in a carrier of the fine codes**: an isometry `emb` from the labels of a
code `G` on one sort into a carrier `Y₀` of the fine codes, kept by the passages of the fine codes; the
passages of the fine codes through `G` are the restrictions of their passages through `Y₀`. -/
structure CentreLabels (d : FineCodeData X CR CL) (G : CodeFamily Unit)
    (M : CodeFamily.MixedCrossing d.codeFamily G) where
  Y₀ : Type
  [fin₀ : Fintype Y₀]
  [dec₀ : DecidableEq Y₀]
  car : d.codeFamily.Carrier Y₀
  emb : Matrix Y₀ (G.X ()) ℂ
  emb_iso : embᴴ * emb = 1
  keep_car : ∀ s, car.pass s * ((1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ) ⊗ₖ (emb * embᴴ)) =
    ((emb * embᴴ) ⊗ₖ (1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ)) * car.pass s
  mix_eq : ∀ s u, M.mix s u = restrictProbePassage emb (car.pass s)

namespace CentreLabels

variable {G : CodeFamily Unit} {M : CodeFamily.MixedCrossing d.codeFamily G} (Z : CentreLabels d G M)

attribute [instance] CentreLabels.fin₀ CentreLabels.dec₀

theorem mix_block (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock (Z.car.pass s) a b * Z.emb = Z.emb * passageBlock (restrictProbePassage Z.emb (Z.car.pass s)) a b :=
  restrictProbePassage_block_slide_of_projection (Z.car.pass s) Z.emb Z.emb_iso (Z.keep_car s) a b

/-- The passage of a fine code through `Y₀` slides past `emb` to its passage through the centre. -/
theorem car_slide (s : Bool) (u : Unit) :
    Z.car.pass s * ((1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ) ⊗ₖ Z.emb) =
      (Z.emb ⊗ₖ (1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ)) * M.mix s u := by
  rw [Z.mix_eq]
  exact restrictProbePassage_slide Z.emb (Z.car.pass s) (Z.mix_block s)

theorem mix_unitary (s : Bool) (u : Unit) : (M.mix s u)ᴴ * M.mix s u = 1 ∧ M.mix s u * (M.mix s u)ᴴ = 1 :=
  M.unitary s u

end CentreLabels

/-- **A passage of the carrier of the centre labels through a carrier `Xc` of the fine codes**: unitary,
keeping the range of the labels, braided with the passages of the fine codes through `Y₀` and through `Xc`;
on the labels braided with the self-crossing of the centre and a magic array (the copy of the centre carried through `Xc`); with
the carrier column law and carrier row sums (the copy and the unit of `Xc` carried through `Y₀`). -/
structure CentreStrandData {G : CodeFamily Unit} {M : CodeFamily.MixedCrossing d.codeFamily G}
    (Z : CentreLabels d G M) (Xc : Type) [Fintype Xc] [DecidableEq Xc] (Pq : d.codeFamily.Carrier Xc) where
  c : Matrix (Xc × Z.Y₀) (Z.Y₀ × Xc) ℂ
  iso : cᴴ * c = 1
  coiso : c * cᴴ = 1
  keep : MatrixPassNatural c c (Z.emb * Z.embᴴ)
  braid_code : ∀ s, ProbeHalfBraid (Z.car.pass s) (Pq.pass s) c
  braid_self : ProbeHalfBraid (G.cross () ()) (passCompress Z.emb c) (passCompress Z.emb c)
  magic : CarrierMagic c
  rowUnit : CarrierRowUnit c
  magic_pts : CheckerboardBlockProjections (passCompress Z.emb c)

namespace CentreStrandData

variable {G : CodeFamily Unit} {M : CodeFamily.MixedCrossing d.codeFamily G} {Z : CentreLabels d G M}
  {Xc : Type} [Fintype Xc] [DecidableEq Xc] {Pq : d.codeFamily.Carrier Xc} (Pc : CentreStrandData Z Xc Pq)

/-- **The passage of the centre through the carrier**: the passage of `Y₀` on the labels. -/
abbrev gpass : Matrix (Xc × G.X ()) (G.X () × Xc) ℂ := passCompress Z.emb Pc.c

theorem gpass_unitary : Pc.gpassᴴ * Pc.gpass = 1 ∧ Pc.gpass * Pc.gpassᴴ = 1 :=
  passCompress_unitary Z.emb_iso Pc.keep Pc.iso Pc.coiso

theorem gpass_slide : MatrixPassNatural Pc.gpass Pc.c Z.emb :=
  passCompress_slide Z.emb Z.emb_iso Pc.c Pc.keep

/-- **The passage of the centre is a carrier of the centre code.** -/
def gcarrier : G.Carrier Xc where
  pass _ := Pc.gpass
  unitary _ := Pc.gpass_unitary
  magic _ := Pc.magic_pts
  braid _ _ := Pc.braid_self

theorem gcarrier_pass (u : Unit) : Pc.gcarrier.pass u = Pc.gpass := rfl

/-- A fine code and the centre through the carrier. -/
theorem braid_on (s : Bool) (u : Unit) : ProbeHalfBraid (M.mix s u) (Pq.pass s) (Pc.gcarrier.pass u) :=
  ProbeHalfBraid.compress_probes (Pc.braid_code s) 1 Z.emb (by rw [conjTranspose_one, Matrix.one_mul]) Z.emb_iso
    (MatrixPassNatural.one _) Pc.gpass_slide (Z.car_slide s u)

/-- The centre and a fine code through the carrier. -/
theorem braid_no (s : Bool) (u : Unit) : ProbeHalfBraid (M.mix s u)ᴴ (Pc.gcarrier.pass u) (Pq.pass s) :=
  ProbeHalfBraid.inverse_cross (Pc.braid_on s u) (M.unitary s u).1 (M.unitary s u).2

/-- **The passage of the centre carries the copy of the carrier.** -/
theorem gpass_magic : CarrierMagic Pc.gpass :=
  passCompress_carrierMagic Z.emb Z.emb_iso Pc.c Pc.keep Pc.magic

/-- **The passage of the centre carries the unit of the carrier.** -/
theorem gpass_rowUnit : CarrierRowUnit Pc.gpass :=
  passCompress_rowUnit Z.emb Z.emb_iso Pc.c Pc.rowUnit

/-- **The carrier of the family of the fine codes and the centre.** -/
def carrier : (d.codeFamily.sum G M).Carrier Xc :=
  CodeFamily.Carrier.sum M Pq Pc.gcarrier Pc.braid_on Pc.braid_no

theorem carrier_pass_inl (s : Bool) : Pc.carrier.pass (Sum.inl s) = Pq.pass s := rfl

theorem carrier_pass_inr (u : Unit) : Pc.carrier.pass (Sum.inr u) = Pc.gpass := rfl

end CentreStrandData

end SymPlGH.Paper.Section15
