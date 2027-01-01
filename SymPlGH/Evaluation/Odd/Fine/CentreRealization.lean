module

public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Frames.CodeFamilySum
public import SymPlGH.Evaluation.Odd.Fine.CodeFamily
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier
public import SymPlGH.Evaluation.Odd.Fine.FibredPassage
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Core.ProbeHalfBraidReversed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bundled centre code over the fine family from its points in a carrier (Lemma 15.17)

See Lemma 15.17 and Section 13.

The code of the centre is the COPY code on its points `I` with the literal self-passage, realized in a carrier `Y₀` of
the fine codes by the isometry `emb : Y₀ → I` whose columns are the points (`CentreRealization`). Every passage of the
code is the restriction of a passage of `Y₀` to the range of `emb`:

* `CentreRealization.Gz`: the code, the literal family on `I` (`Codes.literalCodeFamily`);
* `CentreRealization.Mz`: the passages of the fine codes through the code, the restrictions of their passages through
  `Y₀`, with the six half-braids (the braids with two copies of the code from the commuting blocks of the passages of
  the points, `probeHalfBraid_literal_of_commute`);
* `CentreRealization.Pass`: a carrier `Xc` of the fine codes with a passage of `Y₀` through it; its compression is a
  passage of the code (`Pass.zcarrier`), with the braids with the self-passage and the fine codes, the carrier column
  law (magic on the side of the carrier) and carrier row sums (`Pass.zpass_magic`, `Pass.zpass_rowUnit`);
* `CentreRealization.Pass.carrier`: the carrier of the family of the fine codes and the centre code;
* `CentreRealization.ofCut`, `Pass.ofCutPassage`: the realization in the coordinates `ι × ι` of a graded matching cut
  `C`, with the normalised block units as the points (`Codes.blockUnitCols`), from passages of `C` through the lines
  of the fine codes and through the carriers (`Codes.CutPassage`): the restrictions to the points are the passages
  of `Z` (`CutPassage.zPass`), magic arrays with commuting blocks.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Kronecker

/-! ### Restrictions of passages to the range of an isometry -/

section Restrict

variable {Y₀ I P : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- **A passage keeping the range of an isometry on its passing line slides past the isometry.** -/
theorem passCompress_slide (J : Matrix Y₀ I ℂ) (iso : Jᴴ * J = 1) (c : Matrix (P × Y₀) (Y₀ × P) ℂ)
    (keep : MatrixPassNatural c c (J * Jᴴ)) : MatrixPassNatural (passCompress J c) c J := by
  unfold MatrixPassNatural at keep ⊢
  unfold passCompress
  have e : (J ⊗ₖ (1 : Matrix P P ℂ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) * (J ⊗ₖ (1 : Matrix P P ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, iso, Matrix.mul_one, Matrix.one_mul]
  calc c * (J ⊗ₖ (1 : Matrix P P ℂ)) = c * ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) * (J ⊗ₖ (1 : Matrix P P ℂ)) := by
        rw [Matrix.mul_assoc, ← e]
    _ = ((1 : Matrix P P ℂ) ⊗ₖ (J * Jᴴ)) * c * (J ⊗ₖ (1 : Matrix P P ℂ)) := by rw [keep]
    _ = ((1 : Matrix P P ℂ) ⊗ₖ J) * (((1 : Matrix P P ℂ) ⊗ₖ Jᴴ) * c * (J ⊗ₖ (1 : Matrix P P ℂ))) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- The restriction of the carrier keeps the range of the isometry on the passing line. -/
theorem restrictProbePassage_keep (J : Matrix Y₀ I ℂ) (R : Matrix (Y₀ × Y₀) (Y₀ × Y₀) ℂ)
    (keep : MatrixPassNatural R R (J * Jᴴ)) : MatrixPassNatural (restrictProbePassage J R) (restrictProbePassage J R)
      (J * Jᴴ) := by
  unfold MatrixPassNatural at keep ⊢
  rw [restrictProbePassage_eq_mul]
  calc (Jᴴ ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ)) * R * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ J) * ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ))
      = (Jᴴ ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ)) * (R * ((J * Jᴴ) ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ))) * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ J) := by
        simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) * ((Jᴴ ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ)) * R * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ J)) := by
        rw [keep]
        simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The adjoint of a compression is the restriction of the carrier of the adjoint. -/
theorem passCompress_adjoint (J : Matrix Y₀ I ℂ) (c : Matrix (P × Y₀) (Y₀ × P) ℂ) :
    (passCompress J c)ᴴ = restrictBetweenCurrentCharts J J cᴴ := by
  unfold passCompress restrictBetweenCurrentCharts
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose]

/-- **The compression of a passage with the carrier column law has it**, when the passage keeps the range. -/
theorem passCompress_carrierMagic (J : Matrix Y₀ I ℂ) (iso : Jᴴ * J = 1) (c : Matrix (P × Y₀) (Y₀ × P) ℂ)
    (keep : MatrixPassNatural c c (J * Jᴴ)) (h : CarrierMagic c) : CarrierMagic (passCompress J c) := by
  apply (columnProduct_adjoint_iff _).mp
  rw [passCompress_adjoint]
  refine columnProduct_restrict J iso _ ((columnProduct_adjoint_iff c).mpr h) ?_
  refine block_comm_of_carried _ _ ?_
  have e := congrArg conjTranspose keep
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose] at e
  exact e.symm

/-- **The compression of a passage with carrier row sums has them.** -/
theorem passCompress_rowUnit (J : Matrix Y₀ I ℂ) (iso : Jᴴ * J = 1) (c : Matrix (P × Y₀) (Y₀ × P) ℂ)
    (h : CarrierRowUnit c) : CarrierRowUnit (passCompress J c) := by
  apply (rowUnit_adjoint_iff _).mp
  rw [passCompress_adjoint]
  exact rowUnit_restrict J iso _ ((rowUnit_adjoint_iff c).mpr h)

end Restrict

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

/-- **The points of the centre code in a carrier of the fine codes** (Lemma 15.17): a carrier `Y₀` of the
fine codes and an isometry `emb : Y₀ → I` onto the span of the points of the code, kept by the passages of the fine
codes; on the points these passages are magic arrays flipping both units (the COPY product and the unit of `Z` are
natural for them), and the blocks of the passages of the points through a fine code commute (the code
has the literal self-passage). -/
structure CentreRealization (d : FineCodeData X CR CL) where
  Y₀ : Type
  [fin₀ : Fintype Y₀]
  [dec₀ : DecidableEq Y₀]
  car : d.codeFamily.Carrier Y₀
  I : Type
  [finI : Fintype I]
  [decI : DecidableEq I]
  emb : Matrix Y₀ I ℂ
  emb_iso : embᴴ * emb = 1
  keep_car : ∀ s, car.pass s * ((1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ) ⊗ₖ
    (emb * embᴴ)) = ((emb * embᴴ) ⊗ₖ (1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ)) *
      car.pass s
  magic_mix : ∀ s, CheckerboardBlockProjections (restrictProbePassage emb (car.pass s))ᴴ
  unitFlip_mix : ∀ s (a b : d.codeFamily.X s), passageBlock (restrictProbePassage emb (car.pass s)) a b *ᵥ
    (fun _ : I => (1 : ℂ)) = if a = b then (fun _ : I => (1 : ℂ)) else 0
  unitFlip_mix_adj : ∀ s (a b : I), passageBlock (restrictProbePassage emb (car.pass s))ᴴ a b *ᵥ
    (fun _ : d.codeFamily.X s => (1 : ℂ)) = if a = b then (fun _ : d.codeFamily.X s => (1 : ℂ)) else 0
  comm_mix : ∀ s (a c b e : I), passageBlock (restrictProbePassage emb (car.pass s))ᴴ a c *
    passageBlock (restrictProbePassage emb (car.pass s))ᴴ b e =
      passageBlock (restrictProbePassage emb (car.pass s))ᴴ b e *
        passageBlock (restrictProbePassage emb (car.pass s))ᴴ a c

namespace CentreRealization

variable {d : FineCodeData X CR CL} (Z : CentreRealization d)

attribute [instance] CentreRealization.fin₀ CentreRealization.dec₀ CentreRealization.finI CentreRealization.decI

/-- **The passage of a fine code through the centre code**: the restriction of its passage through `Y₀`. -/
abbrev mix (s : Bool) : Matrix (Z.I × d.codeFamily.X s) (d.codeFamily.X s × Z.I) ℂ :=
  restrictProbePassage Z.emb (Z.car.pass s)

theorem mix_block (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock (Z.car.pass s) a b * Z.emb = Z.emb * passageBlock (Z.mix s) a b :=
  restrictProbePassage_block_slide_of_projection (Z.car.pass s) Z.emb Z.emb_iso (Z.keep_car s) a b

theorem mix_slide (s : Bool) :
    Z.car.pass s * ((1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ) ⊗ₖ Z.emb) =
      (Z.emb ⊗ₖ (1 : Matrix (d.codeFamily.X s) (d.codeFamily.X s) ℂ)) * Z.mix s :=
  restrictProbePassage_slide Z.emb (Z.car.pass s) (Z.mix_block s)

theorem mix_unitary (s : Bool) : (Z.mix s)ᴴ * Z.mix s = 1 ∧ Z.mix s * (Z.mix s)ᴴ = 1 :=
  restrictProbePassage_unitary_of_projection (Z.car.pass s) Z.emb Z.emb_iso (Z.car.unitary s).1 (Z.keep_car s)

theorem mix_magic (s : Bool) : CheckerboardBlockProjections (Z.mix s) :=
  (Z.car.magic s).restrictProbe Z.emb Z.emb_iso fun a b v =>
    ⟨passageBlock (Z.mix s) a b *ᵥ v, by rw [Matrix.mulVec_mulVec, Z.mix_block, ← Matrix.mulVec_mulVec]⟩

/-- **The centre code** (Lemma 15.17): the COPY code on the points with the literal self-passage
(the new codes have the point flip among themselves). -/
abbrev Gz : Frames.CodeFamily Unit := literalCodeFamily (fun _ : Unit => Z.I)

theorem Gz_X (u : Unit) : Z.Gz.X u = Z.I := rfl

theorem Gz_cross (u v : Unit) : Z.Gz.cross u v = coordinateCodeExchange (D := Z.I) (X := Z.I) := rfl

/-- The fine code and two copies of the centre code: the blocks of the passages of the points through the fine code
commute. -/
theorem braid_onn (s : Bool) :
    ProbeHalfBraid (Z.mix s) (Z.mix s) (coordinateCodeExchange (D := Z.I) (X := Z.I)) := by
  have h := (probeHalfBraid_literal_of_commute (Z.comm_mix s)).adjoint_all
  rwa [conjTranspose_conjTranspose, literal_adjoint] at h

/-- **The passages of the fine codes through the centre code** (Lemma 15.17): the old passages and their inverses. -/
def Mz : Frames.CodeFamily.MixedCrossing d.codeFamily Z.Gz where
  mix s _ := Z.mix s
  unitary s _ := Z.mix_unitary s
  magic s _ := Z.mix_magic s
  magic_adj s _ := Z.magic_mix s
  unitFlip s _ := Z.unitFlip_mix s
  unitFlip_adj s _ := Z.unitFlip_mix_adj s
  braid_oon s t _ := ProbeHalfBraid.restrict (Z.car.braid s t) Z.emb Z.emb_iso (Z.mix_block s) (Z.mix_block t)
  braid_ono s _ u := (ProbeHalfBraid.restrict (Z.car.braid s u) Z.emb Z.emb_iso (Z.mix_block s)
    (Z.mix_block u)).rotate (Z.mix_unitary u).1 (Z.mix_unitary u).2
  braid_noo _ t u := ((ProbeHalfBraid.restrict (Z.car.braid t u) Z.emb Z.emb_iso (Z.mix_block t)
    (Z.mix_block u)).rotate (Z.mix_unitary u).1 (Z.mix_unitary u).2).reversed (Z.mix_unitary t).1
    (Z.mix_unitary t).2
  braid_onn s _ _ := Z.braid_onn s
  braid_non _ t _ := (Z.braid_onn t).reversed (Z.mix_unitary t).1 (Z.mix_unitary t).2
  braid_nno _ _ u := ((Z.braid_onn u).reversed (Z.mix_unitary u).1 (Z.mix_unitary u).2).rotate
    (Z.mix_unitary u).1 (Z.mix_unitary u).2

theorem Mz_mix (s : Bool) (u : Unit) : Z.Mz.mix s u = Z.mix s := rfl

/-- **A carrier of the fine codes with a passage of `Y₀` through it** (Lemma 15.17: the half-passages of the bundle
are the restrictions of the passages of the physical word): unitary, keeping the range of the points on the passing
line, braided with the passages of the fine codes; with the carrier column law and carrier row sums (the passage
carries the COPY of the carrier, Lemma 13.4), a magic array on the points with commuting blocks (the code has the
literal self-passage). -/
structure Pass (Xc : Type) [Fintype Xc] [DecidableEq Xc] (Pq : d.codeFamily.Carrier Xc) where
  c : Matrix (Xc × Z.Y₀) (Z.Y₀ × Xc) ℂ
  iso : cᴴ * c = 1
  coiso : c * cᴴ = 1
  keep : MatrixPassNatural c c (Z.emb * Z.embᴴ)
  braid_code : ∀ s, ProbeHalfBraid (Z.car.pass s) (Pq.pass s) c
  magic : CarrierMagic c
  rowUnit : CarrierRowUnit c
  magic_pts : CheckerboardBlockProjections (passCompress Z.emb c)
  comm_pts : ∀ a e b f, passageBlock (passCompress Z.emb c) a e * passageBlock (passCompress Z.emb c) b f =
    passageBlock (passCompress Z.emb c) b f * passageBlock (passCompress Z.emb c) a e

namespace Pass

variable {Z} {Xc : Type} [Fintype Xc] [DecidableEq Xc] {Pq : d.codeFamily.Carrier Xc} (Pc : Z.Pass Xc Pq)

/-- **The half-passage of the centre code through the carrier**: the passage of `Y₀` on the points. -/
abbrev zpass : Matrix (Xc × Z.I) (Z.I × Xc) ℂ := passCompress Z.emb Pc.c

theorem zpass_unitary : Pc.zpassᴴ * Pc.zpass = 1 ∧ Pc.zpass * Pc.zpassᴴ = 1 :=
  passCompress_unitary Z.emb_iso Pc.keep Pc.iso Pc.coiso

theorem zpass_slide : MatrixPassNatural Pc.zpass Pc.c Z.emb :=
  passCompress_slide Z.emb Z.emb_iso Pc.c Pc.keep

/-- **The half-passage is a carrier of the centre code.** -/
def zcarrier : Z.Gz.Carrier Xc where
  pass _ := Pc.zpass
  unitary _ := Pc.zpass_unitary
  magic _ := Pc.magic_pts
  braid _ _ := probeHalfBraid_literal_of_commute Pc.comm_pts

theorem zcarrier_pass (u : Unit) : Pc.zcarrier.pass u = Pc.zpass := rfl

theorem braid_on (s : Bool) (u : Unit) : ProbeHalfBraid (Z.Mz.mix s u) (Pq.pass s) (Pc.zcarrier.pass u) :=
  ProbeHalfBraid.compress_probes (Pc.braid_code s) 1 Z.emb (by rw [conjTranspose_one, Matrix.one_mul]) Z.emb_iso
    (MatrixPassNatural.one _) Pc.zpass_slide (Z.mix_slide s)

theorem braid_no (s : Bool) (u : Unit) : ProbeHalfBraid (Z.Mz.mix s u)ᴴ (Pc.zcarrier.pass u) (Pq.pass s) :=
  ProbeHalfBraid.inverse_cross (Pc.braid_on s u) (Z.mix_unitary s).1 (Z.mix_unitary s).2

/-- **The half-passage has the carrier column law** (it carries the COPY of the carrier, Lemma 13.4). -/
theorem zpass_magic (u : Unit) : CarrierMagic (Pc.zcarrier.pass u) :=
  passCompress_carrierMagic Z.emb Z.emb_iso Pc.c Pc.keep Pc.magic

/-- **The half-passage has carrier row sums.** -/
theorem zpass_rowUnit (u : Unit) : CarrierRowUnit (Pc.zcarrier.pass u) :=
  passCompress_rowUnit Z.emb Z.emb_iso Pc.c Pc.rowUnit

/-- **The carrier of the fine codes and the centre code** (Lemmas 13.19 and 15.17). -/
def carrier : (d.codeFamily.sum Z.Gz Z.Mz).Carrier Xc :=
  Frames.CodeFamily.Carrier.sum Z.Mz Pq Pc.zcarrier Pc.braid_on Pc.braid_no

theorem carrier_pass_inl (s : Bool) : Pc.carrier.pass (Sum.inl s) = Pq.pass s := rfl

theorem carrier_pass_inr (u : Unit) : Pc.carrier.pass (Sum.inr u) = Pc.zpass := rfl

end Pass
/-! ### The realization in the coordinates of a matching cut -/

section Cut

open SymPlGH.Evaluation.Odd.Selection

variable {d : FineCodeData X CR CL} (A : SuperCutAlgebra)

/-- The passages of the points of `Z` through a line are the adjoints of the restrictions of the inverse passages. -/
theorem restrict_adjoint_eq_zPass {W : Type} [Fintype W] [DecidableEq W] (Xp : CutPassage A W) :
    (restrictProbePassage (blockUnitCols A) Xp.ρᴴ)ᴴ = Xp.zPass := by
  rw [restrictProbePassage_eq_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  unfold CutPassage.zPass
  rw [Matrix.mul_assoc]

/-- **The centre code realized in the coordinates of a matching cut** (Lemma 15.17): the fine codes
pass `C` by the inverses of passages of `C` through their lines (`Xs`), braided with the crossings of the fine codes,
with the carrier COPY laws on the lines (`magic_line`) and the units of the lines and of `Z` flipped. -/
def ofCut (Xs : ∀ s, CutPassage A (d.codeFamily.X s))
    (magic_line : ∀ s, CheckerboardBlockProjections (Xs s).ρᴴ)
    (braid_line : ∀ s t, ProbeHalfBraid (d.codeFamily.cross s t) (Xs s).ρᴴ (Xs t).ρᴴ)
    (unitFlip_line : ∀ s (a b : d.codeFamily.X s), passageBlock (restrictProbePassage (blockUnitCols A) (Xs s).ρᴴ) a b
      *ᵥ (fun _ : Fin A.superBlocks.r => (1 : ℂ)) = if a = b then (fun _ : Fin A.superBlocks.r => (1 : ℂ)) else 0)
    (unitFlip_pts : ∀ s (a b : Fin A.superBlocks.r), passageBlock (Xs s).zPass a b *ᵥ
      (fun _ : d.codeFamily.X s => (1 : ℂ)) = if a = b then (fun _ : d.codeFamily.X s => (1 : ℂ)) else 0) :
    CentreRealization d where
  Y₀ := A.ι × A.ι
  car := ⟨fun s => (Xs s).ρᴴ, fun s => ⟨by rw [conjTranspose_conjTranspose]; exact (Xs s).coiso,
    by rw [conjTranspose_conjTranspose]; exact (Xs s).iso⟩, magic_line, braid_line⟩
  I := Fin A.superBlocks.r
  emb := blockUnitCols A
  emb_iso := blockUnitCols_iso
  keep_car s := by
    have h := congrArg conjTranspose (Xs s).toFibrePass.keep
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at h
    exact h.symm
  magic_mix s := by
    change CheckerboardBlockProjections (restrictProbePassage (blockUnitCols A) (Xs s).ρᴴ)ᴴ
    rw [restrict_adjoint_eq_zPass]
    exact (Xs s).zPass_checker
  unitFlip_mix := unitFlip_line
  unitFlip_mix_adj s a b := by
    change passageBlock (restrictProbePassage (blockUnitCols A) (Xs s).ρᴴ)ᴴ a b *ᵥ _ = _
    rw [restrict_adjoint_eq_zPass]
    exact unitFlip_pts s a b
  comm_mix s a c b e := by
    change passageBlock (restrictProbePassage (blockUnitCols A) (Xs s).ρᴴ)ᴴ a c *
      passageBlock (restrictProbePassage (blockUnitCols A) (Xs s).ρᴴ)ᴴ b e = _
    rw [restrict_adjoint_eq_zPass]
    exact (Xs s).zPass_comm a c b e

variable {A}

/-- **The half-passage of the centre code through a carrier from a passage of the matching cut** (Lemma 15.17): the
passage of `C` through the carrier, braided with the passages of the fine codes, with the carrier COPY laws. -/
def Pass.ofCutPassage {Xs : ∀ s, CutPassage A (d.codeFamily.X s)}
    {magic_line : ∀ s, CheckerboardBlockProjections (Xs s).ρᴴ}
    {braid_line : ∀ s t, ProbeHalfBraid (d.codeFamily.cross s t) (Xs s).ρᴴ (Xs t).ρᴴ}
    {unitFlip_line unitFlip_pts} {Xc : Type} [Fintype Xc] [DecidableEq Xc] {Pq : d.codeFamily.Carrier Xc}
    (Xp : CutPassage A Xc) (braid_code : ∀ s, ProbeHalfBraid (Xs s).ρᴴ (Pq.pass s) Xp.ρ)
    (magic : CarrierMagic Xp.ρ) (rowUnit : CarrierRowUnit Xp.ρ) :
    (ofCut A Xs magic_line braid_line unitFlip_line unitFlip_pts).Pass Xc Pq where
  c := Xp.ρ
  iso := Xp.iso
  coiso := Xp.coiso
  keep := Xp.toFibrePass.keep
  braid_code := braid_code
  magic := magic
  rowUnit := rowUnit
  magic_pts := Xp.zPass_checker
  comm_pts := Xp.zPass_comm

end Cut

end CentreRealization

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
