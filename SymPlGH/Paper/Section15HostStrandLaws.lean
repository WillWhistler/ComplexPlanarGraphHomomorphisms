module

public import SymPlGH.Paper.Section15HostStrandKeep
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Frames.CompressedPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the passages of the fine strands through the host of a fine cut

The passage of a fine strand through the word `Tup × (D_R × D_L)` of the host is the successive passage of its
passage through the slot tuples (the inverse of the cable of the tuples through the strand) and of its physical
exchanges with the two strands (`FineCut.ambStrandPass`); its passage through the host is the compression by the
chart of the host (`FineCut.hostStrandPass`), which it keeps (`FineCut.strand_keep`). Then:

* `FineCut.ambStrandPass_unitary`, `FineCut.hostStrandPass_unitary`: both passages are unitary;
* `FineCut.ambStrandPass_columnProduct`, `FineCut.ambStrandPass_rowUnit` and the same for the host: the blocks of the
  passages are orthogonal along the columns and sum to the identity along the rows (the strand COPY and unit);
  `FineCut.hostStrandPass_carrierMagic`, `FineCut.hostStrandPass_carrierRowUnit`: the same read for the inverse
  passage of the host through the strand;
* `FineCut.ambStrandPass_codeBraid`: the half-braid of a fine code and a fine strand through the word, cabled from
  the braid of two codes with a strand on the slots and the braid of two strands with a code on the strands;
* `FineCut.hostStrandPass_codeBraid`: compressed to the host and rotated, the passage of the host through the
  strand is braided with the passages of the fine codes through the host and through the strand.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SymPlGH.TwoSorted.SupportFinePalette H S T}
  {CR : SymPlGH.TwoSorted.MaskedHadamardClassNumbering H S}
  {CL : SymPlGH.TwoSorted.MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

namespace FineCut

/-! ### The physical exchanges -/

theorem exch_rowUnit (p q : Bool) : RowUnit (d.exch p q) := by
  intro k
  ext y z
  have h := (d.F.exchange p q).units.first y k z
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  rw [h]

theorem exch_columnProduct (p q : Bool) : ColumnProduct (d.exch p q) :=
  (checkerboardBlockProjections_of_copyNatural (d.F.exchange p q).exchange (d.F.exchange p q).iso
    (d.F.exchange p q).coiso (d.F.exchange p q).copyLeft (exch_rowUnit (d := d) p q)).columnProduct

/-! ### The passage through the word -/

theorem tupStrand_unitary (p : Bool) :
    (FineCut.tupStrand c p)ᴴ * FineCut.tupStrand c p = 1 ∧ FineCut.tupStrand c p * (FineCut.tupStrand c p)ᴴ = 1 := by
  have h := Frames.CodeFamily.cablePass_unitary (fun i => d.pass (c.sort i) p) fun i => d.pass_magic (c.sort i) p
  unfold FineCut.tupStrand
  rw [conjTranspose_conjTranspose]
  exact ⟨h.1, h.2⟩

theorem ambStrandPass_unitary (p : Bool) :
    (FineCut.ambStrandPass c p)ᴴ * FineCut.ambStrandPass c p = 1 ∧
      FineCut.ambStrandPass c p * (FineCut.ambStrandPass c p)ᴴ = 1 := by
  have hs := successiveCarrierPassage_unitary (d.exch p true) (d.exch p false) (d.F.exchange p true).iso
    (d.F.exchange p true).coiso (d.F.exchange p false).iso (d.F.exchange p false).coiso
  dsimp only at hs
  have h := successiveCarrierPassage_unitary _ _ (tupStrand_unitary c p).1 (tupStrand_unitary c p).2 hs.1 hs.2
  dsimp only at h
  exact h

theorem tupStrand_columnProduct (p : Bool) : ColumnProduct (FineCut.tupStrand c p) :=
  (columnProduct_adjoint_iff _).mpr
    (carrierMagic_cablePass (fun i => d.pass (c.sort i) p) fun i => d.strandCarrier_magic p (c.sort i))

theorem tupStrand_rowUnit (p : Bool) : RowUnit (FineCut.tupStrand c p) :=
  (rowUnit_adjoint_iff _).mpr
    (carrierRowUnit_cablePass (fun i => d.pass (c.sort i) p) fun i => d.strandCarrier_rowUnit p (c.sort i))

theorem ambStrandPass_columnProduct (p : Bool) : ColumnProduct (FineCut.ambStrandPass c p) :=
  columnProduct_successiveCarrierPassage _ _ (tupStrand_columnProduct c p)
    (columnProduct_successiveCarrierPassage _ _ (exch_columnProduct (d := d) p true) (exch_columnProduct (d := d) p false))

theorem ambStrandPass_rowUnit (p : Bool) : RowUnit (FineCut.ambStrandPass c p) :=
  rowUnit_successiveCarrierPassage _ _ (tupStrand_rowUnit c p)
    (rowUnit_successiveCarrierPassage _ _ (exch_rowUnit (d := d) p true) (exch_rowUnit (d := d) p false))

/-! ### The passage through the host -/

theorem hostStrandPass_unitary (p : Bool) :
    (FineCut.hostStrandPass c p)ᴴ * FineCut.hostStrandPass c p = 1 ∧
      FineCut.hostStrandPass c p * (FineCut.hostStrandPass c p)ᴴ = 1 :=
  restrictProbePassage_unitary (FineCut.hostChart c) (FineCut.hostChart_iso c) (FineCut.ambStrandPass c p)
    (ambStrandPass_unitary c p).1 fun a b v =>
      ⟨((FineCut.hostChart c)ᴴ * passageBlock (FineCut.ambStrandPass c p) a b * FineCut.hostChart c) *ᵥ v, by
        rw [Matrix.mulVec_mulVec, FineCut.strand_keep c p a b, ← Matrix.mulVec_mulVec]⟩

theorem hostStrandPass_columnProduct (p : Bool) : ColumnProduct (FineCut.hostStrandPass c p) := by
  intro x a b
  simp only [FineCut.passageBlock_hostStrandPass]
  have e : (FineCut.hostChart c)ᴴ * passageBlock (FineCut.ambStrandPass c p) a x * FineCut.hostChart c *
      ((FineCut.hostChart c)ᴴ * passageBlock (FineCut.ambStrandPass c p) b x * FineCut.hostChart c) =
      (FineCut.hostChart c)ᴴ * (passageBlock (FineCut.ambStrandPass c p) a x *
        passageBlock (FineCut.ambStrandPass c p) b x) * FineCut.hostChart c := by
    have k := FineCut.strand_keep c p b x
    calc _ = (FineCut.hostChart c)ᴴ * passageBlock (FineCut.ambStrandPass c p) a x *
          (FineCut.hostChart c * ((FineCut.hostChart c)ᴴ * passageBlock (FineCut.ambStrandPass c p) b x *
            FineCut.hostChart c)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← k]; simp only [Matrix.mul_assoc]
  rw [e, ambStrandPass_columnProduct c p x a b]
  split_ifs <;> simp

theorem hostStrandPass_rowUnit (p : Bool) : RowUnit (FineCut.hostStrandPass c p) := by
  intro a
  simp only [FineCut.passageBlock_hostStrandPass]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ambStrandPass_rowUnit c p a, Matrix.mul_one, FineCut.hostChart_iso]

/-- **The inverse passage of the host through a fine strand carries the COPY of the strand.** -/
theorem hostStrandPass_carrierMagic (p : Bool) : CarrierMagic (FineCut.hostStrandPass c p)ᴴ := by
  apply (columnProduct_adjoint_iff _).mp
  rw [conjTranspose_conjTranspose]
  exact hostStrandPass_columnProduct c p

/-- **The inverse passage of the host through a fine strand carries the unit of the strand.** -/
theorem hostStrandPass_carrierRowUnit (p : Bool) : CarrierRowUnit (FineCut.hostStrandPass c p)ᴴ := by
  apply (rowUnit_adjoint_iff _).mp
  rw [conjTranspose_conjTranspose]
  exact hostStrandPass_rowUnit c p

/-! ### The half-braid of a fine code and a fine strand -/

/-- The half-braid of a code and a strand through the slot tuples. -/
theorem tupStrand_codeBraid (s p : Bool) :
    ProbeHalfBraid (d.pass s p) ((tupCarrier d.codeFamily c.sort).pass s) (FineCut.tupStrand c p) := by
  have slot : ∀ i, ProbeHalfBraid (d.pass (c.sort i) p) (d.cross (c.sort i) s) (d.pass s p)ᴴ := fun i =>
    (d.pass_pass_braid (c.sort i) s p).rotate (d.pass_unitary s p).1 (d.pass_unitary s p).2
  have h := (Frames.ProbeHalfBraid.cablePass (fun i => d.pass (c.sort i) p) (fun i => d.cross (c.sort i) s)
    (d.pass s p)ᴴ slot).adjoint_all
  rwa [conjTranspose_conjTranspose] at h

/-- The half-braid of a code and a strand through a further strand. -/
theorem exch_codeBraid' (s p q : Bool) : ProbeHalfBraid (d.pass s p) (d.pass s q) (d.exch p q) := by
  have hq : (d.strandPass q s)ᴴ * d.strandPass q s = 1 ∧ d.strandPass q s * (d.strandPass q s)ᴴ = 1 := by
    have u := d.pass_unitary s q
    unfold FineCodeData.pass at u
    rw [conjTranspose_conjTranspose] at u
    exact ⟨u.2, u.1⟩
  have hp : (d.strandPass p s)ᴴ * d.strandPass p s = 1 ∧ d.strandPass p s * (d.strandPass p s)ᴴ = 1 := by
    have u := d.pass_unitary s p
    unfold FineCodeData.pass at u
    rw [conjTranspose_conjTranspose] at u
    exact ⟨u.2, u.1⟩
  exact ((d.exch_codeBraid p q s).rotate hq.1 hq.2).reversed hp.1 hp.2

/-- **The half-braid of a fine code and a fine strand through the word of the host.** -/
theorem ambStrandPass_codeBraid (s p : Bool) :
    ProbeHalfBraid (d.pass s p) ((FineCut.ambCarrier c).pass s) (FineCut.ambStrandPass c p) :=
  (tupStrand_codeBraid c s p).successiveCarrier
    ((exch_codeBraid' (d := d) s p true).successiveCarrier (exch_codeBraid' (d := d) s p false))

/-- **The half-braid of a fine code and a fine strand through the host.** -/
theorem hostStrandPass_codeBraid' (s p : Bool) :
    ProbeHalfBraid (d.pass s p) ((FineCut.hostCarrier c).pass s) (FineCut.hostStrandPass c p) :=
  (ambStrandPass_codeBraid c s p).restrict (FineCut.hostChart c) (FineCut.hostChart_iso c)
    (fun a b => FineCut.code_keep c s a b) (fun a b => FineCut.strand_keep c p a b)

/-- **The passage of the host through a fine strand is braided with the passages of the fine codes** through the
host and through the strand. -/
theorem hostStrandPass_codeBraid (s p : Bool) :
    ProbeHalfBraid ((FineCut.hostCarrier c).pass s) ((d.strandCarrier p).pass s) (FineCut.hostStrandPass c p)ᴴ :=
  (hostStrandPass_codeBraid' c s p).rotate (hostStrandPass_unitary c p).1 (hostStrandPass_unitary c p).2

end FineCut

end SymPlGH.Paper.Section15
