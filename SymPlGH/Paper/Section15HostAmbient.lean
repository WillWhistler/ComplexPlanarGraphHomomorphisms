module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier
public import SymPlGH.Evaluation.Odd.Fine.FineExchange
public import SymPlGH.Evaluation.Odd.Fine.FineBankTransport
public import SymPlGH.Evaluation.Frames.CableBraid
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Evaluation.Odd.Fine.LabelOpening

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of a component of the fine opening inside a word passed by the fine codes and strands

At a component `c` of the fine opening, the host is the balanced product of the two opened strands. It is
isomorphic, by a unitary map of bimodules, to the opening of the word `D_R D_L` of the two strands
(`carrierTensorIso`), whose coordinates are `Fin r × (D_R × D_L)`: the corner of the reference and the labels of
the two strands. The corner sits in the slot tuples of the code atoms by `ι V` (the coordinates of the slot
resolution and the corner). So the host embeds isometrically into the word

  `Tup × (D_R × D_L)`,   `Tup` the slot tuples of the code atoms,

by `hostChart = (ι V ⊗ 1) U` (`FineCut.hostChart_iso`), with range `(ι V)(ι V)ᴴ ⊗ 1`
(`FineCut.hostChart_range`).

This word is passed by the fine codes and by the fine strands:

* `tupCarrier`: the slot tuples of a code family are a carrier of it; a code passes the tuples by the
  inverse of the cable of the tuples through its line (the frame passage through the line);
* `FineCut.ambCarrier`: the word is a carrier of the fine code family;
* `FineCut.tupStrand`, `FineCut.ambStrandPass`: a fine strand passes the tuples by the inverse of the
  cable of the tuples through it, and the word by the successive passages;
* `FineCut.ambStrandPass_braid`: two fine strands and their exchange satisfy the half-braid through the
  word (the three-strand braids on the strand letters, the strand–strand–code braids on the tuples);
* `FineCut.hostCarrierOf`: when the code passages keep the range of the chart, their compressions make
  the host a carrier of the fine codes;
* `FineCut.hostStrandPass`, `FineCut.hostStrandPass_exch_of_keep`: the compression of the strand passages
  to the host; when the passages keep the range of the chart, the cable of two of them is natural for
  the exchange of the two strands.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

/-! ### The slot tuples as a carrier -/

section Tuples

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The inverse of a passage relabelled by its passing labels is the relabelling of the inverse on the
carrier side. -/
theorem reindexPass_conjTranspose {C C' : Type} (e : C' ≃ C) (p : Matrix (Y × C) (C × Y) ℂ) :
    (Odd.Opened.reindexPass e p)ᴴ = reindexCarrierPassage e pᴴ := by
  ext ⟨c, z⟩ ⟨y, b⟩
  simp [Odd.Opened.reindexPass, reindexCarrierPassage, conjTranspose_apply]

/-- The inverse of a joint passage is the successive passage of the inverses. -/
theorem jointPass_conjTranspose {C E : Type} (P : Matrix (Y × C) (C × Y) ℂ) (Q : Matrix (Y × E) (E × Y) ℂ) :
    (Odd.Opened.jointPass P Q)ᴴ = successiveCarrierPassage Pᴴ Qᴴ := by
  rw [successiveCarrierPassage, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rfl

/-- **The inverse of a cable is a magic array** when the inverse of every slot is: read from the side of
the tuples, the inverse of the cable is the successive passage of the inverses of the slots. -/
theorem cablePass_conjTranspose_magic : ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ),
    (∀ i, CheckerboardBlockProjections (P i)ᴴ) → CheckerboardBlockProjections (Odd.Opened.cablePass P)ᴴ
  | 0, C, _, _, P, _ => by
    have hb : ∀ a x : Y, passageBlock (Odd.Opened.cablePass P)ᴴ a x =
        if a = x then (1 : Matrix (∀ i, C i) (∀ i, C i) ℂ) else 0 := by
      intro a x
      ext u v
      have huv : u = v := funext fun i => i.elim0
      subst huv
      simp only [passageBlock, conjTranspose_apply, Odd.Opened.cablePass, Odd.Opened.cableBlocks,
        List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      by_cases h : a = x
      · subst h; simp
      · simp [h, Ne.symm h]
    refine ⟨fun a x => ?_, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
    · rw [hb]; split_ifs
      · exact isHermitian_one
      · exact isHermitian_zero
    · simp only [hb]
      by_cases h1 : a = x <;> by_cases h2 : a = z <;> by_cases h3 : x = z <;> simp_all
    · simp only [hb]
      by_cases h1 : a = x <;> by_cases h2 : c = x <;> by_cases h3 : a = c <;> simp_all
    · simp only [hb, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | k + 1, C, _, _, P, magic => by
    rw [Odd.Opened.cablePass_succ, reindexPass_conjTranspose, jointPass_conjTranspose]
    exact checkerboard_reindexCarrier _
      ((magic 0).successiveCarrier (cablePass_conjTranspose_magic (fun i => P i.succ) fun i => magic i.succ))

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The slot tuples of the code atoms are a carrier of the code family**: a code passes the tuples by the
inverse of the cable of the tuples through its line. -/
def tupCarrier {N : ℕ} (w : Fin N → σ) : F.Carrier (F.Tup w) where
  pass s := (Odd.Opened.cablePass fun i => F.cross (w i) s)ᴴ
  unitary s := (cablePass_conjTranspose_magic _ fun i => by
    rw [← F.opposite (w i) s]; exact F.magic s (w i)).unitary
  magic s := cablePass_conjTranspose_magic _ fun i => by
    rw [← F.opposite (w i) s]; exact F.magic s (w i)
  braid s t := by
    have h := (Frames.ProbeHalfBraid.cablePass (fun i => F.cross (w i) t) (fun i => F.cross (w i) s)
      (F.cross t s) fun i => F.braid (w i) t s).adjoint_all
    rwa [← F.opposite t s] at h

/-- The passage of a code through the tuples is the inverse of the frame passage through its line. -/
theorem tupCarrier_pass {N : ℕ} (w : Fin N → σ) (s : σ) :
    (tupCarrier F w).pass s = (F.framePassage (F.lineCarrier s) w)ᴴ := rfl

end Tuples

/-! ### The word of the host at a component of the fine opening -/

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

namespace FineCut

/-- The coordinates of the host of the component. -/
abbrev hostι := c.strands.host.H.bo.bim.ι

/-- The word `Tup × (D_R × D_L)` of the host. -/
abbrev Amb := d.codeFamily.Tup c.sort × (FineProbeLabel S T true × FineProbeLabel S T false)

/-- **The word of the host is a carrier of the fine codes.** -/
def ambCarrier : d.codeFamily.Carrier (FineCut.Amb c) :=
  (tupCarrier d.codeFamily c.sort).tensor ((d.strandCarrier true).tensor (d.strandCarrier false))

/-- **The host is the opening of the word of the two strands** (`F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)`): the matrix of
the isomorphism. -/
def hostOpening : Matrix (Fin c.r × (FineProbeLabel S T true × FineProbeLabel S T false)) (FineCut.hostι c) ℂ :=
  BimCat.mat (carrierTensorIso c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp (c.pass true)
    (c.pass false) (d.pass_strands c.R c.hV c.hp c.pass true false)).hom

theorem hostOpening_iso : (FineCut.hostOpening c)ᴴ * FineCut.hostOpening c = 1 := by
  have h := congrArg BimCat.mat (carrierTensorIso c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp
    (c.pass true) (c.pass false) (d.pass_strands c.R c.hV c.hp c.pass true false)).hom_inv_id
  rw [BimCat.mat_comp, BimCat.mat_id] at h
  exact h

theorem hostOpening_coiso : FineCut.hostOpening c * (FineCut.hostOpening c)ᴴ = 1 := by
  have h := congrArg BimCat.mat (carrierTensorIso c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp
    (c.pass true) (c.pass false) (d.pass_strands c.R c.hV c.hp c.pass true false)).inv_hom_id
  rw [BimCat.mat_comp, BimCat.mat_id] at h
  exact h

/-- The corner of the reference in the slot tuples. -/
abbrev cornerTup : Matrix (d.codeFamily.Tup c.sort) (Fin c.r) ℂ := c.R.ι * c.V

theorem cornerTup_iso : (FineCut.cornerTup c)ᴴ * FineCut.cornerTup c = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc c.R.ιᴴ, c.R.iso, Matrix.one_mul, c.hV.iso]

/-- **The chart of the host in its word**: the opening of the word of the two strands, with the corner in the
slot tuples. -/
def hostChart : Matrix (FineCut.Amb c) (FineCut.hostι c) ℂ :=
  (FineCut.cornerTup c ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    (FineProbeLabel S T true × FineProbeLabel S T false) ℂ)) * FineCut.hostOpening c

/-- **The chart of the host is an isometry.** -/
theorem hostChart_iso : (FineCut.hostChart c)ᴴ * FineCut.hostChart c = 1 := by
  rw [hostChart, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ _), ← mul_kronecker_mul, cornerTup_iso, Matrix.one_mul, one_kronecker_one,
    Matrix.one_mul, hostOpening_iso]

/-- **The range of the chart of the host**: the corner in the slot tuples, on the whole word of the strands. -/
theorem hostChart_range :
    FineCut.hostChart c * (FineCut.hostChart c)ᴴ =
      (FineCut.cornerTup c * (FineCut.cornerTup c)ᴴ) ⊗ₖ
        (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
          (FineProbeLabel S T true × FineProbeLabel S T false) ℂ) := by
  rw [hostChart, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (FineCut.hostOpening c),
    hostOpening_coiso, Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul]

/-! ### The passages of the fine strands -/

/-- The passage of a fine strand through the slot tuples: the inverse of the cable of the tuples through
the strand. -/
def tupStrand (p : Bool) :
    Matrix (d.codeFamily.Tup c.sort × FineProbeLabel S T p) (FineProbeLabel S T p × d.codeFamily.Tup c.sort) ℂ :=
  (Odd.Opened.cablePass fun i => d.pass (c.sort i) p)ᴴ

theorem tupStrand_eq (p : Bool) :
    (FineCut.tupStrand c) p = (d.codeFamily.framePassage (d.strandCarrier p) c.sort)ᴴ := rfl

/-- **The half-braid of two fine strands through the slot tuples.** -/
theorem tupStrand_braid (p' p : Bool) : ProbeHalfBraid (d.exch p' p) ((FineCut.tupStrand c) p') ((FineCut.tupStrand c) p) := by
  have h := (Frames.ProbeHalfBraid.cablePass (fun i => d.pass (c.sort i) p) (fun i => d.pass (c.sort i) p')
    (d.exch p' p)ᴴ fun i => (d.exch_codeBraid p' p (c.sort i)).adjoint_all).adjoint_all
  rwa [conjTranspose_conjTranspose] at h

/-- The passage of a fine strand through the word of the host. -/
def ambStrandPass (p : Bool) : Matrix ((FineCut.Amb c) × FineProbeLabel S T p) (FineProbeLabel S T p × (FineCut.Amb c)) ℂ :=
  successiveCarrierPassage ((FineCut.tupStrand c) p) (successiveCarrierPassage (d.exch p true) (d.exch p false))

/-- **The half-braid of two fine strands through the word of the host.** -/
theorem ambStrandPass_braid (p' p : Bool) :
    ProbeHalfBraid (d.exch p' p) ((FineCut.ambStrandPass c) p') ((FineCut.ambStrandPass c) p) :=
  ((FineCut.tupStrand_braid c) p' p).successiveCarrier ((d.braid p' p true).successiveCarrier (d.braid p' p false))

/-- **The passage of a fine strand through the host**: the compression of its passage through the word. -/
def hostStrandPass (p : Bool) : Matrix ((FineCut.hostι c) × FineProbeLabel S T p) (FineProbeLabel S T p × (FineCut.hostι c)) ℂ :=
  restrictProbePassage (FineCut.hostChart c) ((FineCut.ambStrandPass c) p)

/-- The passage of a fine strand through the word keeps the range of the chart of the host. -/
def StrandKeep (p : Bool) : Prop :=
  ∀ a b, passageBlock ((FineCut.ambStrandPass c) p) a b * (FineCut.hostChart c) =
    (FineCut.hostChart c) * (((FineCut.hostChart c))ᴴ * passageBlock ((FineCut.ambStrandPass c) p) a b * (FineCut.hostChart c))

/-- **The cable of two strand passages through the host is natural for the exchange of the strands**, when
both passages keep the range of the chart. -/
theorem hostStrandPass_exch_of_keep (p' p : Bool) (h' : (FineCut.StrandKeep c) p') (h : (FineCut.StrandKeep c) p) :
    MatrixPassNatural (successiveCablePassage ((FineCut.hostStrandPass c) p') ((FineCut.hostStrandPass c) p))
      (successiveCablePassage ((FineCut.hostStrandPass c) p) ((FineCut.hostStrandPass c) p')) (d.exch p' p) :=
  (probeHalfBraid_iff_cableNatural _ _ _).mp
    (((FineCut.ambStrandPass_braid c) p' p).restrict (FineCut.hostChart c) (FineCut.hostChart_iso c) h' h)

/-! ### The passages of the fine codes -/

/-- The passages of the fine codes through the word keep the range of the chart of the host. -/
def CodeKeep : Prop :=
  ∀ s a b, passageBlock ((FineCut.ambCarrier c).pass s) a b * (FineCut.hostChart c) =
    (FineCut.hostChart c) * ((FineCut.hostChart c)ᴴ * passageBlock ((FineCut.ambCarrier c).pass s) a b *
      (FineCut.hostChart c))

/-- **The host is a carrier of the fine codes** when their passages through the word keep the range of the
chart: the compressions of the passages through the word. -/
def hostCarrierOf (h : FineCut.CodeKeep c) : d.codeFamily.Carrier (FineCut.hostι c) :=
  (FineCut.ambCarrier c).restrict (FineCut.hostChart c) (FineCut.hostChart_iso c) h

theorem hostCarrierOf_pass (h : FineCut.CodeKeep c) (s : Bool) :
    (FineCut.hostCarrierOf c h).pass s = Frames.CodeFamily.Carrier.restrictPass ((FineCut.ambCarrier c).pass s)
      (FineCut.hostChart c) := rfl

theorem passageBlock_hostCarrierOf (h : FineCut.CodeKeep c) (s : Bool) (a b : Fin (d.s s)) :
    passageBlock ((FineCut.hostCarrierOf c h).pass s) a b =
      (FineCut.hostChart c)ᴴ * passageBlock ((FineCut.ambCarrier c).pass s) a b * FineCut.hostChart c := rfl

theorem passageBlock_hostStrandPass (p : Bool) (a b : FineProbeLabel S T p) :
    passageBlock (FineCut.hostStrandPass c p) a b =
      (FineCut.hostChart c)ᴴ * passageBlock (FineCut.ambStrandPass c p) a b * FineCut.hostChart c := rfl

end FineCut

end SymPlGH.Paper.Section15
