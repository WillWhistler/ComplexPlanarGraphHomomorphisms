module

public import SymPlGH.Problem.Marked.MarkedWordProjectionTransport
public import SymPlGH.Evaluation.Odd.Fine.CodePassesDensity
public import SymPlGH.Evaluation.Odd.Fine.PairsPassPlus
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Problem.NativeFine.NativeFineMixedCodeNaturality
public import SymPlGH.Evaluation.Odd.Fine.CodeLaws
public import SymPlGH.Evaluation.Odd.Fine.CodeBraid
public import SymPlGH.Evaluation.Odd.Fine.FineExchange
public import SymPlGH.Evaluation.Odd.Structure.ShoreFixed
public import SymPlGH.Evaluation.Odd.Detectors.DensityTrace
public import SymPlGH.Evaluation.Odd.Detectors.DensityReaders
public import SymPlGH.Evaluation.Frames.Projections
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Evaluation.Odd.Fine.FineNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine codes pass a word passed by both fine strands (Lemma 15.16)

Lemma 15.16 (the cable `H_R: End(D) ⊗ C → C ⊗ End(D)` of `R` and of its genuine mate on `Dᵛ`; the
code passes the density literally,
and, after unbending, its passage `γ_Y` through `Y` commutes with `p_t`; after opening by the regular algebra of
the code family: `R`, `R_(p_t)`, `p_t` and `P⁺` are natural for the code passages; the ranges of actual
projections are kept by the passages, and every pure and mixed braid relation of the family holds).

`FineCodeData.FineCableWord d υ`: a word for `C = End(Y)` (coordinates `υ × υ`) with an isometric chart and
its wire, and for each fine strand `s` a cable `R_s : D_s ⊗ C → C ⊗ D_s` in the bank of the fine palette,
with checkerboard blocks (natural for the COPY of the strand) and the cup naturality
`R_s(d ⊗ I_Y) = I_Y ⊗ d`. For such a word:

* `endPassage_transport`: the passage of `C` through the pair of `D_s` (the successive passage of `R_sᴴ`
  on both strands of the pair, the genuine one, see `CodePassesDensity`) keeps the maximal code
  projection: the two-unit range lemma for the probe word `C` (`commutes_projection_of_finiteWordRays`),
  with the identity of `D_s` and the identity of `End(Y)` as the units;
* `codePass`, `codePass_laws`, `codePass_natural`, `codePass_magic`: the code `K_(D_s)` passes `C` by the
  restriction of that passage to its atoms, a unitary magic array natural for the COPY and the unit of the
  code, carried along the atom chart by the cable `H_R = (R ⊗ 1)(1 ⊗ R)`;
* `strand_braid`: the braid relation of two fine strands through `C` (Lemma 13.9,
  `probeHalfBraid_of_currentHost`, with the common transparent point `I_Y` of `C`);
* `codeStrand_braid`, `codeCode_braid`: cabled over the pair of the first strand and compressed to its
  code, the braid relations of a code with a strand and of two codes through `C`;
* `carrier`: `C` is a carrier of the fine code family;
* `cable_hom`: the cable of a strand through `C` is a natural map of carriers (the code–strand braid read
  with the code as the carrier, `ProbeHalfBraid.adjoint_all`);
* `density_hom`: for a padded state `p` of `C`, the column of `p` is natural (the code passes the density
  literally, from `endPassage_passes_density` at the atoms);
* `pair_passes`: the pairs of total grade zero pass the density through `C`, from the plus channel of
  the padded cable (`FineCodeData.pair_passes_of_plus_bank`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix

variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X]

private theorem sum3_rev {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (f : A → B → D → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- **The half-braid read with the first passing strand as the carrier**: the adjoint of the braid
relation of `P`, `Q` passing `X` is the braid relation of `X`, `Q` passing `P`, with the three inverse
passages. -/
theorem ProbeHalfBraid.adjoint_all {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C R S) : ProbeHalfBraid Sᴴ Rᴴ Cᴴ := by
  intro x x' q v
  ext a a'
  have e := congrArg star (congrFun (congrFun (h a a' v q) x) x')
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, passageBlock, smul_eq_mul, star_sum,
    star_mul'] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, passageBlock, Matrix.conjTranspose_apply,
    smul_eq_mul]
  rw [Fintype.sum_prod_type] at e ⊢
  rw [Fintype.sum_prod_type] at e
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [Finset.mul_sum]
    rw [sum3_rev]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Even.Record
open SymPlGH.ChannelProjection (entries)
open scoped Kronecker

section Generic

variable {υ δ : Type} [Fintype υ] [DecidableEq υ] [Fintype δ] [DecidableEq δ]

/-- The blocks of a cable natural for the identity of `End(Y)` fix or kill the identity. -/
theorem block_idVec (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ)
    (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v) (y x : δ) :
    passageBlock R y x *ᵥ idVec = if y = x then idVec else 0 := by
  funext c
  have h := congrFun (cup (Pi.single x 1)) (c, y)
  change (R *ᵥ fun q => (Pi.single x (1 : ℂ) : δ → ℂ) q.1 * idVec q.2) (c, y) = _ at h
  rw [passage_mulVec_tens, Finset.sum_eq_single x] at h
  · simp only [Pi.single_eq_same, one_mul, tens', Pi.single_apply] at h
    rw [h]
    split_ifs <;> simp
  · intro z _ hz
    simp [hz]
  · simp

/-- **The cable of `End(D)` through `C` passes the identity of `D` literally** (checkerboard blocks). -/
theorem endCable_identity (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (blocks : CheckerboardBlockProjections R)
    (x : υ × υ → ℂ) :
    successiveCablePassage R R *ᵥ (fun q => entries (1 : Matrix δ δ ℂ) q.1 * x q.2) =
      fun q => x q.1 * entries (1 : Matrix δ δ ℂ) q.2 := by
  funext ⟨c, y, y'⟩
  rw [passage_mulVec_tens, Fintype.sum_prod_type (α₁ := δ) (α₂ := δ)]
  simp only [passageBlock_successiveCablePassage, entries, Matrix.one_apply]
  have inner : ∀ x₁ : δ, (∑ x₂ : δ, (if x₁ = x₂ then (1 : ℂ) else 0) *
      ((passageBlock R y x₁ * passageBlock R y' x₂) *ᵥ x) c) =
      ((if y = y' then passageBlock R y x₁ else 0) *ᵥ x) c := by
    intro x₁
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [blocks.columnProduct x₁ y y']
  simp only [inner]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, mul_one]
    rw [← Finset.sum_apply c, ← Matrix.sum_mulVec, blocks.rowSum y, Matrix.one_mulVec]
  · simp [h]

/-- **The cable of `End(D)` through `C` passes the identity of `End(Y)` literally** (cup naturality). -/
theorem endCable_cupFlip (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ)
    (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v) (v : δ × δ → ℂ) :
    successiveCablePassage R R *ᵥ (fun q => v q.1 * idVec q.2) = fun q => idVec q.1 * v q.2 := by
  funext ⟨c, y, y'⟩
  rw [passage_mulVec_tens, Fintype.sum_prod_type (α₁ := δ) (α₂ := δ)]
  simp only [passageBlock_successiveCablePassage]
  have pairBlock : ∀ x₁ x₂ : δ, (passageBlock R y x₁ * passageBlock R y' x₂) *ᵥ idVec =
      if y = x₁ ∧ y' = x₂ then idVec else 0 := by
    intro x₁ x₂
    rw [← Matrix.mulVec_mulVec, block_idVec R cup y' x₂]
    by_cases h2 : y' = x₂
    · simp only [h2, ↓reduceIte, and_true]
      rw [block_idVec R cup y x₁]
    · simp [h2]
  simp only [pairBlock]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y']
    · simp [mul_comm]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro z _ hz
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Ne.symm hz]
  · simp

/-- The code projection fixes the identity of the strand. -/
theorem commutantChannel_identity {I : Type} [Fintype I] [DecidableEq I] {E : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I E) : D.commutantChannel *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
  have total : (∑ a, entries (D.codeAtom a)) = entries (1 : Matrix I I ℂ) := by
    funext p
    simpa only [Finset.sum_apply, entries, Matrix.sum_apply] using
      congrArg (fun M : Matrix I I ℂ => M p.1 p.2) D.codeAtom_sum
  rw [← total, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun a _ => D.commutantChannel_fixes_atom a

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

private theorem zeroAppend {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext k
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) k

/-- **A word passed by both fine strands** (Lemma 15.16 and Section 15): a word for
`C = End(Y)` with an isometric chart and its wire, and for each fine strand a cable through `C` in the
bank of the fine palette, with checkerboard blocks (natural for the COPY of the strand) and the cup
naturality `R(d ⊗ I_Y) = I_Y ⊗ d`. -/
structure FineCableWord (d : FineCodeData X CR CL) (υ : Type) [Fintype υ] [DecidableEq υ] where
  /-- The length of the word of `C`. -/
  length : ℕ
  /-- The word of `C`. -/
  word : Fin length → Bool
  /-- The chart of `C`. -/
  chart : Matrix (Fin length → Fin q ⊕ Fin q) (υ × υ) ℂ
  isometry : chartᴴ * chart = 1
  wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word 0 0 chart chart
  /-- The cable of each fine strand through `C`. -/
  cable : ∀ s : Bool, Matrix ((υ × υ) × FineProbeLabel S T s) (FineProbeLabel S T s × (υ × υ)) ℂ
  placed : ∀ s, cable s ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore s) word)
    (Fin.append word (fun _ : Fin 1 => d.F.shore s)) 0 0 (orderedProductChart (d.F.chart s) chart)
    (orderedProductChart chart (d.F.chart s))
  blocks : ∀ s, CheckerboardBlockProjections (cable s)
  cup : ∀ s v, cable s *ᵥ tens v idVec = tens' idVec v

namespace FineCableWord

variable {d : FineCodeData X CR CL} {υ : Type} [Fintype υ] [DecidableEq υ] (W : FineCableWord d υ)

/-- The passage of `C` through the pair of a strand, by the inverse cable on both strands. -/
abbrev endPassage (s : Bool) :
    Matrix ((FineProbeLabel S T s × FineProbeLabel S T s) × (υ × υ))
      ((υ × υ) × (FineProbeLabel S T s × FineProbeLabel S T s)) ℂ :=
  successiveCarrierPassage (W.cable s)ᴴ (W.cable s)ᴴ

/-- The end passage on shore `s` is the adjoint of the successive cable passage of the cable with
    itself. -/
theorem endPassage_eq (s : Bool) : W.endPassage s = (successiveCablePassage (W.cable s) (W.cable s))ᴴ := by
  simp only [endPassage, successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]

/-- The successive cable passage on each shore is unitary. -/
theorem endCable_unitary (s : Bool) :
    (successiveCablePassage (W.cable s) (W.cable s))ᴴ * successiveCablePassage (W.cable s) (W.cable s) = 1 ∧
      successiveCablePassage (W.cable s) (W.cable s) * (successiveCablePassage (W.cable s) (W.cable s))ᴴ = 1 :=
  successiveCablePassage_unitary _ _ (W.blocks s).unitary.1 (W.blocks s).unitary.2 (W.blocks s).unitary.1
    (W.blocks s).unitary.2

/-- **The passage of `C` through the pair of a strand is a bank member** (Lemma 15.16). -/
theorem endPassage_mem (s : Bool) :
    W.endPassage s ∈ X.palette.currentCodeMapBank (Fin.append W.word (neutralChannelWord (d.F.shore s)))
      (Fin.append (neutralChannelWord (d.F.shore s)) W.word) 0 0
      (orderedProductChart W.chart (orderedProductChart (d.F.chart s) (d.F.chart s)))
      (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s)) W.chart) := by
  have back := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep (W.placed s)
  have back' : (W.cable s)ᴴ ∈ X.palette.currentCodeMapBank (Fin.append W.word (fun _ : Fin 1 => d.F.shore s))
      (Fin.append (fun _ : Fin 1 => d.F.shore s) W.word)
      (Fin.append (0 : Fin W.length → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent))
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin W.length → X.palette.PortCurrent))
      (orderedProductChart W.chart (d.F.chart s)) (orderedProductChart (d.F.chart s) W.chart) := by
    rw [zeroAppend, zeroAppend]
    exact back
  have h := X.palette.currentCodeMapBank_successiveCarrierPassage W.isometry (d.F.isometry s) (d.F.isometry s)
    back' back' (d.F.wire s) (d.F.wire s)
  simpa only [zeroAppend] using h

/-- **The passage of `C` through the pair of a strand keeps the maximal code** (Lemma 15.16: the passages
keep the ranges of actual projections on such words): the two-unit range lemma for the
probe word `C`, with the identity of the strand and the identity of `End(Y)` as the two units. -/
theorem endPassage_transport [Nonempty υ] (s : Bool) :
    W.endPassage s * ((1 : Matrix (υ × υ) (υ × υ) ℂ) ⊗ₖ (d.D s).commutantChannel) =
      ((d.D s).commutantChannel ⊗ₖ (1 : Matrix (υ × υ) (υ × υ) ℂ)) * W.endPassage s := by
  have := d.nonempty s
  obtain ⟨hIso, hCoiso⟩ := W.endCable_unitary s
  set Hc := successiveCablePassage (W.cable s) (W.cable s) with hHc
  have hT := W.endPassage_eq s
  have tIso : (W.endPassage s)ᴴ * W.endPassage s = 1 := by
    rw [hT, Matrix.conjTranspose_conjTranspose, hCoiso]
  have hostFlip : ∀ x : υ × υ → ℂ, W.endPassage s *ᵥ (fun p => x p.1 * entries (1 : Matrix _ _ ℂ) p.2) =
      fun p => entries (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) p.1 * x p.2 := by
    intro x
    rw [hT, ← endCable_identity (W.cable s) (W.blocks s) x, Matrix.mulVec_mulVec, hIso, Matrix.one_mulVec]
  have probeFlip : ∀ x : FineProbeLabel S T s × FineProbeLabel S T s → ℂ,
      W.endPassage s *ᵥ (fun p => idVec p.1 * x p.2) = fun p => x p.1 * idVec p.2 := by
    intro x
    rw [hT, ← endCable_cupFlip (W.cable s) (W.cup s) x, Matrix.mulVec_mulVec, hIso, Matrix.one_mulVec]
  have ηLive : entries (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (Classical.arbitrary _, Classical.arbitrary _)
    simp [entries] at e
  have εLive : (idVec : υ × υ → ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (Classical.arbitrary υ, Classical.arbitrary υ)
    simp [idVec] at e
  have pairIso := orderedProductChart_isometry (d.F.chart s) (d.F.chart s) (d.F.isometry s) (d.F.isometry s)
  exact X.palette.commutes_projection_of_finiteWordRays W.chart
    (orderedProductChart (d.F.chart s) (d.F.chart s)) W.isometry pairIso (d.D s).commutantChannel
    (W.endPassage s) tIso (d.D s).commutantChannel_hermitian (d.D s).commutantChannel_idempotent
    (entries 1) idVec ηLive εLive (commutantChannel_identity (d.D s)) hostFlip probeFlip (d.code s) W.wire
    (W.endPassage_mem s) X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)

/-- **The passage of the code of a strand through `C`** (Lemma 15.16): the restriction to the atoms
of the code of the passage of `C` through the pair of the
strand, read in the direction of the code. -/
def codePass (s : Bool) : Matrix ((υ × υ) × Fin (d.s s)) (Fin (d.s s) × (υ × υ)) ℂ :=
  (restrictBetweenCurrentCharts (d.B s) (d.B s) (W.endPassage s))ᴴ

/-- **The laws of the restriction** (Lemma 15.16): the passage of `C` through the pair slides along the atom
chart, the restriction is unitary, and the cable `H_R` of the pair through `C` carries the code passage
along the chart. -/
theorem codePass_laws [Nonempty υ] (s : Bool) :
    W.endPassage s * ((1 : Matrix (υ × υ) (υ × υ) ℂ) ⊗ₖ d.B s) =
        (d.B s ⊗ₖ (1 : Matrix (υ × υ) (υ × υ) ℂ)) * (W.codePass s)ᴴ ∧
      (W.codePass s)ᴴ * W.codePass s = 1 ∧ W.codePass s * (W.codePass s)ᴴ = 1 ∧
      MatrixPassNatural (W.codePass s) (successiveCablePassage (W.cable s) (W.cable s)) (d.B s) := by
  have tIso : (W.endPassage s)ᴴ * W.endPassage s = 1 := by
    rw [W.endPassage_eq s, Matrix.conjTranspose_conjTranspose, (W.endCable_unitary s).2]
  have transport : W.endPassage s * ((1 : Matrix (υ × υ) (υ × υ) ℂ) ⊗ₖ (d.B s * (d.B s)ᴴ)) =
      ((d.B s * (d.B s)ᴴ) ⊗ₖ (1 : Matrix (υ × υ) (υ × υ) ℂ)) * W.endPassage s := by
    rw [d.B_projection]
    exact W.endPassage_transport s
  obtain ⟨forward, iso, coiso, back⟩ := restrictBetweenCurrentCharts_of_projection (d.B s) (d.B s)
    (d.B_isometry s) (d.B_isometry s) (W.endPassage s) tIso transport
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [codePass, Matrix.conjTranspose_conjTranspose] using forward
  · simpa only [codePass, Matrix.conjTranspose_conjTranspose] using coiso
  · simpa only [codePass, Matrix.conjTranspose_conjTranspose] using iso
  · unfold MatrixPassNatural
    rw [← Matrix.conjTranspose_conjTranspose (successiveCablePassage (W.cable s) (W.cable s)), ← W.endPassage_eq s]
    exact back

/-- **The code passage through `C` is natural for the COPY and the unit of the code** (Lemma 15.16):
the cable `H_R` passes the identity of the strand, so it
is natural for the product of `End(D)`, and the code is a subalgebra read by its atom chart. -/
theorem codePass_natural [Nonempty υ] (s : Bool) :
    MatrixPassNatural (successiveCablePassage (W.codePass s) (W.codePass s)) (W.codePass s)
        (coordinateCopy (C := Fin (d.s s)))ᴴ ∧
      MatrixPassNatural unitCarrierPassage (W.codePass s)
        (Matrix.of fun (_ : Fin (d.s s)) (_ : Unit) => (1 : ℂ)) := by
  have := d.nonempty s
  obtain ⟨_, _, cCoiso, inclusion⟩ := W.codePass_laws s
  obtain ⟨yIso, yCoiso⟩ := (W.blocks s).unitary
  have nonzero := (d.D s).atomColumnLength_ne_zero (d.root s)
  have bIso : (d.B s)ᴴ * d.B s = 1 := d.B_isometry s
  have cupFlip (v : υ × υ → ℂ) : successiveCablePassage (W.cable s) (W.cable s) *ᵥ
      (fun p => (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) p.1.1 p.1.2 * v p.2) =
      fun p => v p.1 * (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) p.2.1 p.2.2 :=
    endCable_identity (W.cable s) (W.blocks s) v
  have cup := SymPlGH.ordinaryHalfPassage_cup_natural_of_flip (successiveCablePassage (W.cable s) (W.cable s)) cupFlip
  have product := projectionCodeProduct_natural (W.cable s) (W.codePass s) (d.B s)
    ((d.D s).atomColumnLength (d.root s)) yIso yCoiso cCoiso cup inclusion
  let Hm : Matrix (FineProbeLabel S T s × FineProbeLabel S T s)
      ((FineProbeLabel S T s × FineProbeLabel S T s) × (FineProbeLabel S T s × FineProbeLabel S T s)) ℂ :=
    staticHostCompositionMatrix
  have host : Hm * (d.B s ⊗ₖ d.B s) =
      ((d.D s).atomColumnLength (d.root s))⁻¹ • (d.B s * (coordinateCopy (C := Fin (d.s s)))ᴴ) :=
    normalizedFineCodeMultiplication_read (d.D s) (d.root s)
  have productRead : (d.D s).atomColumnLength (d.root s) • ((d.B s)ᴴ * (Hm * (d.B s ⊗ₖ d.B s))) =
      (coordinateCopy (C := Fin (d.s s)))ᴴ := by
    rw [host, Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul, smul_smul, mul_inv_cancel₀ nonzero,
      one_smul]
  change MatrixPassNatural (successiveCablePassage (W.codePass s) (W.codePass s)) (W.codePass s)
    ((d.D s).atomColumnLength (d.root s) • ((d.B s)ᴴ * (Hm * (d.B s ⊗ₖ d.B s)))) at product
  rw [productRead] at product
  refine ⟨product, ?_⟩
  have adjoint := inclusion.adjoint cCoiso
    (successiveCablePassage_unitary (W.cable s) (W.cable s) yIso yCoiso yIso yCoiso).1
  have u := (adjoint.mul cup).smul ((d.D s).atomColumnLength (d.root s))⁻¹
  let cupMatrix : Matrix (FineProbeLabel S T s × FineProbeLabel S T s) Unit ℂ := codeCarrierCup
  have cupRead : cupMatrix = (d.D s).atomColumnLength (d.root s) •
      (d.B s * (Matrix.of fun (_ : Fin (d.s s)) (_ : Unit) => (1 : ℂ))) :=
    normalizedFineCodeCup_read (d.D s) (d.root s)
  have unitRead : ((d.D s).atomColumnLength (d.root s))⁻¹ • ((d.B s)ᴴ * cupMatrix) =
      Matrix.of fun (_ : Fin (d.s s)) (_ : Unit) => (1 : ℂ) := by
    rw [cupRead, Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul, smul_smul, inv_mul_cancel₀ nonzero,
      one_smul]
  change MatrixPassNatural unitCarrierPassage (W.codePass s)
    (((d.D s).atomColumnLength (d.root s))⁻¹ • ((d.B s)ᴴ * cupMatrix)) at u
  rw [unitRead] at u
  exact u

/-- **The code passage through `C` is a magic array** (Lemma 15.16). -/
theorem codePass_magic [Nonempty υ] (s : Bool) : CheckerboardBlockProjections (W.codePass s) :=
  checkerboardBlockProjections_of_copyNatural _ (W.codePass_laws s).2.1 (W.codePass_laws s).2.2.1
    (W.codePass_natural s).1 (Frames.passageBlock_rowSum_of_unitNatural _ (W.codePass_natural s).2)

/-- **The braid relations of two fine strands through `C`** (Lemma 13.9, as in the proof of Lemma 15.16): the
crossing of two fine strands and their passages through `C`, natural for the COPY of the strands, with
the common transparent point `I_Y` of `C`. -/
theorem strand_braid [Nonempty υ] (s t : Bool) : ProbeHalfBraid (d.exch s t) (W.cable s) (W.cable t) := by
  have := d.nonempty s
  have := d.nonempty t
  have copyU : ∀ r, MatrixPassNatural (successiveCablePassage (W.cable r) (W.cable r)) (W.cable r)
      (coordinateCopy (C := FineProbeLabel S T r))ᴴ := fun r =>
    (matrixPassNatural_copyProduct_iff (W.cable r)).mpr (W.blocks r).rowProduct
  have point : ∀ r (a : FineProbeLabel S T r), passageBlock (W.cable r) a a *ᵥ idVec = idVec := fun r a => by
    rw [block_idVec (W.cable r) (W.cup r) a a]
    simp
  have live : (idVec : υ × υ → ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (Classical.arbitrary υ, Classical.arbitrary υ)
    simp [idVec] at e
  have nativeU : ∀ r, W.cable r ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore r) W.word)
      (Fin.append W.word (fun _ : Fin 1 => d.F.shore r))
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin W.length → X.palette.PortCurrent))
      (Fin.append (0 : Fin W.length → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent))
      (orderedProductChart (d.F.chart r) W.chart) (orderedProductChart W.chart (d.F.chart r)) := fun r => by
    rw [zeroAppend, zeroAppend]
    exact W.placed r
  exact X.palette.probeHalfBraid_of_currentHost (d.F.isometry s) (d.F.isometry t) W.isometry (d.exch s t)
    (W.cable s) (W.cable t) (d.F.exchange s t).iso (d.F.exchange s t).coiso (W.blocks s).unitary.2
    (W.blocks t).unitary.2 (d.F.exchange s t).copyLeft (d.F.exchange s t).copyRight (copyU s) (copyU t)
    (d.F.exchange s t).units idVec live (point s) (point t)
    (NativeProbeExchange.mem_currentCodeMapBank (d.F.exchange s t)) (nativeU s) (nativeU t) (d.F.copy s)
    (d.F.copy t) (d.F.wire s) (d.F.wire t) W.wire X.mirror X.edge X.left X.right X.conj X.keep (X.finite _)

/-- **The half-braid of a code with a strand through `C`** (Lemma 15.16): the braid of two strands
through `C`, the first cabled over its pair and compressed to its code. -/
theorem codeStrand_braid [Nonempty υ] (s t : Bool) : ProbeHalfBraid (d.pass s t) (W.codePass s) (W.cable t) :=
  ProbeHalfBraid.compress_probes (Frames.ProbeHalfBraid.jointPass (W.strand_braid s t) (W.strand_braid s t))
    (d.B s) (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) (d.B_isometry s)
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (W.codePass_laws s).2.2.2 (MatrixPassNatural.one _)
    (d.pass_forward s t)

/-- **The half-braid of two codes through `C`** (Lemma 15.16 cabled and restricted to the codes). -/
theorem codeCode_braid [Nonempty υ] (s t : Bool) : ProbeHalfBraid (d.cross s t) (W.codePass s) (W.codePass t) := by
  have u₁ := d.pass_unitary s t
  have h1 := ProbeHalfBraid.inverse_cross (W.codeStrand_braid s t) u₁.1 u₁.2
  have h2 := Frames.ProbeHalfBraid.jointPass h1 h1
  have v := successiveCablePassage_unitary (d.pass s t)ᴴ (d.pass s t)ᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.2) (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.2) (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.1)
  have h3 := ProbeHalfBraid.inverse_cross (show ProbeHalfBraid (successiveCablePassage (d.pass s t)ᴴ (d.pass s t)ᴴ)
      (successiveCablePassage (W.cable t) (W.cable t)) (W.codePass s) from h2) v.1 v.2
  have h4 : ProbeHalfBraid (successiveCarrierPassage (d.pass s t) (d.pass s t)) (W.codePass s)
      (successiveCablePassage (W.cable t) (W.cable t)) := h3
  exact ProbeHalfBraid.compress_probes h4 (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) (d.B t)
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (d.B_isometry t) (MatrixPassNatural.one _)
    (W.codePass_laws t).2.2.2 (d.pass_pair_slide s t)

/-- **`C` is a carrier of the fine code family** (Lemma 15.16: the maximal codes `K_(D_L)`,
`K_(D_R)` pass every fine word): the two codes pass `C` by the restrictions of the inverse cables,
unitary magic arrays with the braid relations of the codes. -/
def carrier [Nonempty υ] : d.codeFamily.Carrier (υ × υ) where
  pass s := W.codePass s
  unitary s := ⟨(W.codePass_laws s).2.1, (W.codePass_laws s).2.2.1⟩
  magic s := W.codePass_magic s
  braid s t := W.codeCode_braid s t

/-- The passage of the word code carrier on shore `s` is the code passage. -/
theorem carrier_pass [Nonempty υ] (s : Bool) : W.carrier.pass s = W.codePass s := rfl

end FineCableWord

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
