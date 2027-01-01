module

public import SymPlGH.Evaluation.Odd.Fine.CodeData
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing
public import SymPlGH.Problem.NativeFine.NativeFineMixedCodeNaturality
public import SymPlGH.Problem.NativeFine.NativeFinePairedExchange
public import SymPlGH.Problem.NativeFine.NativeFineCodeInverse
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Core.RestrictedProbePassageLaw

/-!
# The passages of the fine codes (Lemma 15.16)

Lemma 15.16 (its restrictions `γ_Y : K ⊗ Y → Y ⊗ K` are
unitary and natural for the code product, unit, adjoint and cup; the code self-passage `σ` is
the restriction of `γ_(D ⊗ Dᵛ)` to `K ⊗ K`; the maximal
codes `K_(D_L)`, `K_(D_R)` pass every fine word), in the atom coordinates of the two maximal codes.

For a `FineCodeData` and fine strands `s`, `t`:

* `exch s t`: the physical passage of the strand `s` through the strand `t` (Lemma 15.16);
* `pass c p`: the passage of the code of `c` through the strand `p`, in the atom chart of the code
  (the adjoint of the compression `paid_fineMixedCodePassage`);
* `cross s t`: the passage of the code of `s` through the code of `t`: the passage of the code of
  `s` through the pair of `t`, compressed to the atom chart of `t`.

Proved here: `pass` is unitary and carried along the atom chart by the cable of the physical
crossing (`pass_forward`); the passage of a code through a pair keeps the code of that pair
(`pass_support`, from `pairedCode_support` and the transport of the code projection,
`endomorphismPassage_transports_code`); `cross` is unitary (`cross_unitary`), the compression of the
physical crossing of the two pairs (`cross_eq_compress`), and opposite crossings are adjoint
(`cross_opposite`; for one code this is the involutive self-adjoint paired exchange of the library,
`paid_selfPairedCodeExchange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- A reflection-symmetric exchange: its endomorphism cable is the successive carrier passage. -/
theorem mixedProbePassage_eq_carrierPassage {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {u : Fin a → Bool} {v : Fin b → Bool}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
    (E : NativeProbeExchange R P.field.complexEmbedding u v J K) :
    mixedProbePassage E.exchange E.exchange = successiveCarrierPassage E.exchange E.exchange := by
  have reflection : oppositeProbePassage E.exchange = E.exchange := by
    ext p q
    exact (probeExchange_reflection E.exchange E.iso E.coiso E.copyLeft E.copyRight p q).symm
  rw [mixedProbePassage, reflection, successiveCarrierPassage]

/-- The adjoint of the mixed probe passage through a native probe exchange is the successive cable
    of the adjoint exchanges. -/
theorem mixedProbePassage_adjoint_eq {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {u : Fin a → Bool} {v : Fin b → Bool}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
    (E : NativeProbeExchange R P.field.complexEmbedding u v J K) :
    (mixedProbePassage E.exchange E.exchange)ᴴ =
      successiveCablePassage E.exchangeᴴ E.exchangeᴴ := by
  rw [mixedProbePassage_eq_carrierPassage, successiveCarrierPassage_adjoint]

namespace FineCodeData

variable (d : FineCodeData X CR CL)

include d in
/-- The fine strands are nonempty. -/
theorem nonempty (j : Bool) : Nonempty (FineProbeLabel S T j) := by
  cases j
  · exact X.sLive.to_subtype
  · exact X.tLive.to_subtype

include d in
/-- The colour type of the fine codes is nonempty. -/
theorem nonempty_colour : Nonempty (Fin q ⊕ Fin q) := by
  obtain ⟨x, _⟩ := X.sLive
  exact ⟨Sum.inl x⟩

/-- The physical passage of the strand `s` through the strand `t`. -/
abbrev exch (s t : Bool) : Matrix (FineProbeLabel S T t × FineProbeLabel S T s)
    (FineProbeLabel S T s × FineProbeLabel S T t) ℂ :=
  (d.F.exchange s t).exchange

/-- The passage of the strand `p` through the code of `c`, in the atom chart of the code
(Lemma 15.16): the compression of the endomorphism cable. -/
def strandPass (p c : Bool) : Matrix (Fin (d.s c) × FineProbeLabel S T p)
    (FineProbeLabel S T p × Fin (d.s c)) ℂ :=
  restrictBetweenCurrentCharts (d.B c) (d.B c) (mixedProbePassage (d.exch p c) (d.exch p c))

/-- **The passage `γ` of the code of `c` through the strand `p`** (Lemma 15.16). -/
def pass (c p : Bool) : Matrix (FineProbeLabel S T p × Fin (d.s c)) (Fin (d.s c) × FineProbeLabel S T p) ℂ :=
  (d.strandPass p c)ᴴ

/-- **The passage `σ` of the code of `s` through the code of `t`** (Lemma 15.16): the passage of
the code of `s` through the pair of `t`, compressed to the atom chart of `t`. -/
def cross (s t : Bool) : Matrix (Fin (d.s t) × Fin (d.s s)) (Fin (d.s s) × Fin (d.s t)) ℂ :=
  restrictProbePassage (d.B t) (successiveCarrierPassage (d.pass s t) (d.pass s t))

/-- The rays of the neutral channel contour of each shore are finite. -/
theorem finite_word (c : Bool) : (ResidueBoundaryGadget.rays X.palette
    (operatorContour (neutralChannelWord (d.F.shore c)) (neutralChannelWord (d.F.shore c)))).Finite :=
  X.finite _

set_option maxHeartbeats 1000000 in
/-- The code passages are unitary and natural for the commutant isometries. -/
theorem pass_laws (c p : Bool) :
    (d.pass c p)ᴴ * d.pass c p = 1 ∧ d.pass c p * (d.pass c p)ᴴ = 1 ∧
      MatrixPassNatural (d.pass c p) (successiveCablePassage (d.exch p c)ᴴ (d.exch p c)ᴴ) (d.B c) := by
  have := d.nonempty
  obtain ⟨_, _, iso, coiso, _, back⟩ := d.F.paid_fineMixedCodePassage p c (d.D c) (d.root c) (d.one c)
    (fun a => d.sizes c a (d.root c)) (d.code c) X.mirror X.conj X.keep X.edge X.left X.right
    (d.finite_word c)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pass, strandPass, Matrix.conjTranspose_conjTranspose] using coiso
  · simpa only [pass, strandPass, Matrix.conjTranspose_conjTranspose] using iso
  · have h := back
    rw [mixedProbePassage_adjoint_eq] at h
    exact h

/-- The passages of the fine codes are unitary. -/
theorem pass_unitary (c p : Bool) :
    (d.pass c p)ᴴ * d.pass c p = 1 ∧ d.pass c p * (d.pass c p)ᴴ = 1 :=
  ⟨(d.pass_laws c p).1, (d.pass_laws c p).2.1⟩

set_option maxHeartbeats 1000000 in
/-- **The cable of the physical crossing carries the passage of a code along its chart**:
`(R ⊗ R)(B_s ⊗ 1) = (1 ⊗ B_s) γ`, with `R` the passage of the strand `s` through the strand `t`. -/
theorem pass_forward (s t : Bool) :
    MatrixPassNatural (d.pass s t) (successiveCablePassage (d.exch s t) (d.exch s t)) (d.B s) := by
  by_cases hst : s = t
  · subst hst
    have := d.nonempty
    have := d.nonempty_colour
    obtain ⟨_, _, _, _, inverse, _, reverseRead⟩ := d.F.paid_selfCodeInverse s (d.D s) (d.root s) (d.one s)
      (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
      X.keep X.edge X.left X.right (d.finite_word s)
    have eq : d.pass s s = (restrictBetweenCurrentCharts (d.B s) (d.B s)
        (successiveCarrierPassage (d.exch s s) (d.exch s s)))ᴴ := by
      rw [pass, strandPass, mixedProbePassage_eq_carrierPassage]
    rw [eq, ← inverse]
    exact reverseRead
  · have h := (d.pass_laws s t).2.2
    have adj : (d.exch t s)ᴴ = d.exch s t := by
      cases s <;> cases t
      · exact absurd rfl hst
      · change ((d.F.exchange true false).exchange)ᴴ = (d.F.exchange false true).exchange
        rw [d.back, Matrix.conjTranspose_conjTranspose]
      · change ((d.F.exchange false true).exchange)ᴴ = (d.F.exchange true false).exchange
        rw [d.back]
      · exact absurd rfl hst
    rwa [adj] at h

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.16**: the physical passage of the strand `s` through the pair of `t` keeps the code of
`t`. -/
theorem strand_transport (s t : Bool) :
    successiveCarrierPassage (d.exch s t) (d.exch s t) *
        ((1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ⊗ₖ (d.B t * (d.B t)ᴴ)) =
      ((d.B t * (d.B t)ᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ)) *
        successiveCarrierPassage (d.exch s t) (d.exch s t) := by
  have := d.nonempty
  have h := d.F.endomorphismPassage_transports_code s t (d.D t) (d.code t) X.mirror X.edge X.left X.right
    X.conj X.keep (d.finite_word t)
  rw [d.B_projection]
  simp only at h
  rwa [mixedProbePassage_eq_carrierPassage] at h

/-- **The passage of a code through a pair keeps the code of the pair** (Lemma 15.16). -/
theorem pass_support (s t : Bool) :
    successiveCarrierPassage (d.pass s t) (d.pass s t) *
        ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ (d.B t * (d.B t)ᴴ)) =
      ((d.B t * (d.B t)ᴴ) ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) *
        successiveCarrierPassage (d.pass s t) (d.pass s t) :=
  pairedCode_support (d.exch s t) (d.B s) (d.B_isometry s) (d.pass s t) (d.pass_forward s t) _
    (d.strand_transport s t)

/-- The crossings of the fine codes are unitary. -/
theorem cross_unitary (s t : Bool) :
    (d.cross s t)ᴴ * d.cross s t = 1 ∧ d.cross s t * (d.cross s t)ᴴ = 1 := by
  have u := d.pass_unitary s t
  have h := successiveCarrierPassage_unitary (d.pass s t) (d.pass s t) u.1 u.2 u.1 u.2
  exact restrictProbePassage_unitary_of_projection _ (d.B t) (d.B_isometry t) h.1 (d.pass_support s t)

/-- The blocks of the passage of a code through a pair slide along the chart of the pair. -/
theorem pass_block_slide (s t : Bool) (a b : Fin (d.s s)) :
    passageBlock (successiveCarrierPassage (d.pass s t) (d.pass s t)) a b * d.B t =
      d.B t * passageBlock (d.cross s t) a b :=
  restrictProbePassage_block_slide_of_projection _ (d.B t) (d.B_isometry t) (d.pass_support s t) a b

/-- **The crossing of two codes is the compression of the crossing of their pairs.** -/
theorem cross_eq_compress (s t : Bool) :
    d.cross s t = (d.B t ⊗ₖ d.B s)ᴴ * pairedCable (d.exch s t) * (d.B s ⊗ₖ d.B t) :=
  (pairedPassage_compress₂ (d.exch s t) (d.B s) (d.B_isometry s) (d.B t) (d.pass s t)
    (d.pass_forward s t)).symm

set_option maxHeartbeats 1000000 in
/-- The crossing of a code with itself is self-adjoint and involutive (Lemma 15.16). -/
theorem cross_self (s : Bool) : (d.cross s s)ᴴ = d.cross s s ∧ d.cross s s * d.cross s s = 1 := by
  have := d.nonempty
  have := d.nonempty_colour
  obtain ⟨_, _, _, _, inverse, _, _⟩ := d.F.paid_selfCodeInverse s (d.D s) (d.root s) (d.one s)
    (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
    X.keep X.edge X.left X.right (d.finite_word s)
  obtain ⟨_, adj, inv⟩ := d.F.paid_selfPairedCodeExchange s (d.D s) (d.root s) (d.one s)
    (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
    X.keep X.edge X.left X.right (d.finite_word s)
  have eq : d.pass s s = (restrictBetweenCurrentCharts (d.B s) (d.B s)
      (successiveCarrierPassage (d.exch s s) (d.exch s s)))ᴴ := by
    rw [pass, strandPass, mixedProbePassage_eq_carrierPassage]
  rw [cross, eq, ← inverse]
  exact ⟨adj, inv⟩

/-- **Opposite crossings of the fine codes are adjoint** (Lemma 15.16: the double passage of a code
through every word is the identity; for two different strands the passage `R_0` is `τ⁻¹`,
Lemma 15.16). -/
theorem cross_opposite (s t : Bool) : d.cross t s = (d.cross s t)ᴴ := by
  by_cases hst : s = t
  · subst hst
    exact (d.cross_self s).1.symm
  · have adj : d.exch t s = (d.exch s t)ᴴ := by
      cases s <;> cases t
      · exact absurd rfl hst
      · exact d.back
      · change (d.F.exchange false true).exchange = ((d.F.exchange true false).exchange)ᴴ
        rw [d.back, Matrix.conjTranspose_conjTranspose]
      · exact absurd rfl hst
    rw [d.cross_eq_compress t s, d.cross_eq_compress s t, adj, pairedCable_adjoint]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
