module

public import SymPlGH.Even.Direct.JunctionState
public import SymPlGH.Problem.NativePacket.NativePacketPaidTranspose

@[expose] public section

attribute [local simp] Function.swap

/-!
# The edge coupon of an edge of `E_-` as a paid state

Lemma 14.21 (the edges of `E_-` carry `k := t^(-1) J_(L,1)^* H^(o 2) J_(R,-1)`),
Lemma 14.12 (Lemma 14.13: `k = n^(1/2) B_sq`), Lemma 14.20 (Section 14: a segment of `W_(L,1)` is
composed with `B_sq^*`, segments crossed by `A_L` are padded by identity currents of `Bank_R`). On an edge of `E_-` the
column vertex sends `W_(R,-1)` and the row vertex sends `W_(L,-1)`; after the comparison of
Lemma 14.20 the edge coupon is
`n^(1/2)` times the genuine evaluation of `W` against its dual. Read on the column string of degree one (the carry of
power one padded by `Bank_L`, read flagged) and on the row string of degree one (the same carry padded by `Bank_R`), it
is
the genuine cup of the carry with the two encodings: the state `Σ_c conj(ι^L_c) ⊗ ι^R_c`.

* `padKeyR`, `paddedWordR`, `EvenTableLetters.paddedChainR`, `EvenTableLetters.paddedWriteR`: a carry padded by the
  identity currents of `Bank_R`.
* `EvenTableLetters.edgePacket`, `edgeVector`, `edgeState`, `edgeVector_apply`, `classCoordR`, `edge_stateEntry_read`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- The key of the pad of the shore R on the source path `a → b`: the identity current of `Bank_R`. -/
def padKeyR (a b : NativeSourceUnit period phasePeriod) : EntranceTableKey D period phasePeriod DL DR :=
  .inr (.inl (true, a, b))

/-- **A carry padded by the identity currents of `Bank_R`** (Lemma 14.20, `t := R`): `N_R[1 → a] ⊗ X ⊗ N_R[b → 1]`. -/
def paddedWordR (tag : RightCarryLabel period phasePeriod) : Word :=
  [(tableLetterIndex D DL DR (padKeyR D DL DR (nativeSourceOne C.large) tag.start), false),
    (tableLetterIndex D DL DR (carryKey D DL DR tag), false),
    (tableLetterIndex D DL DR (padKeyR D DL DR tag.finish (nativeSourceOne C.large)), false)]

/-- The endpoint vacuum of the first pad of the shore R. -/
def padFirstR (tag : RightCarryLabel period phasePeriod) :=
  (DR.rightIdentitySourcePath DL.control (C.source DL.control) (nativeSourceOne C.large) tag.start).2

/-- The endpoint vacuum of the last pad of the shore R. -/
def padLastR (tag : RightCarryLabel period phasePeriod) :=
  (DR.rightIdentitySourcePath DL.control (C.source DL.control) tag.finish (nativeSourceOne C.large)).2

/-- The insertion of the two vacua of the pads of the shore R beside a carry. -/
abbrev padInsertR (tag : RightCarryLabel period phasePeriod) :=
  checkerboardPacketInsert (Y := Fine) (padFirstR D DL DR C tag).vacuum (padLastR D DL DR C tag).vacuum

variable {D DL DR C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The letters of a padded word of the shore R are old letters. -/
theorem paddedWordR_old (tag : RightCarryLabel period phasePeriod) :
    ∀ a ∈ paddedWordR D DL DR C tag, a.1 ∈ E.oldLetters := by
  intro a ha
  simp only [paddedWordR, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩

/-- **A carry padded by `Bank_R` as one word packet** (Lemma 14.20). -/
def paddedChainR (tag : RightCarryLabel period phasePeriod) : E.WordPacket (paddedWordR D DL DR C tag) :=
  E.consChain (padKeyR D DL DR (nativeSourceOne C.large) tag.start) false
    (E.consChain (carryKey D DL DR tag) false
      (E.singleChain (tableLetterIndex D DL DR (padKeyR D DL DR tag.finish (nativeSourceOne C.large)), false)
        (orientedSegment D DL DR C (padKeyR D DL DR tag.finish (nativeSourceOne C.large)) false).packet
        (E.orientedCoord (padKeyR D DL DR tag.finish (nativeSourceOne C.large)) false)
        (E.orientedSegment_spec (padKeyR D DL DR tag.finish (nativeSourceOne C.large)) false).1
        (E.orientedSegment_spec (padKeyR D DL DR tag.finish (nativeSourceOne C.large)) false).2.1
        (E.orientedSegment_spec (padKeyR D DL DR tag.finish (nativeSourceOne C.large)) false).2.2.1
        (E.orientedSegment_spec (padKeyR D DL DR tag.finish (nativeSourceOne C.large)) false).2.2.2))

/-- **The encoding of a carry by the pads of the shore R, paid** (Lemma 14.20). -/
def paddedWriteR (tag : RightCarryLabel period phasePeriod) :
    (C.packetAt DL.control tag).val.cut.PaidMap (E.paddedChainR tag).packet.cut (padInsertR D DL DR C tag) :=
  (padFirstR D DL DR C tag).encloseStatePay (C.packetAt DL.control tag).val (padLastR D DL DR C tag)

/-- **The word packet of the edge coupon** (Section 14): the column string of degree one read flagged,
followed by the row string of degree one. -/
def edgePacket (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a) :
    E.WordPacket (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)) ++
      paddedWordR D DL DR C (stringLabel C divides twoPower 1)) :=
  E.appendChain (WordChain.dual (E.paddedWord_old _) (E.paddedChain _)) (E.paddedChainR _)

/-- The vector of the edge state. -/
def edgeVector (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (x : (E.paddedChain (stringLabel C divides twoPower 1)).Index ×
      (E.paddedChainR (stringLabel C divides twoPower 1)).Index) : ℂ :=
  ∑ c : Fine, star (padInsert D DL DR x.1 c) * padInsertR D DL DR C (stringLabel C divides twoPower 1) x.2 c

/-- **The edge state** (Lemmas 14.12 and 14.21): the genuine cup of the carry of power one, its dual leg
encoded by the pads of `Bank_L` (the dual of the adjoint encoding) and its other leg by the pads of `Bank_R`. -/
def edgeState (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a) :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
      ((E.paddedChain (stringLabel C divides twoPower 1)).packet.cut.dual.tensor
        (E.paddedChainR (stringLabel C divides twoPower 1)).packet.cut)
      (Matrix.of fun x (_ : Unit) => E.edgeVector divides twoPower x) := by
  let F := ((C.packetAt DL.control (stringLabel C divides twoPower 1)).val.cut.oppositeGenuineCup DL.control).series
    ((E.paddedRead (stringLabel C divides twoPower 1)).dualTranspose.tensor
      (E.paddedWriteR (stringLabel C divides twoPower 1)))
  refine F.castMatrix ?_
  ext ⟨x, y⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    pairingRow, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, edgeVector]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

/-- **The coordinates of a class vector on the row string of degree one** (Lemmas 14.12 and 14.21): `ω ⊗ e_c ⊗ ω` with
the vacua of the pads of `Bank_R`, in the coordinates of the table. -/
def classCoordR (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a) (c : Fine) :
    WordAssign E.dim (paddedWordR D DL DR C (stringLabel C divides twoPower 1)) → ℂ :=
  (E.paddedChainR (stringLabel C divides twoPower 1)).coord *ᵥ
    fun x => padInsertR D DL DR C (stringLabel C divides twoPower 1) x c

/-- **The edge state in the coordinates of the table** (Lemmas 14.12 and 14.21): at the reversed assignment of the
column string and the assignment of the row string, the compressed edge state is its payment times
`Σ_c conj(u_c) u^R_c`. -/
theorem edge_stateEntry_read (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (t₀ : WordAssign E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))))
    (t₁ : WordAssign E.dim (paddedWordR D DL DR C (stringLabel C divides twoPower 1))) :
    E.K.complexEmbedding ((E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower)
      (WordAssign.toList _ ((assignAppend _ _).symm (t₀, t₁)))) =
      (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
          (E.edgePacket divides twoPower).packet.cut (E.edgeState divides twoPower).scale *
        ∑ c : Fine, star (E.classCoord divides twoPower 1 c (WordAssign.dualEquiv _ t₀)) *
          E.classCoordR divides twoPower c t₁ := by
  rw [WordChain.stateEntry_read]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  change ∑ x : (E.paddedChain (stringLabel C divides twoPower 1)).Index ×
      (E.paddedChainR (stringLabel C divides twoPower 1)).Index,
      ((WordChain.dual (E.paddedWord_old _) (E.paddedChain _)).coord ⊗ₖ
        (E.paddedChainR (stringLabel C divides twoPower 1)).coord)
        ((assignAppend _ _) ((assignAppend _ _).symm (t₀, t₁))) x * E.edgeVector divides twoPower x = _
  simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, WordChain.dual_coord, Fintype.sum_prod_type,
    edgeVector, classCoord, classCoordR, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)))
  ring

end EvenTableLetters

end SymPlGH.Record.Direct
