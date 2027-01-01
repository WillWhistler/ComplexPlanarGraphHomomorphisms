module

public import SymPlGH.Decision.Even.Exist.SeedData
public import SymPlGH.Even.Direct.Route.RouteTypingAt
public import SymPlGH.Even.Direct.Seed.SeedOwnerReplay

/-!
# The entrance input of the seed before the typing of the route

Lemma 14.20 and Section 14.

The completed coupons and the field decoder squares of the entrance input of the seed do not depend on the typing of
the route: they are chosen before it, and on the replay table of every typing the entrance coupons of the seed are an
entrance input (`exists_entranceInput_typed`, at the period `exists_entranceInput_typed_at_period`). The coupons of
the owner of a completed coupon are the vacua of its two currents and the coupon itself, each old at its type
(`seedOwner_oldTripleAt`), so the fixed recipes of the entrance are old coupons at their types (`EntranceInputTyped`).
At the typing of the route at its own table (`EvenTableInputs.routeTypingAt`) the seed is then typed
(`exists_seedTyped_at_period`).

* `EntranceInputTyped`, `EntranceInputTyped.entranceInput`: an entrance input whose fixed recipes are old coupons at
  their types.
* `seedOwner_triples`, `seedOwner_oldTripleAt`: the coupons of the owners of the seed.
* `exists_entranceInput_typed`, `exists_entranceInput_typed_at_period`, `exists_seedTyped_at_period`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner
  SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Typed

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]

/-- **An entrance input whose fixed recipes are old coupons at their types** (Lemmas 14.20 and 14.13
and Theorem 14.1): the
entrance coupons of `EntranceInput` whose vertex states, junctions and edge coupon are old coupons at their types,
whose decoders are at the types of the decoders of the table, their input words followed by the strand (Section 14), and
whose fixed recipes are completed owners on distinct words (Lemmas 14.20 and 14.23). -/
def EntranceInputTyped (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (fieldsOf : Bool → List (ℕ → D.presentation.field.K)) (legal : Bool → List ℕ → ℕ → Prop) (N : ℕ) : Prop :=
  ∃ (block : ℕ → ℕ → D.presentation.field.K) (field : Bool → ℕ → ℕ → D.presentation.field.K)
    (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field),
    ent.N = N ∧ (∀ s j, 1 ≤ j → j ≤ N → (ent.str s j).length ≤ 2 * N + 1) ∧
      (∀ s n, (ent.zword s n).length ≤ N + 1) ∧
      EntranceTyped (I.replayTable FD typing) ent ∧ ent.VertexStates fieldsOf legal ∧ I.FixedAtTypes ent ∧
      (∀ s n, n < ent.fieldCount s →
        (([] : Word), ent.zword s n ++ [((I.replayTable FD typing).L.strand s, false)]) ∈
          I.decoderTypes (ent.dec s n)) ∧
      ent.FixedLayout ∧ ∀ s j, 1 ≤ j → j ≤ N → ent.str s j ≠ []

end Typed

variable (E : EvenTableLetters D DL DR C) {N : ℕ}

section Owner

variable {E} (data : EntranceSeedData E N) (a : SeedCat D N → DL.Label) (b : SeedCat D N → DR.Label)

/-- **The coupons of the owner of a completed coupon** (for Lemma 14.13): the vacua of its two currents and the coupon,
each from the empty word to the word of its type. -/
theorem seedOwner_triples (c : SeedCat D N) :
    recipeTriples (seedOwner data a b c) =
      [(seedLabelB (DL := DL) b c, spellAddr 0 (entranceWordList (seedWords data a b)) 0,
          entranceAddr (seedWords data a b) c 1),
        (seedLabelA (DR := DR) a c, spellAddr 0 (entranceWordList (seedWords data a b)) 0,
          entranceAddr (seedWords data a b) c 2),
        (seedLabelC (DL := DL) (DR := DR) c, spellAddr 0 (entranceWordList (seedWords data a b)) 0,
          entranceAddr (seedWords data a b) c 4)] :=
  rfl

/-- **The coupons of the owners of the seed are old at their types** (Lemma 14.20 and Theorem 14.1): the vacuum of
each current on its flagged letter, and the completed coupon on its word. -/
theorem seedOwner_oldTripleAt (Cpl : E.CompletedCoupons (SeedCat D N))
    (hword : ∀ c, Cpl.word c = data.word c ++
      [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)])
    (c : SeedCat D N) : ∀ t ∈ recipeTriples (seedOwner data a b c),
      (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).OldTripleAt (seedWordProgram data a b) t := by
  intro t ht
  rw [seedOwner_triples] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have he := entranceEmpty_word (seedWords data a b)
  have hw := seedWordProgram_word data a b c
  rcases ht with rfl | rfl | rfl
  · refine And.intro ((TableLabel.mem_numbersWhere _ _).mpr ⟨TableLabel.vacuum true (b c), rfl, rfl⟩) ?_
    show ((seedWordProgram data a b).word (spellAddr 0 (entranceWordList (seedWords data a b)) 0),
      (seedWordProgram data a b).word (entranceAddr (seedWords data a b) c 1)) = _
    rw [he, hw]
    exact (EvenTableInputs.couponType_vacuum (I := EvenTableInputs.ofData E Cpl data.dd E.tableTransport) true
      (b c)).symm
  · refine And.intro ((TableLabel.mem_numbersWhere _ _).mpr ⟨TableLabel.vacuum false (a c), rfl, rfl⟩) ?_
    show ((seedWordProgram data a b).word (spellAddr 0 (entranceWordList (seedWords data a b)) 0),
      (seedWordProgram data a b).word (entranceAddr (seedWords data a b) c 2)) = _
    rw [he, hw]
    exact (EvenTableInputs.couponType_vacuum (I := EvenTableInputs.ofData E Cpl data.dd E.tableTransport) false
      (a c)).symm
  · refine And.intro ((TableLabel.mem_numbersWhere _ _).mpr ⟨TableLabel.completed c, rfl, rfl⟩) ?_
    show ((seedWordProgram data a b).word (spellAddr 0 (entranceWordList (seedWords data a b)) 0),
      (seedWordProgram data a b).word (entranceAddr (seedWords data a b) c 4)) = _
    rw [he, hw]
    refine Eq.trans ?_ (EvenTableInputs.couponType_completed
      (I := EvenTableInputs.ofData E Cpl data.dd E.tableTransport) c).symm
    rw [EvenTableInputs.ofData_Cpl, hword]
    rfl

end Owner

/-- **The entrance input of the seed before the typing of the route** (for Lemma 14.13): the
completed coupons of the states of the seed, divided by their completion scales and their constants, and the field
decoder squares of the normalized vertex states are chosen before the typing of the route; on the replay table of
every typing the field decoders are actual and the entrance coupons of the seed are an entrance input with the `N`
grades of the seed whose fixed recipes are old coupons at their types. -/
theorem exists_entranceInput_typed (data : EntranceSeedData E N) (hdvd : ∀ s, framedOrder D s ∣ N)
    (hstr : ∀ s j, 1 ≤ j → j ≤ N → (data.str s j).length ≤ 2 * N + 1)
    (hdd : ∀ s m, (data.dd s m).word.length ≤ N + 1) (hne : ∀ s j, data.str s j ≠ []) :
    ∃ (Cpl : E.CompletedCoupons (SeedCat D N))
      (FD : (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).FieldDecoderSquares), ∀ typing : RouteTyping,
      (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).FieldDecodersActual FD typing ∧
      EntranceInputTyped (EvenTableInputs.ofData E Cpl data.dd E.tableTransport) FD typing (framedFieldsOf D)
        (framedLegal D) N := by
  obtain ⟨Cpl₀, a, b, σ, hword, hσ, law⟩ := E.exists_completedCoupons data.word data.old data.packet data.vector
    data.state
  choose κj hκj jnLaw using data.jnValue
  choose κv hκv vxLaw using data.vxValue
  obtain ⟨κe, hκe, edgeLaw⟩ := data.edgeValue
  let κ : SeedCat D N → E.K.K := fun c => match c with
    | .inl (s, j) => κj s j
    | .inr (.inl ⟨s, m⟩) => κv s m
    | .inr (.inr _) => κe
  have hκ : ∀ c, κ c ≠ 0 := by
    rintro (⟨s, j⟩ | ⟨s, m⟩ | ⟨⟩)
    · exact hκj s j
    · exact hκv s m
    · exact hκe
  let τ : SeedCat D N → E.K.K := fun c => (σ c * κ c)⁻¹
  have hτ : ∀ c, τ c ≠ 0 := fun c => inv_ne_zero (mul_ne_zero (hσ c) (hκ c))
  have hscale : ∀ c, τ c * σ c * κ c = 1 := fun c => by
    simp only [τ]
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hσ c) (hκ c))]
  set I := EvenTableInputs.ofData E (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport with hI
  have FD : I.FieldDecoderSquares :=
    I.fieldDecoderSquares_of_data data.dd (fun _ _ => rfl) (fun _ _ => rfl) data.own data.oppR data.oppL
  have key : ∀ c, ∀ t ∈ recipeTriples (seedOwner data a b c), I.OldTripleAt (seedWordProgram data a b) t :=
    seedOwner_oldTripleAt data a b (rescaleCoupons Cpl₀ τ hτ) hword
  refine ⟨rescaleCoupons Cpl₀ τ hτ, FD, fun typing => ⟨I.fieldDecodersActual_of_data FD typing data.dd
    (fun _ _ => rfl) (fun _ _ => rfl) (data.placed _ FD typing), framedBlock D, fun s => normalField D N s,
    seedEntrance data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw, rfl, hstr, fun s n => ?_,
    seedEntrance_typed data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw,
    vertexStates_of_normal D N _ rfl rfl hdvd (fun _ => rfl) (fun _ _ _ => rfl),
    ⟨fun s n _ t ht => ?_, fun s j _ _ t ht => key _ t ht, fun t ht => key _ t ht⟩, fun s n hn => ?_, ?_,
    fun s j _ _ => hne s j⟩⟩
  · change (if h : n < normalCount D N s then WordNode.dualWord (data.dd s (normalAt D N s n h)).word
      else []).length ≤ N + 1
    split_ifs with h
    · rw [length_dualWord]
      exact hdd s _
    · simp
  · change t ∈ recipeTriples (if h : n < normalCount D N s then seedOwner data a b (.inr (.inl ⟨s, normalAt D N s n h⟩))
      else seedOwner data a b (.inr (.inr ()))) at ht
    split at ht
    · exact key _ t ht
    · exact key _ t ht
  · -- the field decoder of the state of the entry at the dual of its word followed by the strand
    have hn' : n < normalCount D N s := hn
    change (([] : Word), (if h : n < normalCount D N s then WordNode.dualWord (data.dd s (normalAt D N s n h)).word
        else []) ++ [((I.replayTable FD typing).L.strand s, false)]) ∈
      I.decoderTypes (if h : n < normalCount D N s then
        TableLabel.number
          (TableLabel.fieldDecoder (Bank := TableBank DL DR) (Cat := SeedCat D N) s (normalAt D N s n h))
      else TableLabel.number (TableLabel.unitDecoder (Bank := TableBank DL DR) (St := NormalState D N)
        (Cat := SeedCat D N) s))
    simp only [hn', dite_true]
    rw [I.decoderTypes_fieldDecoder]
    cases s <;> exact List.mem_singleton_self _
  · -- the fixed recipes are owners of completed coupons
    rintro r (⟨s, n, -, rfl⟩ | ⟨s, j, -, -, rfl⟩ | rfl)
    · change ∃ lb la lc e₀ xB xA xc w xV : ℕ,
        (if h : n < normalCount D N s then seedOwner data a b (.inr (.inl ⟨s, normalAt D N s n h⟩))
          else seedOwner data a b (.inr (.inr ()))) = completedOwner lb la lc e₀ xB xA xc w xV w ∧
          [xB, xA, xc, w, xV].Nodup
      split
      · exact entranceOwner_layout _ _ _ _ _
      · exact entranceOwner_layout _ _ _ _ _
    · exact entranceOwner_layout _ _ _ _ _
    · exact entranceOwner_layout _ _ _ _ _

section Period

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

include divides twoPower in
/-- **The entrance input at the period before the typing of the route** (Lemmas 14.20 and 14.13 and Theorem 14.1): the
completed coupons and field decoder squares of the seed at the period are chosen before the typing; on the replay
table of every typing the field decoders are actual and the entrance coupons are an entrance input with the period as
their number of grades, whose vertex states are the normalized states of the framed datum and whose fixed recipes are
old coupons at their types. -/
theorem exists_entranceInput_typed_at_period :
    ∃ (dd : ∀ s, NormalState D period s → E.FieldDecoderDatum) (Cpl : E.CompletedCoupons (SeedCat D period))
      (FD : (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecoderSquares), ∀ typing : RouteTyping,
      (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecodersActual FD typing ∧
      EntranceInputTyped (EvenTableInputs.ofData E Cpl dd E.tableTransport) FD typing (framedFieldsOf D)
        (framedLegal D) period := by
  classical
  obtain ⟨leftFine⟩ := nonempty_leftCharts (C := C) 2
  have leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q :=
    fun k => Classical.choice (nonempty_leftCharts (C := C) (2 * k))
  obtain ⟨data, hstr, hdd, -, hne⟩ := exists_entranceSeedData E divides twoPower leftFine leftCoarse
  have hdvd : ∀ s, framedOrder D s ∣ period := fun s => match s with
    | true => C.rightDivides
    | false => C.leftDivides
  obtain ⟨Cpl, FD, h⟩ := exists_entranceInput_typed E data hdvd hstr hdd hne
  exact ⟨data.dd, Cpl, FD, h⟩

end Period

end SymPlGH.Decision.Even.Exist
