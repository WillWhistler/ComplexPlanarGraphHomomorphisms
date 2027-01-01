module

public import SymPlGH.Even.Support.CurrentMoves
public import SymPlGH.Even.Support.CarryWords
public import SymPlGH.Even.Support.BankLawProduct
public import SymPlGH.Even.Support.BankOne
public import SymPlGH.Even.Direct.EntranceLetters
public import SymPlGH.Decision.Even.Bound.Params

@[expose] public section

attribute [local simp] Function.swap

/-!
# The normal form of a word of carries and bank currents

See Theorem 42.2.

The generators are the letter keys of an even datum (`EntranceLetterKey`): the carries of the right entrance
carriers by label and the currents of the two banks, each read as the cut of its packet (`genObj`). The packet of
every generator has a physical passage of each shore, so every current passes every generator to the left within
its bank (`currentMove_dominated`). Pushing the currents of the shore L to the far left and then the currents of
the shore R to the left of the carries puts every word in the normal form `(currents L)(currents R)(carries)`
(`exists_genNormalForm`). Step 2 for the two banks (`exists_shoreFamily`) and Step 1 for the carries
(`exists_carryWordDomination_dims`) then dominate every word of generators by one finite family
(`exists_genDomination`). With the dimensions of Section 42 (frames at most `q!`, currents and carries at
most `q`), the family of one bank has total dimension at most `q! ∑_{j ≤ q} (n q)^j` (`exists_shoreFamily_dims`)
and the family of all generators at most `nameBound q period nL nR` (`exists_genDomination_dims`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

section Shore

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

/-- The shore letter has the block count of the split as its dimension. -/
theorem card_shoreLetter (x : B.Label) : Fintype.card (shoreLetter D B x).X = C₀.split.blockCount :=
  Fintype.card_fin _

/-- **Every word of currents of one bank is dominated by one finite family of total dimension at most
`q! ∑_{j ≤ q} (n q)^j`** (Section 42), `q` the colours of the shore and `n` the currents of the bank: the
regular frame of the code (dimension at most `r!`, `r ≤ q` atoms) against the words of at most `r` currents (each of
dimension `r`) when the code has `r ≥ 2` atoms, the unit when it has one atom. -/
theorem exists_shoreFamily_dims {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}
    (root : D.presentation.field.K)
    (rootRead : D.presentation.field.complexEmbedding root = C₀.codeAtomLength B.root)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (probe : CheckerboardEncoderControl D.residuePalette oppositeSide oppositeColour
      D.presentation.field.complexEmbedding)
    (src : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
      D.presentation.field.complexEmbedding) :
    ∃ (β : Type) (_ : Fintype β) (F : β → NativeObject D.residuePalette),
      ∑ b, Fintype.card (F b).X ≤ Decision.Even.Bound.shoreBound (Fintype.card I) (Nat.card B.Label) ∧
      ∀ w : List B.Label, Dominated (wordObj (shoreLetter D B) w) F := by
  classical
  have : Finite B.Label := ActualCurrentBank.finite B.finiteHost
  let _ : Fintype B.Label := Fintype.ofFinite _
  have hr := Decision.Even.Bound.blockCount_le C₀
  have pos : 0 < Fintype.card (Fin C₀.split.blockCount) := Fintype.card_pos_iff.2 ⟨B.root⟩
  by_cases one : Fintype.card (Fin C₀.split.blockCount) = 1
  · refine ⟨Unit, inferInstance, fun _ => unitObj D.residuePalette, ?_, fun w => shoreDomination_one D B one w⟩
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Decision.Even.Bound.one_le_shoreBound _ _
  · have full : Fintype.card (Fin C₀.split.blockCount) =
        (Fintype.card (Fin C₀.split.blockCount) - 2) + 2 := by
      omega
    obtain ⟨O⟩ := exists_shoreCode D B root rootRead finite
    set s := Fintype.card (Fin C₀.split.blockCount) - 2 with hs
    let K := (O.placed s full).regularFrame
    have hK : ∀ w : List B.Label, Dominated (wordObj (shoreLetter D B) w)
        (fun v : {v : List B.Label // v.length ≤ s + 2} => K.tensor (wordObj (shoreLetter D B) v.1)) :=
      fun w => O.dominated finite s full (O.moveLaws probe src finite) w
    let F : (Σ j : Fin (s + 3), (Fin j → B.Label)) → NativeObject D.residuePalette :=
      fun b => K.tensor (wordObj (shoreLetter D B) (List.ofFn b.2))
    refine ⟨_, inferInstance, F, ?_, fun w => (hK w).trans fun v =>
      Dominated.single ⟨⟨v.1.length, Nat.lt_succ_of_le v.2⟩, v.1.get⟩ (by simp only [F, List.ofFn_get])⟩
    have hK' : Fintype.card K.X ≤ (s + 2).factorial := Decision.Even.Bound.card_regularFrame_le (O.placed s full)
    have hs2 : s + 2 = C₀.split.blockCount := by
      rw [Fintype.card_fin] at full; omega
    calc ∑ b, Fintype.card (F b).X
        ≤ Fintype.card K.X * ∑ j ∈ Finset.range (s + 3), (Fintype.card B.Label * C₀.split.blockCount) ^ j :=
          Decision.Even.Bound.sum_card_words_le K (shoreLetter D B) C₀.split.blockCount (s + 3)
            fun x => (card_shoreLetter D B x).le
      _ ≤ Decision.Even.Bound.shoreBound C₀.split.blockCount (Nat.card B.Label) := by
          unfold Decision.Even.Bound.shoreBound
          rw [Nat.card_eq_fintype_card, show s + 3 = C₀.split.blockCount + 1 by omega, ← hs2]
          exact Nat.mul_le_mul_right _ hK'
      _ ≤ Decision.Even.Bound.shoreBound (Fintype.card I) (Nat.card B.Label) :=
          Decision.Even.Bound.shoreBound_mono hr le_rfl

end Shore

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The object of a generator** (Section 14): the cut of the packet of a letter key, a carry of the right
entrance carriers or a current of a bank. -/
abbrev genObj (g : EntranceLetterKey D period phasePeriod DL DR) : NativeObject D.residuePalette :=
  ofCut (entranceSegment D DL DR C g).packet.cut

/-- A current of the bank L is the cut of its label. -/
theorem genObj_left (x : DL.Label) : genObj C (Sum.inr (Sum.inl x)) = shoreLetter D DL x := rfl

/-- A current of the bank R is the cut of its label. -/
theorem genObj_right (y : DR.Label) : genObj (DL := DL) C (Sum.inr (Sum.inr y)) = shoreLetter D DR y := rfl

/-- A carry is the carry of its power. -/
theorem genObj_carry (t : RightCarryLabel period phasePeriod) :
    genObj (DL := DL) C (Sum.inl t) = carryObj C t.power := by
  change ofCut (C.packetAt DL.control t).val.cut = ofCut (C.cut t.power)
  rw [(C.packetAt DL.control t).property]

/-- **A current of the bank L passes every generator to the left** (Section 14), through the passage of the shore L
of the packet of the generator. -/
theorem genMoveLeft (g : EntranceLetterKey D period phasePeriod DL DR) (x : DL.Label) :
    ∃ x' : DL.Label, Dominated (wordObj (genObj C) [g, Sum.inr (Sum.inl x)])
      (fun _ : Unit => wordObj (genObj C) [Sum.inr (Sum.inl x'), g]) := by
  obtain ⟨x', h⟩ := currentMove_dominated D DL (entranceSegment D DL DR C g).packet.cut
    (entranceSegment D DL DR C g).packet.left x
  exact ⟨x', pairWord_dominated (MirrorData.ofControl DR.control) (genObj C) h⟩

/-- **A current of the bank R passes every generator to the left** (Section 14), through the passage of the shore R
of the packet of the generator. -/
theorem genMoveRight (g : EntranceLetterKey D period phasePeriod DL DR) (y : DR.Label) :
    ∃ y' : DR.Label, Dominated (wordObj (genObj C) [g, Sum.inr (Sum.inr y)])
      (fun _ : Unit => wordObj (genObj C) [Sum.inr (Sum.inr y'), g]) := by
  obtain ⟨y', h⟩ := currentMove_dominated D DR (entranceSegment D DL DR C g).packet.cut
    (entranceSegment D DL DR C g).packet.right y
  exact ⟨y', pairWord_dominated (MirrorData.ofControl DR.control) (genObj C) h⟩

/-- **The normal form of a word of generators** (Theorem 42.2): every word is dominated by a word
`(currents L)(currents R)(carries)`. -/
theorem exists_genNormalForm : ∀ w : List (EntranceLetterKey D period phasePeriod DL DR),
    ∃ (a : List DL.Label) (b : List DR.Label) (c : List (RightCarryLabel period phasePeriod)),
      Dominated (wordObj (genObj C) w) (fun _ : Unit => wordObj (genObj C)
        (a.map (fun x => Sum.inr (Sum.inl x)) ++ (b.map (fun y => Sum.inr (Sum.inr y)) ++ c.map Sum.inl)))
  | [] => ⟨[], [], [], Dominated.single () rfl⟩
  | g :: w => by
    let Mi := MirrorData.ofControl DR.control
    obtain ⟨a, b, c, h⟩ := exists_genNormalForm w
    set aL := a.map (fun x => (Sum.inr (Sum.inl x) : EntranceLetterKey D period phasePeriod DL DR))
    set bR := b.map (fun y => (Sum.inr (Sum.inr y) : EntranceLetterKey D period phasePeriod DL DR))
    set cC := c.map (Sum.inl : RightCarryLabel period phasePeriod → EntranceLetterKey D period phasePeriod DL DR)
    have h1 : Dominated (wordObj (genObj C) (g :: w)) (fun _ : Unit => wordObj (genObj C) (g :: (aL ++ (bR ++ cC)))) := by
      have := Dominated.in_context Mi (genObj C) [g] [] h
      simpa only [List.append_nil, List.singleton_append] using this
    rcases g with t | x | y
    · obtain ⟨a', ha⟩ := push_dominated Mi (genObj C) (fun x => Sum.inr (Sum.inl x)) (Sum.inl t)
        (genMoveLeft C (Sum.inl t)) a
      obtain ⟨b', hb⟩ := push_dominated Mi (genObj C) (fun y => Sum.inr (Sum.inr y)) (Sum.inl t)
        (genMoveRight C (Sum.inl t)) b
      refine ⟨a', b', t :: c, wordDominated_trans (genObj C) h1 ?_⟩
      have h2 := Dominated.in_context Mi (genObj C) [] (bR ++ cC) ha
      have h3 := Dominated.in_context Mi (genObj C)
        (a'.map (fun x => (Sum.inr (Sum.inl x) : EntranceLetterKey D period phasePeriod DL DR))) cC hb
      simp only [List.nil_append, List.cons_append, List.append_assoc] at h2 h3
      refine wordDominated_trans (genObj C) h2 ?_
      simpa only [List.map_cons] using h3
    · refine ⟨x :: a, b, c, ?_⟩
      simpa only [List.map_cons, List.cons_append] using h1
    · obtain ⟨a', ha⟩ := push_dominated Mi (genObj C) (fun x => Sum.inr (Sum.inl x)) (Sum.inr (Sum.inr y))
        (genMoveLeft C (Sum.inr (Sum.inr y))) a
      refine ⟨a', y :: b, c, wordDominated_trans (genObj C) h1 ?_⟩
      have h2 := Dominated.in_context Mi (genObj C) [] (bR ++ cC) ha
      simp only [List.nil_append, List.cons_append, List.append_assoc] at h2
      simpa only [List.map_cons, List.cons_append] using h2

/-- A word of currents of the bank L read as generators. -/
theorem wordObj_genLeft : ∀ a : List DL.Label,
    wordObj (genObj C) (a.map (fun x => (Sum.inr (Sum.inl x) : EntranceLetterKey D period phasePeriod DL DR))) =
      wordObj (shoreLetter D DL) a
  | [] => rfl
  | x :: a => by
    change (genObj C (Sum.inr (Sum.inl x))).tensor (wordObj (genObj C) (a.map _)) =
      (shoreLetter D DL x).tensor (wordObj (shoreLetter D DL) a)
    rw [wordObj_genLeft a, genObj_left]

/-- A word of currents of the bank R read as generators. -/
theorem wordObj_genRight : ∀ b : List DR.Label,
    wordObj (genObj C) (b.map (fun y => (Sum.inr (Sum.inr y) : EntranceLetterKey D period phasePeriod DL DR))) =
      wordObj (shoreLetter D DR) b
  | [] => rfl
  | y :: b => by
    change (genObj C (Sum.inr (Sum.inr y))).tensor (wordObj (genObj C) (b.map _)) =
      (shoreLetter D DR y).tensor (wordObj (shoreLetter D DR) b)
    rw [wordObj_genRight b, genObj_right]

/-- A word of carries read as generators is the word of their powers. -/
theorem wordObj_genCarry : ∀ c : List (RightCarryLabel period phasePeriod),
    wordObj (genObj C) (c.map (Sum.inl : RightCarryLabel period phasePeriod → EntranceLetterKey D period phasePeriod DL DR)) =
      wordObj (fun k => carryObj C k) (c.map (·.power))
  | [] => rfl
  | t :: c => by
    change (genObj C (Sum.inl t)).tensor (wordObj (genObj C) (c.map _)) =
      (carryObj C t.power).tensor (wordObj (fun k => carryObj C k) (c.map (·.power)))
    rw [wordObj_genCarry c, genObj_carry]

variable {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}

variable (DL DL') in
include DL' in
/-- **Every word of generators is dominated by one finite family of total dimension at most
`nameBound q period nL nR`** (Theorem 42.2, `w ⪯ B_L B_R B_1`, and Section 42, `dim B ≤ B_*`): the normal form
`(currents L)(currents R)(carries)`, the two banks and then the carries. -/
theorem exists_genDomination_dims (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
    (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (dRoot' : D.presentation.field.K)
    (dRead' : D.transpose.presentation.field.complexEmbedding dRoot' = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite)
    (rootL : D.presentation.field.K) (rootReadL : D.presentation.field.complexEmbedding rootL = L.codeAtomLength DL.root)
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root) :
    ∃ (β : Type) (_ : Fintype β) (F : β → NativeObject D.residuePalette),
      ∑ b, Fintype.card (F b).X ≤ Decision.Even.Bound.nameBound q period (Nat.card DL.Label) (Nat.card DR.Label) ∧
      ∀ w : List (EntranceLetterKey D period phasePeriod DL DR), Dominated (wordObj (genObj C) w) F := by
  classical
  let Mi := MirrorData.ofControl DR.control
  obtain ⟨βL, finL, FL, dimL, hL⟩ := exists_shoreFamily_dims D DL rootL rootReadL finite DR.control
    (C.source DL.control (nativeSourceOne C.large))
  obtain ⟨βR, finR, FR, dimR, hR⟩ := exists_shoreFamily_dims D DR rootR rootReadR finite DL.control
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)
  obtain ⟨FC, dimC, hC⟩ := exists_carryWordDomination_dims DL C DL' C' divides twoPower Mi name dRoot dRead
    finite dRoot' dRead' finite'
  refine ⟨βL × (βR × Fin (Decision.Even.Bound.squareGrades period)), inferInstance,
    fun z => (FL z.1).tensor ((FR z.2.1).tensor (FC z.2.2)), ?_, fun w => ?_⟩
  · rw [Fintype.card_fin] at dimL dimR
    simp only [Fintype.sum_prod_type, Fintype.card_prod]
    have bound := Nat.mul_le_mul dimL (Nat.mul_le_mul dimR dimC)
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum] at bound
    simp only [Finset.mul_sum] at bound
    unfold Decision.Even.Bound.nameBound
    exact bound.trans_eq (by ring)
  obtain ⟨a, b, c, h⟩ := exists_genNormalForm C w
  refine h.trans fun _ => ?_
  refine (dominated_append (genObj C) Mi _ _).trans fun _ => ?_
  have split := (Dominated.single (B := fun _ : Unit => wordObj (genObj C)
    (a.map (fun x => (Sum.inr (Sum.inl x) : EntranceLetterKey D period phasePeriod DL DR)))) () rfl).tensor
    (dominated_append (genObj C) Mi (b.map (fun y => (Sum.inr (Sum.inr y) : EntranceLetterKey D period phasePeriod DL DR)))
      (c.map (Sum.inl : RightCarryLabel period phasePeriod → EntranceLetterKey D period phasePeriod DL DR)))
  refine split.trans fun _ => ?_
  rw [wordObj_genLeft, wordObj_genRight, wordObj_genCarry]
  exact (hL a).tensor ((hR b).tensor (hC _))

end SymPlGH.Even.Support
