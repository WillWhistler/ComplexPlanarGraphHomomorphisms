module

public import SymPlGH.Even.Direct.Even.EvenReplayDecoders
public import SymPlGH.Even.Direct.Even.EvenIslandCompletion

/-!
# The replay table of an even datum

Theorem 14.1 (the replay table, its letters, passages and coupons),
Lemmas 14.13 and 14.20 (Section 14), Section 14 (Section 14), Lemma 14.7 (Section 14: the decoder
squares), Lemma 14.24 (Section 14). The coupon table of `EvenTableInputs` with the letters, the passages, the codes
and the host passage of `EvenTableLetters` is a replay table (`EvenTableInputs.replayTable`): the physical letters and
coupons are `tablePhysicalLabels`, the strips and the transport the labels `3`, `4`, `5`, every other label is
numbered from `6` (`TableLabel.number`), the vacua, decoders and charts are the numbers of their labels. It carries
the coupon table of the inputs (`EvenTableInputs.replayTable_fit`) and so the island completion of each shore.

* `EvenTableInputs.replayTable`, `replayTable_fit`, `replayTable_islandCompletion`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

omit [Nonempty (Fin q)] in
/-- Every number of the filtered labels is at least six. -/
theorem six_le_of_mem {p : TableLabel (TableBank DL DR) St Cat → Bool} {x : ℕ}
    (hx : x ∈ TableLabel.numbersWhere p) : 6 ≤ x := by
  obtain ⟨l, -, rfl⟩ := (TableLabel.mem_numbersWhere _ x).mp hx
  exact TableLabel.six_le_number l

omit [Nonempty (Fin q)] [∀ s, Fintype (St s)] [Fintype Cat] in
/-- Decoder labels are not old. -/
theorem decoder_not_old {s : Bool} (l : TableLabel (TableBank DL DR) St Cat) (h : l.IsDecoder s = true) :
    l.IsOld = false := by
  cases l <;> simp_all [TableLabel.IsDecoder, TableLabel.IsOld]

omit [Nonempty (Fin q)] [∀ s, Fintype (St s)] [Fintype Cat] in
/-- Chart labels are not old. -/
theorem chart_not_old {s : Bool} (l : TableLabel (TableBank DL DR) St Cat) (h : l.isChart s = true) :
    l.IsOld = false := by
  cases l <;> simp_all [TableLabel.isChart, TableLabel.IsOld]

omit [Nonempty (Fin q)] [∀ s, Fintype (St s)] [Fintype Cat] in
/-- Chart labels are not decoders. -/
theorem chart_not_decoder {s : Bool} (s' : Bool) (l : TableLabel (TableBank DL DR) St Cat) (h : l.isChart s = true) :
    l.IsDecoder s' = false := by
  cases l <;> simp_all [TableLabel.isChart, TableLabel.IsDecoder]

/-- **The replay table of an even datum** (for Lemma 14.13): the coupon table of the inputs on the
letters, passages, codes and host passage of the table letters, with the decoder squares of the field decoders and
the typing data of the route. -/
def replayTable (FD : I.FieldDecoderSquares) (typing : RouteTyping) : ReplayTable E.K.K where
  q := q
  L := tablePhysicalLabels E.letterCount
  distinct := tablePhysicalLabels_distinct _
  H := E.H
  hadamard := E.hadamard
  q_nonzero := E.q_nonzero
  old := ⟨E.dim, I.tableCoupon⟩
  oldLetters := E.oldLetters
  oldLabels := TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat)
  pass := E.pass
  codes := 2
  reader := EvenTableLetters.reader (D := D) (DL := DL) (DR := DR) (C := C)
  codeSize := E.codeSize
  codePass := E.codePass
  vacua := TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat)
  localLabels := []
  completion := id
  vacuaOld := by
    intro s l hl
    obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
    refine (TableLabel.mem_numbersWhere _ _).mpr ⟨x, ?_, rfl⟩
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [TableLabel.isVacuum, TableLabel.IsOld]
  localOld := fun _ h => absurd h List.not_mem_nil
  completionOld := fun _ h => absurd h List.not_mem_nil
  physicalLetters := by
    simp only [tablePhysicalLabels, EvenTableLetters.oldLetters, EvenTableLetters.letterCount, List.mem_range]
    omega
  physicalLabels := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · have := six_le_of_mem h; simp [tablePhysicalLabels] at this
  strip := tableStrip
  stripDistinct := by
    refine ⟨by simp [tableStrip], fun s => ⟨?_, ?_, ?_, fun h => ?_⟩⟩
    · cases s <;> simp [tableStrip, tablePhysicalLabels]
    · cases s <;> simp [tableStrip, tablePhysicalLabels]
    · cases s <;> simp [tableStrip, tablePhysicalLabels]
    · have := six_le_of_mem h; cases s <;> simp [tableStrip] at this
  decoders := TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat)
  decodersApart := by
    intro s l hl
    have h6 := six_le_of_mem hl
    refine ⟨TableLabel.not_mem_numbersWhere_of decoder_not_old hl, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [tablePhysicalLabels, tableStrip, ne_eq, ite_true, ite_false, Bool.false_eq_true]; omega
  transportLabel := tableTransportLabel
  transportApart := by
    refine ⟨fun h => ?_, by simp [tableTransportLabel, tablePhysicalLabels], by simp [tableTransportLabel, tablePhysicalLabels],
      by simp [tableTransportLabel, tablePhysicalLabels], fun s => ⟨by cases s <;> simp [tableTransportLabel, tableStrip],
      fun h => ?_⟩⟩
    · have := six_le_of_mem h; simp [tableTransportLabel] at this
    · have := six_le_of_mem h; simp [tableTransportLabel] at this
  charts := TableLabel.chartList (Bank := TableBank DL DR) (St := St) (Cat := Cat)
  chartsApart := by
    intro s l hl
    have h6 := six_le_of_mem hl
    refine ⟨TableLabel.not_mem_numbersWhere_of chart_not_old hl, ?_, ?_, ?_, fun s' => ⟨?_,
      TableLabel.not_mem_numbersWhere_of (chart_not_decoder s') hl⟩, ?_⟩
    all_goals (try cases s') <;> simp only [tablePhysicalLabels, tableStrip, tableTransportLabel, ne_eq, ite_true,
      ite_false, Bool.false_eq_true] <;> omega
  magic := E.magic
  codeMagic := fun c _ => E.codeMagic c
  mate := E.mate
  codeMate := fun c _ x hx => E.codeMate c x hx
  couponNatural := fun l hl _ hv W _ s => I.tableCoupon_natural l hl hv W s
  vacuumNatural := fun s l hl W _ => I.tableCoupon_vacuumNatural s l hl W
  hostBlock := E.hostBlock
  letterPath := E.letterPath
  hostUnit := E.hostUnit
  hostProduct := E.hostProduct
  hostReadsP := E.hostReadsP
  hostReadsQ := E.hostReadsQ
  hostPass := I.hostPassLabel
  hostPassApart := by
    have notNum : ∀ p : TableLabel (TableBank DL DR) St Cat → Bool, I.hostPassLabel ∉ TableLabel.numbersWhere p :=
      fun p h => by
        obtain ⟨x, -, hx⟩ := (TableLabel.mem_numbersWhere _ _).mp h
        exact I.number_ne_hostPassLabel x hx
    have six := I.six_le_hostPassLabel
    refine ⟨notNum _, ?_, ?_, ?_, ?_, fun s => ⟨?_, notNum _, notNum _⟩⟩
    · simp only [tablePhysicalLabels]; omega
    · simp only [tablePhysicalLabels]; omega
    · simp only [tablePhysicalLabels]; omega
    · simp only [tableTransportLabel]; omega
    · cases s <;> simp only [tableStrip, ite_true, ite_false, Bool.false_eq_true] <;> omega
  hostPassCoupon := fun V o => by
    change I.tableCoupon I.hostPassLabel [] V o [] = _
    rw [I.tableCoupon_hostPass]
  ownSquare := by
    intro s l hl Z _ i j hi hj z vz
    have e := I.tableCoupon_ownSquare FD s l hl Z i j hi hj z vz
    have hst : (if s then (tablePhysicalLabels E.letterCount).strandR else (tablePhysicalLabels E.letterCount).strandL)
        = E.strandLetter s := by cases s <;> rfl
    simp only [hst]
    rw [e]
    split_ifs with h
    · subst h; rfl
    · rfl
  oppositeSquareR := by
    intro l hl W _ y f c hy hf hc w vw
    change ∑ x : Fin q, star (crossingEntry E.H y x.val f c) *
        I.tableCoupon l [] (W ++ [(E.strandLetter true, false)]) (w ++ [x.val]) [] =
      sumOver E.dim W (fun w' => wordBlock q (E.pass false) W y c w w' *
        I.tableCoupon l [] (W ++ [(E.strandLetter true, false)]) (w' ++ [f]) [])
    rw [I.tableCoupon_oppositeSquareR FD l hl W y c f hy hc hf w vw]
    exact sumOver_congr _ _ fun _ _ => mul_comm _ _
  oppositeSquareL := by
    intro l hl Z _ y f c hy hf hc z vz
    change ∑ x : Fin q, crossingEntry E.H f c y x.val *
        I.tableCoupon l [] (Z ++ [(E.strandLetter false, false)]) (z ++ [x.val]) [] =
      sumOver E.dim Z (fun z' => wordBlock q (E.pass true) Z y c z z' *
        I.tableCoupon l [] (Z ++ [(E.strandLetter false, false)]) (z' ++ [f]) [])
    rw [I.tableCoupon_oppositeSquareL FD l hl Z y f c hy hf hc z vz]
    exact sumOver_congr _ _ fun _ _ => mul_comm _ _
  islandUnit := fun a => I.islandLabelAt (I.shoreBit a)
  islandDup := fun a => I.islandLabelAt (2 + I.shoreBit a)
  islandStrip := fun a => I.islandLabelAt (4 + I.shoreBit a)
  islandLeaf := fun a => I.islandLabelAt (6 + I.shoreBit a)
  islandClose := fun a ch => I.islandLabelAt (8 + 2 * ch + I.shoreBit a)
  islandApart := by
    intro a ch l hl
    have big : I.hostPassLabel < l := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp only [islandLabelAt] <;> omega
    have notNum : ∀ p : TableLabel (TableBank DL DR) St Cat → Bool, l ∉ TableLabel.numbersWhere p := fun p h => by
      obtain ⟨x, -, hx⟩ := (TableLabel.mem_numbersWhere _ _).mp h
      have := I.number_lt_hostPassLabel x
      omega
    have six := I.six_le_hostPassLabel
    refine ⟨notNum _, ?_, ?_, ?_, ?_, by omega, fun s => ⟨?_, notNum _, notNum _⟩⟩
    · simp only [tablePhysicalLabels]; omega
    · simp only [tablePhysicalLabels]; omega
    · simp only [tablePhysicalLabels]; omega
    · simp only [tableTransportLabel]; omega
    · cases s <;> simp only [tableStrip, ite_true, ite_false, Bool.false_eq_true] <;> omega
  islandUnitEntry := by
    intro s z x z' c x'
    show I.tableCoupon (I.islandLabelAt (I.shoreBit (E.strandLetter s))) _ _ _ _ = _
    rw [I.shoreBit_strandLetter,I.tableCoupon_islandLabelAt]
    cases s <;> simp [islandEntry]
  islandDupEntry := by
    intro s z c x z₁ c₁ x₁ z₂ c₂ x₂
    show I.tableCoupon (I.islandLabelAt (2 + I.shoreBit (E.strandLetter s))) _ _ _ _ = _
    rw [I.shoreBit_strandLetter,I.tableCoupon_islandLabelAt]
    cases s <;> simp [islandEntry]
  islandStripEntry := by
    intro s Y z c x z' c' x' yo yo' _ _ _ _ _ _ vyo _
    show I.tableCoupon (I.islandLabelAt (4 + I.shoreBit (E.strandLetter s))) _ _ _ _ = _
    rw [I.shoreBit_strandLetter,I.tableCoupon_islandLabelAt]
    have ly : yo.length = Y.length := valid_length vyo
    obtain ⟨g0,g1,g2,gt,gd⟩ := getD_rails yo z' c' x' yo'
    rw [ly] at g0 g1 g2 gt gd
    cases s <;> simp only [islandEntry,islandStripWord_eq,g0,g1,g2,gt,gd,Nat.reduceAdd,Nat.reduceLT,
      Nat.reduceMod,Bool.false_eq_true,ite_true,ite_false,decide_true,List.getD_cons_zero,
      List.getD_cons_succ] <;> rfl
  islandLeafEntry := by
    intro s Z z x r w _ _ _ vw
    show I.tableCoupon (I.islandLabelAt (6 + I.shoreBit (E.strandLetter s))) _ _ _ _ = _
    rw [I.shoreBit_strandLetter,I.tableCoupon_islandLabelAt]
    have lw : w.length = Z.length := valid_length vw
    have hx : ([z] ++ (w ++ [x])).getD (Z.length + 1) 0 = x := by
      rw [← lw]; simp [List.getD_eq_getElem?_getD]
    have hw : (([z] ++ (w ++ [x])).drop 1).take Z.length = w := by
      rw [← lw]; simp
    have h2 : ¬ (6 + (if s then 1 else 0) < 2) := by cases s <;> simp
    have h4 : ¬ (6 + (if s then 1 else 0) < 4) := by cases s <;> simp
    have h6 : ¬ (6 + (if s then 1 else 0) < 6) := by cases s <;> simp
    have h8 : 6 + (if s then 1 else 0) < 8 := by cases s <;> simp
    have hp : decide ((6 + (if s then 1 else 0)) % 2 = 1) = s := by cases s <;> rfl
    unfold islandEntry
    simp only [h2,h4,h6,h8,↓reduceIte,hp]
    rw [hx,hw]
    rfl
  islandCloseEntry := by
    intro s N ch hch tt z x
    show I.tableCoupon (I.islandLabelAt (8 + 2 * ch + I.shoreBit (E.strandLetter s))) _ _ _ _ =
      I.tableCoupon ch _ _ _ _
    rw [I.shoreBit_strandLetter,I.tableCoupon_islandLabelAt]
    obtain ⟨y, -, hy⟩ := (TableLabel.mem_numbersWhere _ _).mp hch
    have e8 : (8 + 2 * ch + (if s then 1 else 0) - 8) / 2 = ch := by
      cases s
      · show (8 + 2 * ch + 0 - 8) / 2 = ch
        omega
      · show (8 + 2 * ch + 1 - 8) / 2 = ch
        omega
    have eb : decide ((8 + 2 * ch + (if s then 1 else 0) - 8) % 2 = 1) = s := by
      cases s
      · show decide ((8 + 2 * ch + 0 - 8) % 2 = 1) = false
        exact decide_eq_false (by omega)
      · show decide ((8 + 2 * ch + 1 - 8) % 2 = 1) = true
        exact decide_eq_true (by omega)
    subst hy
    rw [I.tableCoupon_number]
    unfold islandEntry
    have h8 : ¬ (8 + 2 * TableLabel.number y + (if s then 1 else 0) < 8) := by omega
    simp only [show ¬ (8 + 2 * TableLabel.number y + (if s then 1 else 0) < 2) by omega,
      show ¬ (8 + 2 * TableLabel.number y + (if s then 1 else 0) < 4) by omega,
      show ¬ (8 + 2 * TableLabel.number y + (if s then 1 else 0) < 6) by omega,h8,↓reduceIte,e8,eb]
    have hex : ∃ x : TableLabel (TableBank DL DR) St Cat, TableLabel.number x = TableLabel.number y := ⟨y, rfl⟩
    rw [dite_eq_left hex]
    have hc : hex.choose = y := TableLabel.number_injective hex.choose_spec
    rw [hc]
    cases s <;> rfl
  typing := typing

/-- **The replay table carries the coupon table of the inputs** (Theorem 14.1). -/
theorem replayTable_fit (FD : I.FieldDecoderSquares) (typing : RouteTyping) :
    I.TableFit (I.replayTable FD typing) where
  colours := rfl
  dim := rfl
  coupon := rfl
  pass := rfl
  crossing := rfl
  vacua := fun _ => rfl
  charts := fun _ => rfl
  strand := fun s => by cases s <;> simp [replayTable, PhysicalLabels.strand, tablePhysicalLabels,
    EvenTableLetters.strandLetter]

/-- **The island completion of the replay table of an even datum** (Lemmas 14.13, 14.20 and 14.22). -/
def replayTable_islandCompletion (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (X : (I.replayTable FD typing).FoldedExtraction)
    (letter : ∀ s (M : TableBank DL DR s),
      X.vacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M)
    (s : Bool) : (I.replayTable FD typing).IslandCompletion X s :=
  I.islandCompletion _ X (I.replayTable_fit FD typing) letter s

end EvenTableInputs

end SymPlGH.Record.Direct
