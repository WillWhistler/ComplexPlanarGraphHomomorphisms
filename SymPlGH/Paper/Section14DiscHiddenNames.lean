module

public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowDetermine
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs

/-!
# The names of the runs at the hidden readers of the root of `D⁺` (Lemma 14.55 (b), Lemma 14.47)

At a reader coordinate of the root that is not a variable of the text, the label of the root is the code read from a
turn tuple at the turn coordinates of the expansion (`plusHiddenName`). When the turn tuple is at the values of the
group words at the kinds of its coordinates (`TurnValuesAtK`, Lemma 14.23), the values being the values of fixed free
words at the leaves of the root read from the codes of the tuple, and when the turn slots that are not read so are at
fixed positions, the codes read from the turn tuple are names of runs (`plusHiddenNamed_of_turnValues`): at every such
coordinate one fixed free word and one fixed start or slot give, on `Inv`, the global slot of the code as a free label
of the layout of the text.

* `plusFreeLabel_eq`: the free label of the layout of a word renumbered to the occurrences is the global slot of the
  image of the start under the value of the word at the leaves read from the codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The twists of the occurrences of the text. -/
local notation "𝐎𝐓" => plusOccTwist (plusX X R ex) ws hE
/-- The sort permutations of the twists of the occurrences. -/
local notation "𝐏𝐈" => fun g => plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)
/-- The permitted lists of the occurrences. -/
local notation "𝐆𝐆" => occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE
  (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X R ex) ws hE words
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The leaves of the root read from the codes of a tuple. -/
local notation "𝓁" => fun z => liftLeaf (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex))
  (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) c (List.ofFn (plusCodes ws hE z))
/-- The starts of the reader variables of the text. -/
local notation "𝓈" => LiftedLetters.textStart (𝐓𝐋𝐔) (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) Finset.univ (plusTau X R ex) (𝐎𝐓) (𝐏𝐈)
  (fun g y => plusPi_spec X R ex _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆)
  (fun _ => Finset.mem_univ _) words dflt

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

variable (ws hE) in
/-- **The code read from a turn tuple at a coordinate of the root** (Lemma 14.55, 'Its value'): at the turn coordinate
`(wordCoords …)[m]` the label `m` of the turn tuple at the tuple, the code of `1` at the coordinates off the turn
coordinates. -/
def plusHiddenName (τs : 𝒵 → List (Fin (textLabelCount (plusTDatum X R ex)))) (z : 𝒵) (j : ℕ) :
    Fin (textLabelCount (plusTDatum X R ex)) :=
  ((τs z)[(𝐰𝐜).idxOf j]?).getD (textLabelCode (plusTDatum X R ex) 1)

/-- At a turn coordinate the code read from the turn tuple is its label at the coordinate. -/
theorem plusHiddenName_eq (τs : 𝒵 → List (Fin (textLabelCount (plusTDatum X R ex)))) (z : 𝒵) {m : ℕ}
    (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m) {t : Fin (textLabelCount (plusTDatum X R ex))}
    (ht : (τs z)[m]? = some t) : plusHiddenName ws hE τs z (𝐰𝐜)[m] = t := by
  unfold plusHiddenName
  rw [hfirst, ht]
  rfl

/-- **The free label of a word renumbered to the occurrences is the global slot of the image of its start under the
value of the word at the leaves read from the codes** (Section 14.10; Lemma 14.22): on `Inv` the layout of the text
reads the stored lists of the leaves of the root (`textLeaves_liftLeaf`, `sortFrameSlot_textLayout_free`). -/
theorem plusFreeLabel_eq {z : 𝒵} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) (W : FreeGroup ℕ)
    (s : Fin (𝐋𝐚𝐲).starts ⊕ ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot) :
    (𝐋𝐚𝐲).freeLabel (reindexFree ((𝐓𝐋𝐔).occOf E (CExpr.selectOf (plusX X R ex) ws hE)) W) s dflt z =
      (plusTDatum X R ex).globalSlot (listValue (plusTau X R ex) (𝓁) z W
        (s.elim (𝓈 z) ((plusTDatum X R ex).sortFrameSlot (le_refl _) Finset.univ))) := by
  obtain ⟨lists, pos, g, hR, hlists, hocc, hoff⟩ := textLeaves_liftLeaf (𝐓𝐋𝐔) (plusX X R ex) ws
    (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g' _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g' hg) hE (textLabelCode (plusTDatum X R ex))
    (plusML X R ex) (le_refl _) Finset.univ (plusTau X R ex)
    (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐏𝐈) (fun g y => plusPi_spec X R ex _ y)
    (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆) (fun _ => Finset.mem_univ _) words
    (plusCodes_names hz) hz
  obtain ⟨el, -⟩ := TwistLayout.decoded_eq_of_reads
    ((plusTDatum X R ex).sortFrame_label_injective (le_refl _) Finset.univ) dflt hR
  have hs : s.elim (𝓈 z) ((plusTDatum X R ex).sortFrameSlot (le_refl _) Finset.univ) =
      (plusTDatum X R ex).sortFrameSlot (le_refl _) Finset.univ
        (s.elim (fun r => ⟨(𝐋𝐚𝐲).code r, (𝐋𝐚𝐲).decodedPos z dflt r⟩) id) := by
    cases s <;> rfl
  rw [hs]
  unfold TwistLayout.freeLabel
  rw [el, RecordDatum.sortFrame_label, (𝐓𝐋𝐔).sortFrameSlot_textLayout_free (plusTD_laws X R ex) (le_refl _) E
    (CExpr.selectOf (plusX X R ex) ws hE) Finset.univ (plusTau X R ex) (𝐎𝐓) (𝐏𝐈)
    (fun g y => plusPi_spec X R ex _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆)
    (fun _ => Finset.mem_univ _) words (plusSlotTwist X R ex).one _ g hlists hocc hoff]
  rfl

/-- **The codes read from a turn tuple at the values of the group words name the runs** (Lemma 14.55 (b), Lemmas
14.23 and 14.47): when, on `Inv`, the turn tuple at every tuple is at the values of fixed free words `Wm m` at the
leaves of the root read from the codes of the tuple (`TurnValuesAtK`, the starts read at the variables of the text),
and the reference slots not accepted by `refOK` are at fixed positions (`hrail`), the codes read from the turn tuple at
the reader coordinates off the variables of the text are names of runs (`PlusHiddenNamed`). -/
theorem plusHiddenNamed_of_turnValues (τs : 𝒵 → List (Fin (textLabelCount (plusTDatum X R ex)))) (sv : ℕ → ℕ)
    (Wm : ℕ → FreeGroup ℕ)
    (lit : ℕ → Option (Σ a : Fin (plusTDatum X R ex).letters, Fin ((plusTDatum X R ex).readerCount a)))
    (refOK : ℕ → Prop)
    (htv : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      TurnValuesAtK refOK (fun j => (𝐓𝐋𝐔).kindAt 1 E j) (𝐰𝐜) ps sv
        (fun m => listValue (plusTau X R ex) (𝓁) z (Wm m)) lit (List.ofFn (plusCodes ws hE z)) (τs z))
    (hrail : ∀ m (_ : m < (𝐰𝐜).length), lit m = none → ¬ refOK m →
      ∃ p : FreeGroup ℕ × (Fin (𝐋𝐚𝐲).starts ⊕ Σ s, Fin ((plusTDatum X R ex).slots s)),
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          ∀ (t : Fin (textLabelCount (plusTDatum X R ex))) (x : Fin (plusTDatum X R ex).letters)
            (i : Fin ((plusTDatum X R ex).readerCount x)), (τs z)[m]? = some t →
            (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader x → t.val = i.val →
              (⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ :
                Σ s, Fin ((plusTDatum X R ex).slots s)) = listValue (plusTau X R ex) (𝓁) z p.1 (p.2.elim (𝓈 z) id)) :
    PlusHiddenNamed ws hE words dflt (plusHiddenName ws hE τs) := by
  intro j hj hjps x hx
  -- the coordinate is a turn coordinate
  have hjw : j ∈ 𝐰𝐜 := by
    rcases plusExpansion_cover X R ex ws c 1 hE j hj with (h | h) | h
    · exact absurd h hjps
    · exact h
    · rw [(𝐓𝐋𝐔).kindAt_eq_perm_of_freeCoord 1 E j h] at hx
      cases hx
  set m := (𝐰𝐜).idxOf j with hmdef
  have hm : m < (𝐰𝐜).length := List.idxOf_lt_length_iff.mpr hjw
  have hmj : (𝐰𝐜)[m] = j := List.getElem_idxOf hm
  have hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m := by rw [hmj]
  have hkm : (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader x := by rw [hmj]; exact hx
  -- the turn at every tuple of `Inv`
  have hturn : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      ∃ (t : Fin (textLabelCount (plusTDatum X R ex))) (i : Fin ((plusTDatum X R ex).readerCount x)),
        (τs z)[m]? = some t ∧ plusHiddenName ws hE τs z j = t ∧ t.val = i.val ∧
        (∀ e₀, lit m = some e₀ →
          (⟨x, i⟩ : Σ a : Fin (plusTDatum X R ex).letters, Fin ((plusTDatum X R ex).readerCount a)) = e₀) ∧
        (lit m = none → refOK m → ∃ (xs : Fin (plusTDatum X R ex).letters)
          (is : Fin ((plusTDatum X R ex).readerCount xs)),
          (𝐓𝐋𝐔).kindAt 1 E (ps.getD (sv m) 0) = .reader xs ∧
          ((List.ofFn (plusCodes ws hE z))[sv m]?).map Fin.val = some is.val ∧
          (⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ :
            Σ s, Fin ((plusTDatum X R ex).slots s)) = listValue (plusTau X R ex) (𝓁) z (Wm m)
              ⟨(plusTDatum X R ex).letterSort xs, (plusTDatum X R ex).readerSlot xs is⟩) := by
    intro z hz
    obtain ⟨t, x', i, ht, hk, hti, hlit, href⟩ := (htv z hz).2 m hm
    have hx' : x' = x := LabShape.reader.inj (hk.symm.trans hkm)
    subst hx'
    exact ⟨t, i, ht, hmj ▸ plusHiddenName_eq τs z hm hfirst ht, hti, hlit, href⟩
  -- the slot of the frame at a global slot
  have hslot : ∀ y : Σ s, Fin ((plusTDatum X R ex).slots s),
      (plusTDatum X R ex).sortFrameSlot (le_refl _) Finset.univ
        (((plusTDatum X R ex).sortFrameSlotEquiv (le_refl _) Finset.univ).symm ⟨y, Finset.mem_univ _⟩) = y :=
    fun y => (plusTDatum X R ex).sortFrameSlot_symm (le_refl _) Finset.univ y (Finset.mem_univ _)
  -- a position `p` naming the turn at every tuple of `Inv` is a free label
  have hpos : ∀ p : FreeGroup ℕ × (Fin (𝐋𝐚𝐲).starts ⊕ Σ s, Fin ((plusTDatum X R ex).slots s)),
      (∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z → ∃ i : Fin ((plusTDatum X R ex).readerCount x),
        (plusHiddenName ws hE τs z j).val = i.val ∧
        (⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ :
          Σ s, Fin ((plusTDatum X R ex).slots s)) = listValue (plusTau X R ex) (𝓁) z p.1 (p.2.elim (𝓈 z) id)) →
      ∃ (W : FreeGroup ℕ) (s : Fin (𝐋𝐚𝐲).starts ⊕ ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          ∃ i : Fin ((plusTDatum X R ex).readerCount x), (plusHiddenName ws hE τs z j).val = i.val ∧
            (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ =
              (𝐋𝐚𝐲).freeLabel W s dflt z := by
    rintro ⟨W, s⟩ hp
    refine ⟨reindexFree ((𝐓𝐋𝐔).occOf E (CExpr.selectOf (plusX X R ex) ws hE)) W,
      s.elim Sum.inl fun y => .inr (((plusTDatum X R ex).sortFrameSlotEquiv (le_refl _) Finset.univ).symm
        ⟨y, Finset.mem_univ _⟩), fun z hz => ?_⟩
    obtain ⟨i, hi, he⟩ := hp z hz
    refine ⟨i, hi, ?_⟩
    rw [plusFreeLabel_eq hz, he]
    cases s with
    | inl r => rfl
    | inr y =>
      exact congrArg (fun w => (plusTDatum X R ex).globalSlot (listValue (plusTau X R ex) (𝓁) z W w)) (hslot y).symm
  cases hlm : lit m with
  | some e₀ =>
      refine hpos (1, .inr ⟨(plusTDatum X R ex).letterSort e₀.1, (plusTDatum X R ex).readerSlot e₀.1 e₀.2⟩)
        fun z hz => ?_
      obtain ⟨t, i, -, hn, hti, hlit, -⟩ := hturn z hz
      refine ⟨i, hn ▸ hti, ?_⟩
      rw [map_one, ← hlit e₀ hlm]
      rfl
  | none =>
      by_cases hok : refOK m
      swap
      · obtain ⟨p, hp⟩ := hrail m hm hlm hok
        refine hpos p fun z hz => ?_
        obtain ⟨t, i, ht, hn, hti, -, -⟩ := hturn z hz
        exact ⟨i, hn ▸ hti, hp z hz t x i ht hkm hti⟩
      by_cases hsv : ∃ xs, sv m < ps.length ∧ (𝐓𝐋𝐔).kindAt 1 E (ps.getD (sv m) 0) = .reader xs
      · obtain ⟨xs, hsvl, hks⟩ := hsv
        obtain ⟨r', hr'⟩ := textStarts_liftLeaf (𝐓𝐋𝐔) (plusX X R ex) ws hE (textLabelCode (plusTDatum X R ex))
          (le_refl _) Finset.univ (plusTau X R ex) (𝐎𝐓) (𝐏𝐈) (fun g y => plusPi_spec X R ex _ y)
          (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆) (fun _ => Finset.mem_univ _) words
          dflt (plusInv (le_refl _) (plusX X R ex) ws hE words) (plusCodes ws hE) (fun z hz => plusCodes_names hz)
          (fun z hz => hz) (sv m) hsvl xs hks
        refine hpos (Wm m, .inl r') fun z hz => ?_
        obtain ⟨t, i, -, hn, hti, -, href⟩ := hturn z hz
        obtain ⟨xs', is, hks', hys, hval⟩ := href hlm hok
        have hxs : xs' = xs := LabShape.reader.inj (hks'.symm.trans hks)
        subst hxs
        obtain ⟨is', hys', hst'⟩ := hr' z hz
        have his : is' = is := Fin.ext (Option.some.inj (hys'.symm.trans hys))
        subst his
        refine ⟨i, hn ▸ hti, ?_⟩
        change _ = listValue (plusTau X R ex) (𝓁) z (Wm m) (𝓈 z r')
        rw [hst']
        exact hval
      · refine hpos (1, .inr ⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x
          ⟨0, plusTD_readerCount_posT X R ex x⟩⟩) fun z hz => ?_
        exfalso
        obtain ⟨t, i, -, -, -, -, href⟩ := hturn z hz
        obtain ⟨xs, is, hks, hys, -⟩ := href hlm hok
        refine hsv ⟨xs, ?_, hks⟩
        by_contra hge
        rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega), Option.map_none] at hys
        exact absurd hys (by simp)

end SymPlGH.Paper.Section14Record
