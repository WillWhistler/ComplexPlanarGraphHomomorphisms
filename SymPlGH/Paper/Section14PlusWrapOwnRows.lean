module

public import SymPlGH.Paper.Section14PlusWrapOwnFind
public import SymPlGH.Paper.Section14PlusC1BandSound

/-! Matching the cup rows with the occurrences of wraps in the disc geometry. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- Both the disc list and the body list read the same occurrences as the geometry. -/
def BandRowsKeys (cs : List CupRow × List CupRow) (es : List GeomEntry × List GeomEntry) : Prop :=
  (∀ c ∈ cs.1, BandKeyAlong Cat K r es.1 c) ∧ (∀ c ∈ cs.2, BandKeyAlong Cat K r es.2 c)

private theorem emptyKeys (es : List GeomEntry × List GeomEntry) :
    BandRowsKeys Cat K r ([], []) es := by simp [BandRowsKeys]

private theorem bothKeys {cs : List CupRow} {es : List GeomEntry}
    (h : ∀ c ∈ cs, BandKeyAlong Cat K r es c) :
    BandRowsKeys Cat K r (cs, cupPrefR [Step.tens_l] cs) (es, prefE [Step.tens_l] es) :=
  ⟨h, bandKeyAlong_pref Cat K r h _⟩

private theorem rotateKeys (c₁ : List Item) (o : ℕ) :
    ∀ c ∈ (List.range c₁.length).map
      (fun t => bandRow (rotatePath t ++ [Step.compL, Step.tens_r]) (o + 2 * t) 0),
      BandKeyAlong Cat K r (rotateE Cat r.program c₁ o) c := by
  intro c hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  rw [rotateE]
  exact ⟨_, List.mem_map_of_mem ht, Or.inr rfl, bandKeyStart_ownKey Cat K r _ _⟩

private theorem innerKeys {oR oL : Option (RotSide P)}
    {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ : List Item} {base : ℕ}
    {cs : List CupRow} {es : List GeomEntry} (h : ∀ c ∈ cs, BandKeyAlong Cat K r es c) :
    ∀ c ∈ cupPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program c₁).length) cs,
      BandKeyAlong Cat K r (rotMapE' Cat r.program oR oL ss c₁ base es) c := by
  intro c hc
  obtain ⟨e, he, hq⟩ := bandKeyAlong_pref Cat K r h _ c hc
  exact ⟨e, List.mem_append_right _ he, hq⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 3800000 in
theorem Record.bandRows_keyAlong (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hB : Backward r.program) (hwt : r.WellTyped K) (hlin : r.ExprsLinear) :
    ∀ i o, WrapNodeAt Cat K r i o →
      BandRowsKeys Cat K r (Record.bandRows Cat K r leg cands i o) (Record.wrapEs' Cat K r leg cands i o) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  rw [Record.bandRows, Record.wrapEs']
  by_cases hi : i < r.exprs.length
  swap
  · rw [dite_eq_right hi]
    exact emptyKeys _ _ _ _
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hch : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i] = E → WrapChild E a p →
      a < i ∧ WrapNodeAt Cat K r a (Record.childOff Cat K r i p o) ∧
        BandRowsKeys Cat K r (Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p o))
          (Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o)) := by
    intro E a p hE h
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw (hsome E hE) h
    exact ⟨hai, hwa, ih a hai _ hwa⟩
  rw [dite_eq_left hi, dite_eq_left hi]
  cases heq : r.exprs[i] with
  | cup p =>
    apply bothKeys
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨_, List.mem_singleton_self _, Or.inl rfl, bandKeyStart_ownKey Cat K r _ _⟩
  | juxt a b =>
    obtain ⟨hai, -, hA₁, hA₂⟩ := hch _ a [Step.tens_l] heq .juxtL
    obtain ⟨hbi, -, hB₁, hB₂⟩ := hch _ b [Step.tens_r] heq .juxtR
    simp only [dite_eq_left hai, dite_eq_left hbi]
    exact ⟨bandKeyAlong_append Cat K r (bandKeyAlong_pref Cat K r hA₁ _) (bandKeyAlong_pref Cat K r hB₁ _),
      bandKeyAlong_append Cat K r hA₂ (bandKeyAlong_pref Cat K r hB₂ _)⟩
  | mtensor a b =>
    obtain ⟨hai, -, hA₁, hA₂⟩ := hch _ a [Step.tens_l] heq .mtensorL
    obtain ⟨hbi, -, hB₁, hB₂⟩ := hch _ b [Step.tens_r] heq .mtensorR
    simp only [dite_eq_left hai, dite_eq_left hbi]
    exact ⟨bandKeyAlong_append Cat K r (bandKeyAlong_pref Cat K r hA₁ _) (bandKeyAlong_pref Cat K r hB₁ _),
      bandKeyAlong_append Cat K r hA₂ (bandKeyAlong_pref Cat K r hB₂ _)⟩
  | apply m a =>
    obtain ⟨hmi, -, -, hM₂⟩ := hch _ m [Step.compR] heq .applyR
    simp only [dite_eq_left hmi]
    exact bothKeys Cat K r (bandKeyAlong_pref Cat K r hM₂ _)
  | mcomp a b =>
    obtain ⟨hai, -, hA₁, -⟩ := hch _ a [Step.compL] heq .mcompL
    obtain ⟨hbi, -, -, hB₂⟩ := hch _ b [Step.compR] heq .mcompR
    simp only [dite_eq_left hai, dite_eq_left hbi]
    apply bothKeys
    rcases (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
      rcases (Record.envParts' Cat leg cands K r i b).port with _ | t <;>
      rcases (r.exprLegs K b).map Prod.snd with _ | T <;> dsimp only
    all_goals try exact bandKeyAlong_pref Cat K r hB₂ _
    split
    · exact hA₁
    · exact bandKeyAlong_pref Cat K r hB₂ _
  | close a n p =>
    obtain ⟨hai, -, hA₁, -⟩ := hch _ a [Step.compL] heq .close
    simp only [dite_eq_left hai]
    split
    · exact bothKeys Cat K r (bandKeyAlong_pref Cat K r hA₁ _)
    · exact emptyKeys _ _ _ _
  | scalar cc a =>
    obtain ⟨hai, -, hA⟩ := hch _ a [] heq .scalar
    simp only [dite_eq_left hai]
    exact hA
  | placeCup p a n =>
    obtain ⟨hai, hwa, hA₁, -⟩ := hch _ a [Step.compL] heq .placeCup
    simp only [Record.envParts', dite_eq_left hai, ite_eq_left hai]
    rcases (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c0
    · exact emptyKeys _ _ _ _
    rcases hda : (Record.partsAt' Cat leg cands K r a).disc with _ | da
    · exact emptyKeys _ _ _ _
    have hp := hcupW i p (Or.inr ⟨a, n, hsome _ heq⟩)
    have hc := (Record.bandRows_sound Cat K r leg cands hcupW hshape hB hwt hlin a _ hwa).1 da hda
    apply bothKeys
    refine bandKeyAlong_insCupsE Cat K r _ _ _ _ _ _ _ _ ?_ ?_ hA₁
    · exact fun j hj => bandKeyStart_cupBlocks Cat K r wl hf ha hB hp _ _ hj
    · intro c hc'
      obtain ⟨S,hS,-⟩ := hc c hc'
      exact ⟨S,hS⟩
  | rotate a k =>
    obtain ⟨hai, -, hA₁, -⟩ := hch _ a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotate
    simp only [dite_eq_left hai]
    rcases (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c
    · exact emptyKeys _ _ _ _
    exact bothKeys Cat K r (bandKeyAlong_append Cat K r (bandKeyAlong_pref Cat K r hA₁ _) (rotateKeys Cat K r _ _))
  | rotMap tR tL j k =>
    obtain ⟨hji, -, hJ₁, -⟩ := hch _ j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotMap
    simp only [dite_eq_left hji]
    rcases r.exprLegs K tR with _ | lR
    · exact emptyKeys _ _ _ _
    rcases r.exprLegs K tL with _ | lL
    · exact emptyKeys _ _ _ _
    rcases r.exprLegs K j with _ | lJ
    · exact emptyKeys _ _ _ _
    dsimp only
    rcases splitItems r.program k lJ.2 with _ | cJ
    · exact emptyKeys _ _ _ _
    rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
    · exact emptyKeys _ _ _ _
    rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
    · exact emptyKeys _ _ _ _
    rcases splitItems r.program k lL.2 with _ | cLt
    · exact emptyKeys _ _ _ _
    rcases splitItems r.program k lR.2 with _ | cRt
    · exact emptyKeys _ _ _ _
    dsimp only
    rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
    · exact emptyKeys _ _ _ _
    rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
    · exact emptyKeys _ _ _ _
    dsimp only
    rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
        ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss
    · exact emptyKeys _ _ _ _
    exact bothKeys Cat K r (innerKeys Cat K r hJ₁)
  | _ => exact emptyKeys _ _ _ _

end SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Composite
