module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift

/-!
# The crossings of the expansion `D⁺` are forced (Section 14.10, proof of Lemma 14.23)

A crossing of a colour (or of its dual) with a word is the fold of the crossings with its letters
(`crossWordL`, `crossWordR`), with no reader. It is forced by every law of the coupons that the crossings with its
letters satisfy (`forcedBy_crossWordL_of`, `forcedBy_crossWordR_of`), and so is every entry of the table of the
crossings, a read crossing, up to its read layer (`forcedRBy_crossTable_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)
  {good : Fin (plusRD X R ex).signature.coupons → Prop} {Q : Letter → Prop}

attribute [local irreducible] plusCore

/-- **The expression of an added key is forced by a law its coupon satisfies.** -/
theorem forcedBy_keyExpr (key : PlusKey) (h : key ∈ plusKeysAt X R ex) (hg : good (keyCoupon X R ex key h)) :
    ForcedBy good (keyExpr X R ex key h) := by
  unfold keyExpr
  rw [forcedBy_castTarget, forcedBy_castSource]
  exact hg

/-- **A crossing with one letter from the left is forced** by a law its coupon satisfies. -/
theorem forcedBy_crossOneL_of (s c inv : Bool) (y : Letter)
    (hg : ∀ h, good (keyCoupon X R ex (.cross s c false inv y) h)) {e : OExpr (plusRD X R ex).signature
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y] [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]}
    (he : crossOneL X R ex s c inv y = some e) : ForcedBy good e := by
  unfold crossOneL at he
  split_ifs at he with h
  obtain rfl := Option.some.inj he
  rw [forcedBy_castSource, forcedBy_castTarget]
  exact forcedBy_keyExpr X R ex _ h (hg h)

/-- **A crossing with one letter from the right is forced** by a law its coupon satisfies. -/
theorem forcedBy_crossOneR_of (s c inv : Bool) (y : Letter)
    (hg : ∀ h, good (keyCoupon X R ex (.cross s c true inv y) h)) {e : OExpr (plusRD X R ex).signature
      [plusLo X R ex y, plusLo X R ex (colourAt X R s c)] [plusLo X R ex (colourAt X R s c), plusLo X R ex y]}
    (he : crossOneR X R ex s c inv y = some e) : ForcedBy good e := by
  unfold crossOneR at he
  split_ifs at he with h
  obtain rfl := Option.some.inj he
  rw [forcedBy_castSource, forcedBy_castTarget]
  exact forcedBy_keyExpr X R ex _ h (hg h)

/-- **The crossing of a colour from the left with a word is forced** by a law that the crossings with its letters
satisfy. -/
theorem forcedBy_crossWordL_of (s c inv : Bool)
    (hg : ∀ y, Q y → ∀ h, good (keyCoupon X R ex (.cross s c false inv y) h)) :
    ∀ (Y : Word), (∀ y ∈ Y, Q y) → ∀ {e : OExpr (plusRD X R ex).signature
      ((colourAt X R s c :: Y).map (plusLo X R ex)) ((Y ++ [colourAt X R s c]).map (plusLo X R ex))},
    crossWordL X R ex s c inv Y = some e → ForcedBy good e
  | [], _, e, he => by
      cases he
      rw [forcedBy_castTarget]
      trivial
  | y :: Y, hY, e, he => by
      obtain ⟨e₁, h1, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e₂, h2, rfl⟩ := Option.map_eq_some_iff.mp he
      have f1 := forcedBy_crossOneL_of X R ex s c inv y (hg y (hY y List.mem_cons_self)) h1
      have f2 := forcedBy_crossWordL_of s c inv hg Y (fun a ha => hY a (List.mem_cons_of_mem _ ha)) h2
      rw [forcedBy_castSource, forcedBy_castTarget]
      exact ⟨⟨f1, trivial⟩, (forcedBy_castSource _ _).mpr ⟨trivial, f2⟩⟩

/-- **The crossing of a colour from the right with a word is forced** by a law that the crossings with its letters
satisfy. -/
theorem forcedBy_crossWordR_of (s c inv : Bool)
    (hg : ∀ y, Q y → ∀ h, good (keyCoupon X R ex (.cross s c true inv y) h)) :
    ∀ (Y : Word), (∀ y ∈ Y, Q y) → ∀ {e : OExpr (plusRD X R ex).signature
      ((Y ++ [colourAt X R s c]).map (plusLo X R ex)) ((colourAt X R s c :: Y).map (plusLo X R ex))},
    crossWordR X R ex s c inv Y = some e → ForcedBy good e
  | [], _, e, he => by
      cases he
      rw [forcedBy_castSource]
      trivial
  | y :: Y, hY, e, he => by
      obtain ⟨e₁, h1, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e₂, h2, rfl⟩ := Option.map_eq_some_iff.mp he
      have f1 := forcedBy_crossOneR_of X R ex s c inv y (hg y (hY y List.mem_cons_self)) h1
      have f2 := forcedBy_crossWordR_of s c inv hg Y (fun a ha => hY a (List.mem_cons_of_mem _ ha)) h2
      rw [forcedBy_castSource, forcedBy_castTarget]
      exact ⟨⟨trivial, f2⟩, (forcedBy_castSource _ _).mpr ⟨f1, trivial⟩⟩

/-- **An entry of the table at the label of a crossing is forced** by a law that the crossings with the letters of
the word it passes satisfy. -/
theorem forcedBy_plusTableX_of (inv : Bool)
    (hg : ∀ s c dir y, Q y → ∀ h, good (keyCoupon X R ex (.cross s c dir inv y) h)) (s c dir : Bool) (u v : Word) (hu : ∀ y ∈ (if dir then u.dropLast else u.tail), Q y)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableX X R ex (crossLabel s c dir inv) u v = some e) : ForcedBy good e := by
  unfold plusTableX at he
  rw [crossDecode_label] at he
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at he hu
    split_ifs at he with h
    obtain ⟨e', h', rfl⟩ := Option.map_eq_some_iff.mp he
    rw [forcedBy_castSource, forcedBy_castTarget]
    exact forcedBy_crossWordL_of X R ex s c inv (hg s c false) _ hu h'
  · simp only [↓reduceIte] at he hu
    split_ifs at he with h
    obtain ⟨e', h', rfl⟩ := Option.map_eq_some_iff.mp he
    rw [forcedBy_castSource, forcedBy_castTarget]
    exact forcedBy_crossWordR_of X R ex s c inv (hg s c true) _ hu h'

/-- **Every entry of the table of the crossings is forced up to its read layer** by a law that the crossings with old
letters satisfy (Section 14.10: a read crossing is a fold of crossings with no reader, through a word of old letters,
then the bounded read of the colour). -/
theorem forcedRBy_crossTable_of
    (hg : ∀ s c dir y, y.1 ∈ (routeTable X R).oldLetters → ∀ h, good (keyCoupon X R ex (.cross s c dir false y) h))
    (u v : Word) {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : crossTable X R ex u v = some e) : ForcedRBy good e := by
  obtain ⟨s, Y, rfl, rfl, hY, e', he', hee⟩ := crossTable_shape X R ex he
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he'
  rw [eq_of_heq hee]
  exact Or.inl ⟨forcedRBy_of_forcedBy _ (forcedBy_crossWordR_of X R ex (Q := fun y => y.1 ∈ (routeTable X R).oldLetters)
    s false false (fun y hy h => hg s false true y hy h) Y hY he₀), Or.inr (Or.inl ⟨trivial, trivial⟩), trivial⟩

end SymPlGH.Paper.Section14Record
