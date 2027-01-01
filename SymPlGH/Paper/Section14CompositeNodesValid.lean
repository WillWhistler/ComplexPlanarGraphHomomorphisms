module

public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14CompositeDetachedTree
public import SymPlGH.Paper.Section14CompositeRotationValue

@[expose] public section

attribute [local simp] Function.swap

/-!
# The discs of the nodes are discs of the family (Section 14.10, Lemma 14.43, the proof)

For every node of the expressions of a well-typed record whose parts are defined, its disc is a disc of
the family (C1)–(C3), from the string of the items of its source to that of its target, and a cup can be
placed at every gap between two of its items or at an end (`parts_ok`). For the map of a rotated form the crossings
of a wrap form a composite of crossings from the colour wires of the two sides and the port to the port and the colour
wires, the inclusions and their adjoints are local tensors in their ports, and a cup can be placed at every boundary
of a port after the front of the map of the form and wherever it can be placed in that front (`rotDisc_ok`,
`rotMap_ok`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Generic

variable {W A : Type} (K : Kinds W A)

/-! ## Juxtaposed constructions -/

theorem Body.src_append : ∀ a b : Body W A, (a.append b).src = a.src ++ b.src
  | .nil, _ => rfl
  | .disc d r, b => by simp [Body.append, Body.src, Body.src_append r b]
  | .leg w r, b => by simp [Body.append, Body.src, Body.src_append r b]

theorem Body.front_append : ∀ a b : Body W A, Body.front K (a.append b) = Body.front K a ++ Body.front K b
  | .nil, _ => rfl
  | .disc d r, b => by simp [Body.append, Body.front, Body.front_append r b]
  | .leg w r, b => by simp [Body.append, Body.front, Body.front_append r b]

theorem Body.valid_append : ∀ a b : Body W A, a.Valid K → b.Valid K → (a.append b).Valid K
  | .nil, _, _, hb => hb
  | .disc _ r, b, ha, hb => ⟨ha.1, Body.valid_append r b ha.2 hb⟩
  | .leg _ r, b, ha, hb => Body.valid_append r b ha hb

theorem Body.placeable_zero : ∀ b : Body W A, b.Placeable K 0
  | .nil => trivial
  | .disc _ _ => by simp only [Body.Placeable]; left; refine ⟨by omega, ?_⟩; rename_i d _; cases d <;> simp [Disc.Placeable]
  | .leg w r => by
      simp only [Body.Placeable]
      by_cases h : 0 < w.length ∨ (0 = w.length ∧ r.headLeg = true)
      · rcases h with h | h
        · left; exact h
        · right; left; exact h
      · right; right; exact ⟨h, by simpa using Body.placeable_zero r⟩

theorem Body.headLeg_append (r b : Body W A) (hr : r ≠ .nil) : (r.append b).headLeg = r.headLeg := by
  cases r with
  | nil => exact absurd rfl hr
  | disc _ _ => rfl
  | leg _ _ => rfl

theorem Body.placeable_append_left : ∀ (a b : Body W A) (n : ℕ), a.Placeable K n → n ≤ (Body.front K a).length →
    (a.append b).Placeable K n
  | .nil, b, n, _, hn => by
      simp only [Body.front, List.length_nil] at hn
      rw [show n = 0 by omega]; exact Body.placeable_zero K b
  | .disc d r, b, n, hp, hn => by
      simp only [Body.append, Body.Placeable] at hp ⊢
      rcases hp with h | ⟨h1, h2⟩
      · left; exact h
      · right; refine ⟨h1, Body.placeable_append_left r b _ h2 ?_⟩
        simp only [Body.front, List.length_append] at hn; omega
  | .leg w r, b, n, hp, hn => by
      simp only [Body.append, Body.Placeable] at hp ⊢
      by_cases hc : n < w.length ∨ (n = w.length ∧ (r.append b).headLeg = true)
      · rcases hc with h | h
        · left; exact h
        · right; left; exact h
      · right; right; refine ⟨hc, ?_⟩
        rcases hp with h | h | ⟨h1, h2⟩
        · exact absurd (.inl h) hc
        · by_cases hr : r = .nil
          · subst hr
            rw [show n - w.length = 0 by omega]; exact Body.placeable_zero K b
          · rw [Body.headLeg_append r b hr] at hc; exact absurd (.inr h) hc
        · exact Body.placeable_append_left r b _ h2 (by simp only [Body.front, List.length_append] at hn; omega)

theorem Body.placeable_append_right : ∀ (a b : Body W A) (m : ℕ), b.Placeable K m →
    (a.append b).Placeable K ((Body.front K a).length + m)
  | .nil, b, m, hp => by simpa [Body.front, Body.append] using hp
  | .disc d r, b, m, hp => by
      simp only [Body.append, Body.Placeable, Body.front, List.length_append]
      by_cases e : (Body.front K r).length + m = 0
      · left; refine ⟨by omega, ?_⟩
        rw [show (Disc.front K d).length + (Body.front K r).length + m = (Disc.front K d).length by omega]
        cases d <;> simp [Disc.Placeable]
      · right; refine ⟨by omega, ?_⟩
        rw [show (Disc.front K d).length + (Body.front K r).length + m - (Disc.front K d).length =
          (Body.front K r).length + m by omega]
        exact Body.placeable_append_right r b m hp
  | .leg w r, b, m, hp => by
      simp only [Body.append, Body.Placeable, Body.front, List.length_append]
      by_cases hc : w.length + (Body.front K r).length + m < w.length ∨
          (w.length + (Body.front K r).length + m = w.length ∧ (r.append b).headLeg = true)
      · rcases hc with h | h
        · left; exact h
        · right; left; exact h
      · right; right; refine ⟨hc, ?_⟩
        rw [show w.length + (Body.front K r).length + m - w.length = (Body.front K r).length + m by omega]
        exact Body.placeable_append_right r b m hp

theorem Body.discs_append : ∀ a b : Body W A, (a.append b).discs = a.discs + b.discs
  | .nil, b => by simp [Body.append, Body.discs]
  | .disc _ r, b => by simp [Body.append, Body.discs, Body.discs_append r b]; omega
  | .leg _ r, b => by simp [Body.append, Body.discs, Body.discs_append r b]

/-! ## Local tensors -/

theorem local_placeable (U V : List W) (l : Term W A) (n : ℕ) :
    (Disc.local U (some l) (.leg V .nil)).Placeable K n := by
  simp only [Disc.Placeable, Disc.front, Body.front, Body.Placeable, Body.headLeg, List.append_nil]
  by_cases h : n ≤ V.length
  · right; right
    by_cases h' : n < V.length
    · left; exact h'
    · right; left; exact ⟨by omega, trivial⟩
  · right; left; omega

end Generic

theorem Disc.placeable_end {W A : Type} (K : Kinds W A) (Δ : Disc W A) (n : ℕ) (h : (Disc.front K Δ).length ≤ n) :
    Δ.Placeable K n := by
  cases Δ <;> simp only [Disc.Placeable] <;> exact .inr (.inl h)

/-! ## The wraps of a rotation -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem discLetters_append (a b : List Item) : discLetters Cat ws (a ++ b) = discLetters Cat ws a ++ discLetters Cat ws b := by
  simp [discLetters, PlusCatalogue.ports, PlusCatalogue.pws, List.flatMap_append]

theorem discLetters_cons (it : Item) (l : List Item) :
    discLetters Cat ws (it :: l) = discLetters Cat ws [it] ++ discLetters Cat ws l := by
  rw [← discLetters_append]; rfl

theorem flip_colourLetter (s c : Bool) :
    ((Cat.colourLetter s c).1, !(Cat.colourLetter s c).2) = Cat.colourLetter s (!c) := by
  cases c <;> simp [PlusCatalogue.colourLetter]

theorem not_colour_flip {a : Letter} (h : ¬ (plusKinds Cat ws).colour a) : ¬ (plusKinds Cat ws).colour (a.1, !a.2) := by
  rintro ⟨s, c, e⟩
  apply h
  refine ⟨s, !c, ?_⟩
  rw [← flip_colourLetter, ← e]
  simp

theorem not_colour_dualWord {X : Word} (h : ∀ a ∈ X, ¬ (plusKinds Cat ws).colour a) :
    ∀ a ∈ WordNode.dualWord X, ¬ (plusKinds Cat ws).colour a := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact not_colour_flip Cat ws (h b hb)

theorem dualWord_dualWord_disc (X : Word) : WordNode.dualWord (WordNode.dualWord X) = X := by
  simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

theorem wrapItems_port : ∀ (Δ : Disc Letter (Piece P)) (items : List Item), Δ.port = [] →
    (wrapItems Cat ws Δ items).port = []
  | _, [], h => h
  | _, _ :: rest, _ => wrapItems_port _ rest rfl

theorem wrapItems_front : ∀ (Δ : Disc Letter (Piece P)) (items : List Item),
    Disc.front (plusKinds Cat ws) (wrapItems Cat ws Δ items) =
      WordNode.dualWord (discLetters Cat ws items) ++ (Disc.front (plusKinds Cat ws) Δ ++ discLetters Cat ws items)
  | Δ, [] => by simp [wrapItems, discLetters, PlusCatalogue.ports, PlusCatalogue.pws, WordNode.dualWord]
  | Δ, it :: rest => by
      rw [wrapItems, wrapItems_front, discLetters_cons Cat ws it rest]
      simp only [Disc.front, dualStr_eq, dualWord_dualWord_disc, WordNode.dualWord_append, List.append_assoc]

theorem wrapItems_valid : ∀ (Δ : Disc Letter (Piece P)) (items : List Item), Δ.Valid (plusKinds Cat ws) →
    Δ.port = [] → (∀ a ∈ discLetters Cat ws items, ¬ (plusKinds Cat ws).colour a) →
    (wrapItems Cat ws Δ items).Valid (plusKinds Cat ws)
  | Δ, [], h, _, _ => h
  | Δ, it :: rest, h, hp, hc => by
      rw [discLetters_cons] at hc
      refine wrapItems_valid _ rest ⟨h, .ident _, trivial, by simp [Term.src], by simp [Term.tgt, hp],
        by simp [hp], not_colour_dualWord Cat ws fun a ha => hc a (List.mem_append_left _ ha)⟩ rfl
        fun a ha => hc a (List.mem_append_right _ ha)

theorem len_dualWord (X : Word) : (WordNode.dualWord X).length = X.length := by simp [WordNode.dualWord]

theorem wrapItems_placeable_in : ∀ (Δ : Disc Letter (Piece P)) (items : List Item) (q : ℕ),
    q ≤ (Disc.front (plusKinds Cat ws) Δ).length → Δ.Placeable (plusKinds Cat ws) q →
    (wrapItems Cat ws Δ items).Placeable (plusKinds Cat ws) ((discLetters Cat ws items).length + q)
  | Δ, [], q, _, h => by simpa [wrapItems, discLetters, PlusCatalogue.ports, PlusCatalogue.pws] using h
  | Δ, it :: rest, q, hq, h => by
      rw [wrapItems, discLetters_cons Cat ws it rest, List.length_append]
      have := wrapItems_placeable_in (.wrap [] (WordNode.dualWord (discLetters Cat ws [it]))
        (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ) rest ((discLetters Cat ws [it]).length + q)
        (by simp only [Disc.front, List.length_append, len_dualWord, dualStr_eq]; omega)
        (by
          simp only [Disc.Placeable, len_dualWord]
          right; right
          refine ⟨by omega, by omega, ?_⟩
          rw [show (discLetters Cat ws [it]).length + q - (discLetters Cat ws [it]).length = q by omega]
          exact h)
      rw [show (discLetters Cat ws [it]).length + (discLetters Cat ws rest).length + q =
        (discLetters Cat ws rest).length + ((discLetters Cat ws [it]).length + q) by omega]
      exact this

theorem wrapItems_placeable_out : ∀ (Δ : Disc Letter (Piece P)) (c₁ c₂ : List Item),
    (wrapItems Cat ws Δ (c₁ ++ c₂)).Placeable (plusKinds Cat ws)
      ((discLetters Cat ws (c₁ ++ c₂)).length + (Disc.front (plusKinds Cat ws) Δ).length + (discLetters Cat ws c₁).length)
  | Δ, [], c₂ => by
      simpa [discLetters, PlusCatalogue.ports, PlusCatalogue.pws] using
        wrapItems_placeable_in Cat ws Δ c₂ _ le_rfl (Disc.placeable_end _ Δ _ le_rfl)
  | Δ, it :: c₁, c₂ => by
      rw [List.cons_append, wrapItems]
      have := wrapItems_placeable_out (.wrap [] (WordNode.dualWord (discLetters Cat ws [it]))
        (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ) c₁ c₂
      have e1 := discLetters_cons Cat ws it (c₁ ++ c₂)
      have e2 := discLetters_cons Cat ws it c₁
      simp only [Disc.front, List.length_append, len_dualWord, dualStr_eq] at this
      rw [e1, e2, List.length_append, List.length_append]
      rw [show (discLetters Cat ws [it]).length + (discLetters Cat ws (c₁ ++ c₂)).length +
          (Disc.front (plusKinds Cat ws) Δ).length + ((discLetters Cat ws [it]).length + (discLetters Cat ws c₁).length) =
          (discLetters Cat ws (c₁ ++ c₂)).length + ((discLetters Cat ws [it]).length +
            ((Disc.front (plusKinds Cat ws) Δ).length + (discLetters Cat ws [it]).length)) +
            (discLetters Cat ws c₁).length by omega]
      exact this

/-! ## The parts of the nodes -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The parts of the node `i` of the expressions of a record. -/
noncomputable def Record.partsAt (K : RecordKit) (r : Record) (i : ℕ) : NodeParts P :=
  (partsFrom Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).getD i ⟨none, none, none⟩

theorem partsFrom_eq (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) :
    ∀ (acc : List (NodeParts P)) (es : List ENode),
      partsFrom Cat ws leg K legs G acc.length acc es =
        foldApp (fun acc e => nodeParts Cat ws leg K legs G (fun j => acc.getD j ⟨none, none, none⟩) acc.length e) acc es
  | _, [] => rfl
  | acc, e :: rest => by
      rw [partsFrom]
      have := partsFrom_eq K legs G
        (acc ++ [nodeParts Cat ws leg K legs G (fun j => acc.getD j ⟨none, none, none⟩) acc.length e]) rest
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      rfl

theorem partsAt_eq (K : RecordKit) (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    Record.partsAt Cat leg K r i = nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (fun j => if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩) i r.exprs[i] := by
  unfold Record.partsAt
  have := partsFrom_eq Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) [] r.exprs
  simp only [List.length_nil] at this
  rw [this, foldApp_getD _ _ _ hi, List.length_take, Nat.min_eq_left (by rw [length_foldApp]; omega)]
  congr 1
  funext j
  rw [getD_take]

/-- **The parts of the map of a rotated form**: its disc `rotMapDisc`, from the disc of the map of the form. -/
theorem partsAt_rotMap (K : RecordKit) (r : Record) {i tR tL j k : ℕ} (hi : i < r.exprs.length)
    (he : r.exprs[i] = .rotMap tR tL j k) :
    Record.partsAt Cat leg K r i =
      match rotMapDisc Cat r.program leg K (r.exprLegs K)
          (if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩).disc i tR tL j k with
      | some Δ => discParts Δ
      | none => ⟨none, none, none⟩ := by
  rw [partsAt_eq Cat leg K r i hi, he]
  rfl

theorem Record.discAt_eq (K : RecordKit) (r : Record) (i : ℕ) : Record.discAt Cat leg K r i = (Record.partsAt Cat leg K r i).disc := rfl

/-- **The parts of a node are right** for the items `S` of its source and `T` of its target: its disc is a disc
of the family from the letters of `S` to those of `T`, at every gap of `T` a cup can be placed; and so for the
discs and legs it puts into a construction (C1), and for its local tensor in its port. -/
def PartsOK (np : NodeParts P) (S T : List Item) : Prop :=
  (∀ Δ, np.disc = some Δ → Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws S ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length) ∧
  (∀ b, np.body = some b → b.Valid (plusKinds Cat ws) ∧ b.src = discLetters Cat ws S ∧
      Body.front (plusKinds Cat ws) b = discLetters Cat ws T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → b.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length) ∧
  (∀ t, np.port = some t → InPort (plusKinds Cat ws) t ∧ t.Typed (plusKinds Cat ws) ∧
      t.src (plusKinds Cat ws) = discLetters Cat ws S ∧ t.tgt (plusKinds Cat ws) = discLetters Cat ws T)

theorem body_of_disc {Δ : Disc Letter (Piece P)} {S T : List Item}
    (h : Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws S ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length) :
    (Body.disc Δ .nil).Valid (plusKinds Cat ws) ∧ (Body.disc Δ .nil).src = discLetters Cat ws S ∧
      Body.front (plusKinds Cat ws) (Body.disc Δ .nil) = discLetters Cat ws T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → (Body.disc Δ .nil).Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨h1, trivial⟩, by simp [Body.src, h2], by simp [Body.front, h3], fun c₁ c₂ e => ?_⟩
  simp only [Body.Placeable]
  left
  refine ⟨?_, h4 c₁ c₂ e⟩
  rw [h3, e, discLetters_append, List.length_append]; omega

theorem partsOK_discParts {Δ : Disc Letter (Piece P)} {S T : List Item}
    (h : Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws S ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length) :
    PartsOK Cat ws (discParts Δ) S T :=
  ⟨(fun Δ' e => by cases e; exact h), (fun b e => by cases e; exact body_of_disc Cat ws h),
    (fun t e => by cases e)⟩

theorem partsOK_none (S T : List Item) : PartsOK Cat ws (⟨none, none, none⟩ : NodeParts P) S T :=
  ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem partsOK_localParts (x : CExpr P.R.signature) {S T : List Item} {U V : Word} (hU : U = discLetters Cat ws S) (hV : V = discLetters Cat ws T) :
    PartsOK Cat ws (localParts x U V) S T := by
  subst hU hV
  have hd : (Disc.local (discLetters Cat ws S) (some (.atom (localPiece x (discLetters Cat ws S) (discLetters Cat ws T))))
      (.leg (discLetters Cat ws T) .nil)).Valid (plusKinds Cat ws) ∧
      (Disc.local (discLetters Cat ws S) (some (.atom (localPiece x (discLetters Cat ws S) (discLetters Cat ws T))))
        (.leg (discLetters Cat ws T) .nil)).port = discLetters Cat ws S ∧
      Disc.front (plusKinds Cat ws) (Disc.local (discLetters Cat ws S)
        (some (.atom (localPiece x (discLetters Cat ws S) (discLetters Cat ws T))))
        (.leg (discLetters Cat ws T) .nil)) = discLetters Cat ws T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → (Disc.local (discLetters Cat ws S)
        (some (.atom (localPiece x (discLetters Cat ws S) (discLetters Cat ws T))))
        (.leg (discLetters Cat ws T) .nil)).Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length := by
    refine ⟨⟨trivial, .atom _ rfl, trivial, rfl, by simp [Term.tgt, Body.src, plusKinds, localPiece], Or.inl (by
      simp [Term.atoms])⟩, rfl, by simp [Disc.front, Body.front], fun c₁ c₂ _ => local_placeable _ _ _ _ _⟩
  refine ⟨(fun Δ e => by cases e; exact hd), (fun b e => by cases e; exact body_of_disc Cat ws hd), fun t e => ?_⟩
  cases e
  exact ⟨.atom _ rfl, trivial, rfl, rfl⟩

theorem itemsWord_map_node (s : List ℕ) : itemsWord ws (s.map fun i => Item.node i false) = legWord ws s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
      simp only [itemsWord, List.map_cons, List.flatMap_cons, legWord] at ih ⊢
      rw [ih]; rfl

/-- **No colour letter in the items of the nodes**: the letters of the items of the source and the target of every
node of the expressions are auxiliary. -/
def NoColourLegs (K : RecordKit) (r : Record) : Prop :=
  ∀ i src tgt, r.exprLegs K i = some (src, tgt) →
    ∀ a ∈ discLetters Cat r.program (src ++ tgt), ¬ (plusKinds Cat r.program).colour a


theorem envSome' {α : Type} {f : ℕ → Option α} {i a : ℕ} {x : α} (h : (if a < i then f a else none) = some x) :
    a < i ∧ f a = some x := by
  by_cases ha : a < i
  · rw [if_pos ha] at h; exact ⟨ha, h⟩
  · rw [if_neg ha] at h; cases h

theorem placeable_split {Fa : Word} {xa ya c₁ c₂ : List Item}
    (e : xa ++ ya = c₁ ++ c₂) (hFa : Fa = discLetters Cat ws xa) {Q : ℕ → Prop}
    (left : ∀ c₁ c₂, xa = c₁ ++ c₂ → Q (discLetters Cat ws c₁).length)
    (right : ∀ c₁ c₂, ya = c₁ ++ c₂ → Q (Fa.length + (discLetters Cat ws c₁).length)) :
    Q (discLetters Cat ws c₁).length := by
  rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rw [h1, discLetters_append, List.length_append, ← hFa]; exact right a' c₂ h2
  · exact left c₁ c' h1

theorem partsOK_juxt {na nb : NodeParts P} {xa xb ya yb : List Item}
    (oka : PartsOK Cat ws na xa ya) (okb : PartsOK Cat ws nb xb yb)
    (pt : Option (Term Letter (Piece P)))
    (hpt : ∀ t, pt = some t → InPort (plusKinds Cat ws) t ∧ t.Typed (plusKinds Cat ws) ∧
      t.src (plusKinds Cat ws) = discLetters Cat ws (xa ++ xb) ∧ t.tgt (plusKinds Cat ws) = discLetters Cat ws (ya ++ yb)) :
    PartsOK Cat ws ⟨na.disc.bind fun da => nb.disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        na.body.bind fun ba => nb.body.map fun bb => ba.append bb, pt⟩ (xa ++ xb) (ya ++ yb) := by
  refine ⟨fun Δ e => ?_, fun b e => ?_, hpt⟩
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨da, hda, db, hdb, rfl⟩ := e
    obtain ⟨v1, p1, f1, pl1⟩ := oka.1 da hda
    obtain ⟨v2, p2, f2, pl2⟩ := okb.1 db hdb
    refine ⟨⟨⟨v1, v2, trivial⟩, trivial, by simp [Body.src], by simp [Body.discs]⟩,
      by simp [Disc.port, p1, p2, discLetters_append], by simp [Disc.front, Body.front, f1, f2, discLetters_append],
      fun c₁ c₂ e => ?_⟩
    simp only [Disc.Placeable]
    right; right
    refine placeable_split Cat ws e f1 (fun c₁ c₂ e' => ?_) (fun c₁ c₂ e' => ?_)
    · simp only [Body.Placeable]
      left; refine ⟨?_, pl1 c₁ c₂ e'⟩
      rw [f1, e', discLetters_append, List.length_append]; omega
    · simp only [Body.Placeable]
      by_cases h0 : (discLetters Cat ws c₁).length = 0
      · left
        rw [h0, Nat.add_zero]
        exact ⟨le_rfl, by rw [f1]; simpa using pl1 ya [] (by simp)⟩
      · right
        refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
        · rw [f2, e', discLetters_append, List.length_append]; omega
        · rw [show (Disc.front (plusKinds Cat ws) da).length + (discLetters Cat ws c₁).length -
            (Disc.front (plusKinds Cat ws) da).length = (discLetters Cat ws c₁).length by omega]
          exact pl2 c₁ c₂ e'
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := e
    obtain ⟨v1, s1, f1, pl1⟩ := oka.2.1 ba hba
    obtain ⟨v2, s2, f2, pl2⟩ := okb.2.1 bb hbb
    refine ⟨Body.valid_append _ ba bb v1 v2, by rw [Body.src_append, s1, s2, discLetters_append],
      by rw [Body.front_append, f1, f2, discLetters_append], fun c₁ c₂ e => ?_⟩
    refine placeable_split Cat ws e f1 (fun c₁ c₂ e' => ?_) (fun c₁ c₂ e' => ?_)
    · refine Body.placeable_append_left _ ba bb _ (pl1 c₁ c₂ e') ?_
      rw [f1, e', discLetters_append, List.length_append]; omega
    · exact Body.placeable_append_right _ ba bb _ (pl2 c₁ c₂ e')


theorem legs_close' {K' : RecordKit} {ws' : WordProgram} {env : ℕ → Option (List Item × List Item)} {a n p : ℕ}
    {L : List Item × List Item} (h : (ENode.close a n p).legs K' ws' env = some L) :
    ∃ la cc dd, env a = some la ∧ splitItems ws' n la.2 = some cc ∧
      splitItems ws' (2 * (ws'.word p).length) cc.2 = some dd ∧
      itemsWord ws' dd.1 = ws'.word p ++ WordNode.dualWord (ws'.word p) := by
  unfold ENode.legs at h
  cases ha : env a with
  | none => simp [ha] at h
  | some la =>
    cases hc : splitItems ws' n la.2 with
    | none => simp [ha, hc] at h
    | some cc =>
      cases hd : splitItems ws' (2 * (ws'.word p).length) cc.2 with
      | none => simp [ha, hc, hd] at h
      | some dd =>
        simp only [ha, hc, hd, Option.bind_some] at h
        split_ifs at h with hw
        exact ⟨la, cc, dd, rfl, hc, hd, hw⟩

theorem split_cup3 {α : Type} {c₁ c₂ d₁ d₂ : List α} {u v : α} (e : c₁ ++ [u, v] ++ c₂ = d₁ ++ d₂) :
    (∃ d', c₁ = d₁ ++ d') ∨ d₁ = c₁ ++ [u] ∨ (∃ d', d₁ = c₁ ++ [u, v] ++ d' ∧ c₂ = d' ++ d₂) := by
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨c', h1, -⟩
  · match a', h2 with
    | [], _ => left; exact ⟨[], by simp [h1]⟩
    | [x], h2 =>
        right; left
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        rw [h1, h2.1]
    | x :: y :: rest, h2 =>
        right; right
        simp only [List.cons_append, List.cons.injEq] at h2
        exact ⟨rest, by rw [h1, h2.1, h2.2.1]; simp, h2.2.2⟩
  · left; exact ⟨c', h1⟩

theorem cup_ok (da : Disc Letter (Piece P)) {x₁ x₂ : List Item} (c : List Item × List Item) {p : ℕ}
    (hsplit : x₂ = c.1 ++ c.2) (v1 : da.Valid (plusKinds Cat ws)) (p1 : da.port = discLetters Cat ws x₁)
    (f1 : Disc.front (plusKinds Cat ws) da = discLetters Cat ws x₂)
    (pl1 : ∀ c₁ c₂, x₂ = c₁ ++ c₂ → da.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length)
    (hX : ∀ a ∈ Cat.flatW (ws.word p), ¬ (plusKinds Cat ws).colour a)
    {Xs : List Word} (hXs : Xs.flatten = Cat.flatW (ws.word p))
    (e1 : discLetters Cat ws [Item.node p false] = Cat.flatW (ws.word p))
    (e2 : discLetters Cat ws [Item.node p false, Item.node p true] =
      Cat.flatW (ws.word p) ++ WordNode.dualWord (Cat.flatW (ws.word p)))
    (hpos : da.Placeable (plusKinds Cat ws) (discLetters Cat ws c.1).length)
    (hle : (discLetters Cat ws c.1).length ≤ (Disc.front (plusKinds Cat ws) da).length) :
    let Δ := da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length Xs
    Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws x₁ ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws (c.1 ++ [Item.node p false, Item.node p true] ++ c.2) ∧
      ∀ d₁ d₂, c.1 ++ [Item.node p false, Item.node p true] ++ c.2 = d₁ ++ d₂ →
        Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws d₁).length := by
  intro Δ
  simp only [Δ]
  have hXc : ∀ X ∈ Xs, ∀ w ∈ X, ¬ (plusKinds Cat ws).colour w := fun X hX' w hw =>
    hX w (by rw [← hXs]; exact List.mem_flatten.mpr ⟨X, hX', hw⟩)
  have fA : Disc.front (plusKinds Cat ws) da = discLetters Cat ws c.1 ++ discLetters Cat ws c.2 := by
    rw [f1, hsplit, discLetters_append]
  refine ⟨Disc.valid_insertCups da _ Xs hXc v1 hle hpos, by rw [Disc.port_insertCups, p1], ?_, fun d₁ d₂ e => ?_⟩
  · rw [Disc.front_insertCups da _ Xs hXc v1 hle hpos, fA, List.take_left' rfl, List.drop_left' rfl, dualStr_eq,
      discLetters_append, discLetters_append, e2, hXs]
  · have lX : (Cat.flatW (ws.word p) ++ WordNode.dualWord (Cat.flatW (ws.word p))).length =
        2 * (Cat.flatW (ws.word p)).length := by simp [len_dualWord]; omega
    have hL : Xs.flatten.length = (Cat.flatW (ws.word p)).length := by rw [hXs]
    rcases split_cup3 e with ⟨d', h⟩ | h | ⟨d', h1, h2⟩
    · refine Disc.placeable_insertCups da _ Xs _ hXc v1 hle hpos (.inl ⟨?_, pl1 d₁ (d' ++ c.2) (by rw [hsplit, h]; simp)⟩)
      rw [h, discLetters_append, List.length_append]; omega
    · refine Disc.placeable_insertCups da _ Xs _ hXc v1 hle hpos (.inr (.inr (.inl ⟨Xs.length, ?_⟩)))
      rw [h, discLetters_append, List.length_append, e1, List.take_length, hL]
    · refine Disc.placeable_insertCups da _ Xs _ hXc v1 hle hpos (.inr (.inl ⟨?_, ?_⟩))
      · rw [h1, discLetters_append, discLetters_append, e2, List.length_append, List.length_append, lX, hL]; omega
      · have := pl1 (c.1 ++ d') d₂ (by rw [hsplit, h2]; simp)
        rw [h1, discLetters_append, discLetters_append, e2, List.length_append, List.length_append, lX, hL]
        rw [discLetters_append, List.length_append] at this
        rw [show (discLetters Cat ws c.1).length + 2 * (Cat.flatW (ws.word p)).length + (discLetters Cat ws d').length -
          2 * (Cat.flatW (ws.word p)).length = (discLetters Cat ws c.1).length + (discLetters Cat ws d').length by omega]
        exact this

/-- **The blocks of the string of a node spell the string.** -/
theorem cupBlocks_flatten {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a)
    (hB : Backward ws) {p : ℕ} (hp : p < ws.length) (G : List ℕ) :
    (cupBlocks Cat ws p G).flatten = Cat.flatW (ws.word p) := by
  rw [cupBlocks, ← List.flatMap_def]
  rw [(refsCut_spell hwl hB (p + 1) p false _ hp).1]
  rfl

theorem rot_ok (da : Disc Letter (Piece P)) {x₂ : List Item} (c : List Item × List Item)
    (hsplit : x₂ = c.1 ++ c.2) (v1 : da.Valid (plusKinds Cat ws)) (p1 : da.port = discLetters Cat ws [])
    (f1 : Disc.front (plusKinds Cat ws) da = discLetters Cat ws x₂)
    (pl1 : ∀ c₁ c₂, x₂ = c₁ ++ c₂ → da.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length)
    (hc : ∀ a ∈ discLetters Cat ws c.1, ¬ (plusKinds Cat ws).colour a) :
    let Δ : Disc Letter (Piece P) := .pairing (wrapItems Cat ws da c.1) [] (WordNode.dualWord (discLetters Cat ws c.1))
      (discLetters Cat ws c.2 ++ (discLetters Cat ws c.1)) ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (discLetters Cat ws c.1)), WordNode.dualWord (discLetters Cat ws c.1) ++ (discLetters Cat ws c.1), []⟩
    Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws [] ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws (c.2 ++ c.1) ∧
      ∀ d₁ d₂, c.2 ++ c.1 = d₁ ++ d₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws d₁).length := by
  intro Δ
  simp only [Δ]
  have p0 : da.port = [] := p1
  have fA : Disc.front (plusKinds Cat ws) da = (discLetters Cat ws c.1) ++ discLetters Cat ws c.2 := by
    rw [f1, hsplit, discLetters_append]
  have fW := wrapItems_front Cat ws da c.1
  refine ⟨⟨wrapItems_valid Cat ws da c.1 v1 p0 hc, ?_, rfl, by show _ = _ ++ dualStr (plusKinds Cat ws) _; rw [dualStr_eq, dualWord_dualWord_disc]; rfl, rfl⟩,
    by simp [Disc.port, wrapItems_port Cat ws da c.1 p0, discLetters, PlusCatalogue.ports, PlusCatalogue.pws],
    by simp [Disc.front, discLetters_append], fun d₁ d₂ e => ?_⟩
  · rw [fW, fA, dualStr_eq, dualWord_dualWord_disc]; simp
  · simp only [Disc.Placeable, Disc.front, List.length_append, List.length_nil, len_dualWord]
    by_cases h0 : (discLetters Cat ws d₁).length = 0
    · left; exact h0
    right; right; right
    refine ⟨by omega, ?_⟩
    rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · rw [h1, discLetters_append, List.length_append]
      have := wrapItems_placeable_out Cat ws da a' d₂
      rw [← h2] at this
      rw [fA, List.length_append] at this
      rw [show (discLetters Cat ws c.2).length + (discLetters Cat ws a').length + 2 * (discLetters Cat ws c.1).length =
        (discLetters Cat ws c.1).length + ((discLetters Cat ws c.1).length + (discLetters Cat ws c.2).length) + (discLetters Cat ws a').length by omega]
      exact this
    · have hq : (discLetters Cat ws c.1).length + (discLetters Cat ws d₁).length ≤ (Disc.front (plusKinds Cat ws) da).length := by
        rw [fA, h1, discLetters_append, List.length_append, List.length_append]; omega
      have hpq := pl1 (c.1 ++ d₁) c' (by rw [hsplit, h1]; simp)
      rw [discLetters_append, List.length_append] at hpq
      have := wrapItems_placeable_in Cat ws da c.1 _ hq hpq
      rw [show (discLetters Cat ws d₁).length + 2 * (discLetters Cat ws c.1).length =
        (discLetters Cat ws c.1).length + ((discLetters Cat ws c.1).length + (discLetters Cat ws d₁).length) by omega]
      exact this

theorem itemsWord_dualItems_disc (l : List Item) :
    itemsWord ws (dualItems l) = WordNode.dualWord (itemsWord ws l) := by
  induction l with
  | nil => rfl
  | cons it l ih =>
      have hd : dualItems (it :: l) = dualItems l ++ [it.dual] := by simp [dualItems]
      rw [hd]
      simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
      rw [ih, WordNode.dualWord_append]
      congr 1
      cases it with
      | node i b => cases b <;> simp [Item.dual, Item.word, dualWord_dualWord_disc]
      | wire a => simp [Item.dual, Item.word, WordNode.dualWord]

theorem inProgram_dualItems_disc (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    ∀ it ∈ dualItems l, it.InProgram ws := by
  intro it hit
  simp only [dualItems, List.mem_map, List.mem_reverse] at hit
  obtain ⟨it', h', rfl⟩ := hit
  cases it' with
  | node i b =>
      have := hl _ h'
      simpa [Item.dual, Item.InProgram] using this
  | wire a => simp [Item.dual, Item.InProgram]

theorem Disc.placeable_zero' : ∀ d : Disc Letter (Piece P), d.Placeable (plusKinds Cat ws) 0 := by
  intro d; cases d <;> simp [Disc.Placeable]

theorem leg_disc_placeable (X : Word) (da : Disc Letter (Piece P)) (n : ℕ)
    (h : n ≤ X.length ∨ (X.length ≤ n ∧ n - X.length ≤ (Disc.front (plusKinds Cat ws) da).length ∧
      da.Placeable (plusKinds Cat ws) (n - X.length))) :
    Body.Placeable (plusKinds Cat ws) (.leg X (.disc da .nil)) n := by
  simp only [Body.Placeable]
  by_cases hc : n < X.length ∨ (n = X.length ∧ (Body.disc da .nil : Body Letter (Piece P)).headLeg = true)
  · rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  · refine Or.inr (Or.inr ⟨hc, Or.inl ?_⟩)
    rcases h with h | h
    · have : n = X.length := by omega
      subst this
      simp only [Nat.sub_self]
      exact ⟨Nat.zero_le _, Disc.placeable_zero' Cat ws da⟩
    · exact ⟨h.2.1, h.2.2⟩

/-- The disc of a bending of the first source items `c₁` of a map into the front (C1). -/
theorem bendL_ok (da : Disc Letter (Piece P)) {x₁ x₂ : List Item} (c : List Item × List Item)
    (hsplit : x₁ = c.1 ++ c.2) (v1 : da.Valid (plusKinds Cat ws)) (p1 : da.port = discLetters Cat ws x₁)
    (f1 : Disc.front (plusKinds Cat ws) da = discLetters Cat ws x₂)
    (pl1 : ∀ c₁ c₂, x₂ = c₁ ++ c₂ → da.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length)
    (hd : WordNode.dualWord (discLetters Cat ws (dualItems c.1)) = discLetters Cat ws c.1) :
    let X := discLetters Cat ws (dualItems c.1)
    let Z := discLetters Cat ws c.2
    let Δ : Disc Letter (Piece P) :=
      .local Z (some (.tensor (.atom ((plusKinds Cat ws).cup X)) (.ident Z))) (.leg X (.disc da .nil))
    Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws c.2 ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws (dualItems c.1 ++ x₂) ∧
      ∀ d₁ d₂, dualItems c.1 ++ x₂ = d₁ ++ d₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws d₁).length := by
  intro X Z Δ
  refine ⟨⟨⟨v1, trivial⟩, .tensor (.cup _) (.ident _), ⟨trivial, trivial⟩, by simp [Term.src, plusKinds, Z],
      ?_, Or.inl (by simp [Term.atoms])⟩, rfl, ?_, fun d₁ d₂ e => ?_⟩
  · simp only [Term.tgt, plusKinds, Body.src, p1, hsplit, discLetters_append, List.append_nil, List.append_assoc]
    congr 1
    exact congrArg (· ++ Z) hd
  · simp [Δ, Disc.front, Body.front, f1, discLetters_append, X]
  · simp only [Δ, Disc.Placeable]
    right; right
    apply leg_disc_placeable
    rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · right
      rw [h1, discLetters_append, List.length_append]
      refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
      · rw [Nat.add_sub_cancel_left, f1, h2, discLetters_append, List.length_append]; omega
      · rw [Nat.add_sub_cancel_left]; exact pl1 a' d₂ h2
    · left
      show (discLetters Cat ws d₁).length ≤ (discLetters Cat ws (dualItems c.1)).length
      rw [h1, discLetters_append, List.length_append]; omega

theorem close_ok (da : Disc Letter (Piece P)) {x₁ x₂ : List Item} (cc dd : List Item × List Item) {Y : Word}
    (hs1 : x₂ = cc.1 ++ cc.2) (hs2 : cc.2 = dd.1 ++ dd.2) (v1 : da.Valid (plusKinds Cat ws))
    (p1 : da.port = discLetters Cat ws x₁) (f1 : Disc.front (plusKinds Cat ws) da = discLetters Cat ws x₂)
    (pl1 : ∀ c₁ c₂, x₂ = c₁ ++ c₂ → da.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length)
    (eY : discLetters Cat ws dd.1 = Y ++ WordNode.dualWord Y) (pc : CExpr P.R.signature) :
    let Δ : Disc Letter (Piece P) := .pairing da (discLetters Cat ws cc.1) Y (discLetters Cat ws dd.2)
      ⟨.pairing, pc, Y ++ WordNode.dualWord Y, []⟩
    Δ.Valid (plusKinds Cat ws) ∧ Δ.port = discLetters Cat ws x₁ ∧
      Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws (cc.1 ++ dd.2) ∧
      ∀ d₁ d₂, cc.1 ++ dd.2 = d₁ ++ d₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws d₁).length := by
  intro Δ
  simp only [Δ]
  have fA : Disc.front (plusKinds Cat ws) da = discLetters Cat ws cc.1 ++ (Y ++ WordNode.dualWord Y) ++
      discLetters Cat ws dd.2 := by
    rw [f1, hs1, hs2, discLetters_append, discLetters_append, eY]; simp
  have lY : (Y ++ WordNode.dualWord Y).length = 2 * Y.length := by simp [len_dualWord]; omega
  refine ⟨⟨v1, by rw [fA, dualStr_eq]; simp, rfl, by show _ = _ ++ dualStr (plusKinds Cat ws) _; rw [dualStr_eq]; rfl, rfl⟩, p1,
    by simp [Disc.front, discLetters_append], fun d₁ d₂ e => ?_⟩
  simp only [Disc.Placeable, Disc.front, List.length_append]
  rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · by_cases h0 : (discLetters Cat ws a').length = 0
    · right; right; left
      rw [h1, discLetters_append, List.length_append, h0, Nat.add_zero]
      exact ⟨le_rfl, pl1 cc.1 cc.2 hs1⟩
    · right; right; right
      rw [h1, discLetters_append, List.length_append]
      refine ⟨by omega, ?_⟩
      have := pl1 (cc.1 ++ dd.1 ++ a') d₂ (by rw [hs1, hs2, h2]; simp)
      rw [discLetters_append, discLetters_append, eY, List.length_append, List.length_append, lY] at this
      rw [show (discLetters Cat ws cc.1).length + (discLetters Cat ws a').length + 2 * Y.length =
        (discLetters Cat ws cc.1).length + 2 * Y.length + (discLetters Cat ws a').length by omega]
      exact this
  · by_cases h0 : (discLetters Cat ws d₁).length = 0
    · left; exact h0
    · right; right; left
      refine ⟨by rw [h1, discLetters_append, List.length_append]; omega, pl1 d₁ (c' ++ cc.2) (by rw [hs1, h1]; simp)⟩

theorem comp_ok {na nm : NodeParts P} {xa ya xm ym : List Item}
    (oka : PartsOK Cat ws na xa ya) (okm : PartsOK Cat ws nm xm ym)
    (hw : discLetters Cat ws ya = discLetters Cat ws xm) :
    PartsOK Cat ws (compParts Cat ws na nm) xa ym := by
  unfold compParts
  split
  · next l b hl hb =>
    split_ifs with h0
    · obtain ⟨i1, t1, s1, g1⟩ := oka.2.2 l hl
      obtain ⟨vb, sb, fb, pb⟩ := okm.2.1 b hb
      refine partsOK_discParts Cat ws ⟨⟨vb, i1, t1, rfl, by rw [g1, hw, sb], .inl h0⟩, s1, fb, fun c₁ c₂ e => ?_⟩
      simp only [Disc.Placeable]
      right; right; exact pb c₁ c₂ e
    · exact partsOK_none Cat ws _ _
  · exact partsOK_none Cat ws _ _

/-- **A local tensor in its port without parts is a juxtaposition of identities**: equal to the identity of its
source, which is its target. -/
theorem InPort.zero_equiv {W' A' : Type} {K : Kinds W' A'} :
    ∀ {t : Term W' A'}, InPort K t → t.atoms = 0 → Term.Equiv K t (.ident (t.src K)) ∧ t.tgt K = t.src K
  | _, .ident _, _ => ⟨.refl _, rfl⟩
  | _, .cup _, h => by simp [Term.atoms] at h
  | _, .atom _ _, h => by simp [Term.atoms] at h
  | _, .tensor hf hg, h => by
      simp only [Term.atoms, Nat.add_eq_zero_iff] at h
      obtain ⟨ef, tf⟩ := InPort.zero_equiv hf h.1
      obtain ⟨eg, tg⟩ := InPort.zero_equiv hg h.2
      exact ⟨.trans (.tensor ef eg) (.symm (.ident_append _ _)), by simp [Term.tgt, Term.src, tf, tg]⟩

/-- **A disc followed by a regrouping of its front** has the right parts. -/
theorem regroup_ok {na nb : NodeParts P} {xa ya xb yb : List Item}
    (oka : PartsOK Cat ws na xa ya) (okb : PartsOK Cat ws nb xb yb)
    (hw : discLetters Cat ws ya = discLetters Cat ws xb) :
    PartsOK Cat ws (regroupParts Cat ws na nb (some yb)) xa yb := by
  unfold regroupParts
  split
  · next Δ t T hΔ ht hT =>
    cases hT
    split_ifs with h0
    · obtain ⟨v, hp, hf, -⟩ := oka.1 Δ hΔ
      obtain ⟨ip, -, ts, tt⟩ := okb.2.2 t ht
      have e := (InPort.zero_equiv ip h0.1).2
      exact partsOK_discParts Cat ws ⟨v, hp, by rw [hf, hw, ← ts, ← e, tt], h0.2⟩
    · exact comp_ok Cat ws oka okb hw
  · exact comp_ok Cat ws oka okb hw

/-! ## The disc of the map of a rotated form -/


theorem sideColours_colour : ∀ (o : Option (RotSide P)), ∀ a ∈ rotSideColours Cat o, (plusKinds Cat ws).colour a
  | none, a, h => by simp [rotSideColours] at h
  | some sp, a, h => by
      simp only [rotSideColours, colourPair, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨sp.side, true, rfl⟩
      · exact ⟨sp.side, false, rfl⟩

theorem sideChi_typed (q : ℕ × Bool) : ∀ o : Option (RotSide P), (sideChi Cat ws q o).Typed (plusKinds Cat ws)
  | none => trivial
  | some sp => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by
      simp [sideChi, Term.src, Term.tgt, plusKinds, crossPiece, crossDualPiece]⟩

theorem sideChi_crossings (q : ℕ × Bool) : ∀ o : Option (RotSide P), Crossings (plusKinds Cat ws) (sideChi Cat ws q o)
  | none => .ident _
  | some sp => .comp (.tensor (.ident _) (.atom _ rfl)) (.tensor (.atom _ rfl) (.ident _))

theorem rotChi_src (oR oL : Option (RotSide P)) (q : ℕ × Bool) :
    (rotChi Cat ws oR oL q).src (plusKinds Cat ws) = (rotSideColours Cat oR ++ rotSideColours Cat oL) ++ Cat.pws ws [q] := by
  simp [rotChi, Term.src, sideChi_src]

theorem rotChi_tgt (oR oL : Option (RotSide P)) (q : ℕ × Bool) :
    (rotChi Cat ws oR oL q).tgt (plusKinds Cat ws) = Cat.pws ws [q] ++ (rotSideColours Cat oR ++ rotSideColours Cat oL) := by
  simp [rotChi, Term.tgt, sideChi_tgt]

theorem rotChi_typed (oR oL : Option (RotSide P)) (q : ℕ × Bool) : (rotChi Cat ws oR oL q).Typed (plusKinds Cat ws) :=
  ⟨⟨trivial, sideChi_typed Cat ws q oL⟩, ⟨sideChi_typed Cat ws q oR, trivial⟩, by
    simp [Term.src, Term.tgt, sideChi_src, sideChi_tgt]⟩

theorem rotChi_crossings (oR oL : Option (RotSide P)) (q : ℕ × Bool) :
    Crossings (plusKinds Cat ws) (rotChi Cat ws oR oL q) :=
  .comp (.tensor (.ident _) (sideChi_crossings Cat ws q oL)) (.tensor (sideChi_crossings Cat ws q oR) (.ident _))

/-! ## The wraps -/

theorem rotWraps_port (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (hp : Δ.port = rotSideColours Cat oR ++ rotSideColours Cat oL) :
    ∀ D, (rotWraps Cat ws oR oL D Δ).port = rotSideColours Cat oR ++ rotSideColours Cat oL
  | [] => hp
  | _ :: _ => rfl

theorem rotWraps_front (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : ∀ D,
    Disc.front (plusKinds Cat ws) (rotWraps Cat ws oR oL D Δ) =
      Cat.pws ws D ++ (Disc.front (plusKinds Cat ws) Δ ++ WordNode.dualWord (Cat.pws ws D))
  | [] => by simp [rotWraps, PlusCatalogue.pws, WordNode.dualWord]
  | q :: D => by
      have ih := rotWraps_front oR oL Δ D
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      rw [Disc.front, ih, dualStr_eq]
      have e : Cat.pws ws (q :: D) = Cat.pws ws [q] ++ Cat.pws ws D := by simp [PlusCatalogue.pws]
      rw [e, WordNode.dualWord_append]
      simp

theorem rotWraps_valid (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hv : Δ.Valid (plusKinds Cat ws))
    (hp : Δ.port = rotSideColours Cat oR ++ rotSideColours Cat oL) :
    ∀ D, (∀ q ∈ D, ∀ a ∈ Cat.pws ws [q], ¬ (plusKinds Cat ws).colour a) →
      (rotWraps Cat ws oR oL D Δ).Valid (plusKinds Cat ws)
  | [], _ => hv
  | q :: D, hc => by
      have ih := rotWraps_valid oR oL Δ hv hp D (fun q' h => hc q' (List.mem_cons_of_mem _ h))
      have hp' := rotWraps_port Cat ws oR oL Δ hp D
      simp only [rotWraps, List.foldr_cons] at ih hp' ⊢
      refine ⟨ih, rotChi_crossings Cat ws oR oL q, rotChi_typed Cat ws oR oL q, rotChi_src Cat ws oR oL q, ?_, ?_,
        hc q List.mem_cons_self⟩
      · rw [rotChi_tgt, hp']
      · intro a ha
        rw [hp'] at ha
        rcases List.mem_append.mp ha with h | h
        · exact sideColours_colour Cat ws oR a h
        · exact sideColours_colour Cat ws oL a h

theorem pws_length_cons (q : ℕ × Bool) (D : List (ℕ × Bool)) :
    (Cat.pws ws (q :: D)).length = (Cat.pws ws [q]).length + (Cat.pws ws D).length := by
  simp [PlusCatalogue.pws]

theorem rotWraps_placeable_in (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : ∀ (D : List (ℕ × Bool)) (n : ℕ),
    n ≤ (Disc.front (plusKinds Cat ws) Δ).length → Δ.Placeable (plusKinds Cat ws) n →
      (rotWraps Cat ws oR oL D Δ).Placeable (plusKinds Cat ws) ((Cat.pws ws D).length + n)
  | [], n, _, h => by simpa [rotWraps, PlusCatalogue.pws] using h
  | q :: D, n, hn, h => by
      have ih := rotWraps_placeable_in oR oL Δ D n hn h
      have hf := rotWraps_front Cat ws oR oL Δ D
      simp only [rotWraps, List.foldr_cons] at ih hf ⊢
      simp only [Disc.Placeable]
      right; right
      rw [pws_length_cons Cat ws q D, hf]
      simp only [List.length_append, len_dualWord]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (Cat.pws ws [q]).length + (Cat.pws ws D).length + n - (Cat.pws ws [q]).length =
        (Cat.pws ws D).length + n by omega]
      exact ih

theorem rotWraps_placeable_out (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) :
    ∀ (D₁ D₂ : List (ℕ × Bool)),
      (rotWraps Cat ws oR oL (D₁ ++ D₂) Δ).Placeable (plusKinds Cat ws)
        ((Cat.pws ws (D₁ ++ D₂)).length + (Disc.front (plusKinds Cat ws) Δ).length + (Cat.pws ws D₂).length)
  | [], D₂ => by
      apply Disc.placeable_end
      rw [rotWraps_front]
      simp only [List.nil_append, List.length_append, len_dualWord]
      omega
  | q :: D₁, D₂ => by
      have ih := rotWraps_placeable_out oR oL Δ D₁ D₂
      have hf := rotWraps_front Cat ws oR oL Δ (D₁ ++ D₂)
      have hDl : (Cat.pws ws (D₁ ++ D₂)).length = (Cat.pws ws D₁).length + (Cat.pws ws D₂).length := by
        simp [PlusCatalogue.pws]
      simp only [List.cons_append, rotWraps, List.foldr_cons] at ih hf ⊢
      simp only [Disc.Placeable]
      right; right
      rw [pws_length_cons Cat ws q (D₁ ++ D₂), hf]
      simp only [List.length_append, len_dualWord]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (Cat.pws ws [q]).length + (Cat.pws ws (D₁ ++ D₂)).length + (Disc.front (plusKinds Cat ws) Δ).length +
          (Cat.pws ws D₂).length - (Cat.pws ws [q]).length =
        (Cat.pws ws (D₁ ++ D₂)).length + (Disc.front (plusKinds Cat ws) Δ).length + (Cat.pws ws D₂).length by omega]
      exact ih

/-! ## The inclusions and their adjoints -/

theorem layer_placeable (p : Word) (t : Term Letter (Piece P)) (Δ : Disc Letter (Piece P)) (n : ℕ)
    (hn : n ≤ (Disc.front (plusKinds Cat ws) Δ).length) (h : Δ.Placeable (plusKinds Cat ws) n) :
    (Disc.local p (some t) (.disc Δ .nil)).Placeable (plusKinds Cat ws) n := by
  simp only [Disc.Placeable, Body.Placeable]
  exact Or.inr (Or.inr (Or.inl ⟨hn, h⟩))

theorem layer_front (p : Word) (t : Term Letter (Piece P)) (Δ : Disc Letter (Piece P)) :
    Disc.front (plusKinds Cat ws) (Disc.local p (some t) (.disc Δ .nil)) = Disc.front (plusKinds Cat ws) Δ := by
  simp [Disc.front, Body.front]

theorem inclR_front (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) :
    Disc.front (plusKinds Cat ws) (inclR oR oL Δ) = Disc.front (plusKinds Cat ws) Δ := by
  cases oR <;> simp [inclR, layer_front]

theorem inclL_front (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) :
    Disc.front (plusKinds Cat ws) (inclL Cat oR oL Δ) = Disc.front (plusKinds Cat ws) Δ := by
  cases oL <;> simp [inclL, layer_front]

theorem adjL_front (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) :
    Disc.front (plusKinds Cat ws) (adjL Cat oR oL Δ) = Disc.front (plusKinds Cat ws) Δ := by
  cases oL <;> simp [adjL, layer_front]

theorem adjR_front (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) :
    Disc.front (plusKinds Cat ws) (adjR Cat oR oL Δ) = Disc.front (plusKinds Cat ws) Δ := by
  cases oR <;> simp [adjR, layer_front]

theorem inclR_placeable (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (n : ℕ)
    (hn : n ≤ (Disc.front (plusKinds Cat ws) Δ).length) (h : Δ.Placeable (plusKinds Cat ws) n) :
    (inclR oR oL Δ).Placeable (plusKinds Cat ws) n := by
  cases oR
  · exact h
  · exact layer_placeable Cat ws _ _ Δ n hn h

theorem inclL_placeable (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (n : ℕ)
    (hn : n ≤ (Disc.front (plusKinds Cat ws) Δ).length) (h : Δ.Placeable (plusKinds Cat ws) n) :
    (inclL Cat oR oL Δ).Placeable (plusKinds Cat ws) n := by
  cases oL
  · exact h
  · exact layer_placeable Cat ws _ _ Δ n hn h

theorem adjL_placeable (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (n : ℕ)
    (hn : n ≤ (Disc.front (plusKinds Cat ws) Δ).length) (h : Δ.Placeable (plusKinds Cat ws) n) :
    (adjL Cat oR oL Δ).Placeable (plusKinds Cat ws) n := by
  cases oL
  · exact h
  · exact layer_placeable Cat ws _ _ Δ n hn h

theorem adjR_placeable (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (n : ℕ)
    (hn : n ≤ (Disc.front (plusKinds Cat ws) Δ).length) (h : Δ.Placeable (plusKinds Cat ws) n) :
    (adjR Cat oR oL Δ).Placeable (plusKinds Cat ws) n := by
  cases oR
  · exact h
  · exact layer_placeable Cat ws _ _ Δ n hn h

theorem adjR_port (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hR : SideOK Cat oR)
    (hp : Δ.port = sideTgt oR ++ sideTgt oL) :
    (adjR Cat oR oL Δ).port = rotSideColours Cat oR ++ sideTgt oL := by
  cases oR
  · simpa [adjR, sideTgt, rotSideColours] using hp
  · rfl

theorem adjR_valid (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hR : SideOK Cat oR)
    (hv : Δ.Valid (plusKinds Cat ws)) (hp : Δ.port = sideTgt oR ++ sideTgt oL) :
    (adjR Cat oR oL Δ).Valid (plusKinds Cat ws) := by
  cases oR with
  | none => exact hv
  | some sp =>
      obtain ⟨-, kA, -, hAs⟩ := hR
      refine ⟨⟨hv, trivial⟩, .tensor (.atom _ kA) (.ident _), ⟨trivial, trivial⟩, ?_, ?_, Or.inl (by simp [Term.atoms])⟩
      · simp [Term.src, plusKinds, hAs]
      · simp [Term.tgt, plusKinds, Body.src, hp, sideTgt]

theorem adjL_port (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hL : SideOK Cat oL)
    (hp : Δ.port = rotSideColours Cat oR ++ sideTgt oL) :
    (adjL Cat oR oL Δ).port = rotSideColours Cat oR ++ rotSideColours Cat oL := by
  cases oL
  · simpa [adjL, sideTgt, rotSideColours] using hp
  · rfl

theorem adjL_valid (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hL : SideOK Cat oL)
    (hv : Δ.Valid (plusKinds Cat ws)) (hp : Δ.port = rotSideColours Cat oR ++ sideTgt oL) :
    (adjL Cat oR oL Δ).Valid (plusKinds Cat ws) := by
  cases oL with
  | none => exact hv
  | some sp =>
      obtain ⟨-, kA, -, hAs⟩ := hL
      refine ⟨⟨hv, trivial⟩, .tensor (.ident _) (.atom _ kA), ⟨trivial, trivial⟩, ?_, ?_, Or.inl (by simp [Term.atoms])⟩
      · simp [Term.src, plusKinds, hAs]
      · simp [Term.tgt, plusKinds, Body.src, hp, sideTgt]

theorem inclL_port (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (hp : Δ.port = rotSideColours Cat oR ++ rotSideColours Cat oL) :
    (inclL Cat oR oL Δ).port = rotSideColours Cat oR ++ sideSrc oL := by
  cases oL
  · simpa [inclL, sideSrc, rotSideColours] using hp
  · rfl

theorem inclL_valid (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hL : SideOK Cat oL)
    (hv : Δ.Valid (plusKinds Cat ws)) (hp : Δ.port = rotSideColours Cat oR ++ rotSideColours Cat oL) :
    (inclL Cat oR oL Δ).Valid (plusKinds Cat ws) := by
  cases oL with
  | none => exact hv
  | some sp =>
      obtain ⟨kI, -, hIt, -⟩ := hL
      refine ⟨⟨hv, trivial⟩, .tensor (.ident _) (.atom _ kI), ⟨trivial, trivial⟩, ?_, ?_, Or.inl (by simp [Term.atoms])⟩
      · simp [Term.src, plusKinds]
      · simp [Term.tgt, plusKinds, Body.src, hp, rotSideColours, hIt]

theorem inclR_port (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (hp : Δ.port = rotSideColours Cat oR ++ sideSrc oL) :
    (inclR oR oL Δ).port = sideSrc oR ++ sideSrc oL := by
  cases oR
  · simpa [inclR, sideSrc, rotSideColours] using hp
  · rfl

theorem inclR_valid (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (hR : SideOK Cat oR)
    (hv : Δ.Valid (plusKinds Cat ws)) (hp : Δ.port = rotSideColours Cat oR ++ sideSrc oL) :
    (inclR oR oL Δ).Valid (plusKinds Cat ws) := by
  cases oR with
  | none => exact hv
  | some sp =>
      obtain ⟨kI, -, hIt, -⟩ := hR
      refine ⟨⟨hv, trivial⟩, .tensor (.atom _ kI) (.ident _), ⟨trivial, trivial⟩, ?_, ?_, Or.inl (by simp [Term.atoms])⟩
      · simp [Term.src, plusKinds, sideSrc]
      · simp [Term.tgt, plusKinds, Body.src, hp, rotSideColours, hIt]

/-! ## The disc -/

/-- The string of the ports wrapped in a rotation is the dual of the string of the items. -/
theorem pws_rotPorts (c₁ : List Item) :
    Cat.pws ws (rotPorts Cat ws c₁) = WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) := by
  rcases h : dualPorts (Cat.ports ws c₁) with _ | ⟨q, D⟩
  · have h0 : Cat.ports ws c₁ = [] := by simpa [dualPorts] using h
    simp only [rotPorts, h]
    rw [h0]
    simp [PlusCatalogue.pws, word_emptyPort, WordNode.dualWord]
  · simp only [rotPorts, h]
    rw [← h, pws_dualPorts]

theorem mem_pws_rotPorts {c₁ : List Item} {q : ℕ × Bool} (hq : q ∈ rotPorts Cat ws c₁) {a : Letter}
    (ha : a ∈ Cat.pws ws [q]) : a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) := by
  rw [← pws_rotPorts]
  simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
  exact List.mem_flatMap.mpr ⟨q, hq, ha⟩

/-- **The disc of the map of a rotated form is a disc of the family**, from the wires of the sides to the items
`c₂ c₁`, a cup placeable at every gap of the items, when the disc of the map goes from the wires of the targets of the
sides to the items `c₁ c₂` with a cup placeable at every gap, and the letters of `c₁` are auxiliary. -/
theorem rotDisc_ok (oR oL : Option (RotSide P)) (hR : SideOK Cat oR) (hL : SideOK Cat oL) (c₁ c₂ : List Item)
    (dJ : Disc Letter (Piece P)) (hv : dJ.Valid (plusKinds Cat ws)) (hp : dJ.port = sideTgt oR ++ sideTgt oL)
    (hf : Disc.front (plusKinds Cat ws) dJ = discLetters Cat ws (c₁ ++ c₂))
    (hpl : ∀ d₁ d₂, c₁ ++ c₂ = d₁ ++ d₂ → dJ.Placeable (plusKinds Cat ws) (discLetters Cat ws d₁).length)
    (hc : ∀ a ∈ discLetters Cat ws c₁, ¬ (plusKinds Cat ws).colour a) :
    (rotDisc Cat ws oR oL c₁ c₂ dJ).Valid (plusKinds Cat ws) ∧
      (rotDisc Cat ws oR oL c₁ c₂ dJ).port = sideSrc oR ++ sideSrc oL ∧
      Disc.front (plusKinds Cat ws) (rotDisc Cat ws oR oL c₁ c₂ dJ) = discLetters Cat ws (c₂ ++ c₁) ∧
      ∀ d₁ d₂, c₂ ++ c₁ = d₁ ++ d₂ →
        (rotDisc Cat ws oR oL c₁ c₂ dJ).Placeable (plusKinds Cat ws) (discLetters Cat ws d₁).length := by
  have e : ∀ l, Cat.pws ws (Cat.ports ws l) = discLetters Cat ws l := fun _ => rfl
  unfold rotDisc
  simp only [e]
  set Y := discLetters Cat ws c₁ with hY
  set D := rotPorts Cat ws c₁ with hD
  set A := adjL Cat oR oL (adjR Cat oR oL dJ) with hA
  have pR := adjR_port Cat oR oL dJ hR hp
  have vA := adjL_valid Cat ws oR oL _ hL (adjR_valid Cat ws oR oL dJ hR hv hp) pR
  have pA := adjL_port Cat oR oL _ hL pR
  have fA : Disc.front (plusKinds Cat ws) A = Y ++ discLetters Cat ws c₂ := by
    rw [hA, adjL_front, adjR_front, hf, discLetters_append]
  have hcD : ∀ q ∈ D, ∀ a ∈ Cat.pws ws [q], ¬ (plusKinds Cat ws).colour a := fun q hq a ha =>
    not_colour_dualWord Cat ws hc a (mem_pws_rotPorts Cat ws hq ha)
  have vW := rotWraps_valid Cat ws oR oL A vA pA D hcD
  have pW := rotWraps_port Cat ws oR oL A pA D
  have hpD : Cat.pws ws D = WordNode.dualWord Y := pws_rotPorts Cat ws c₁
  have fW : Disc.front (plusKinds Cat ws) (rotWraps Cat ws oR oL D A) =
      WordNode.dualWord Y ++ (Y ++ discLetters Cat ws c₂ ++ Y) := by
    rw [rotWraps_front, fA, hpD, dualWord_dualWord_disc]
  have vL := inclL_valid Cat ws oR oL _ hL vW pW
  have pL := inclL_port Cat oR oL _ pW
  have vR := inclR_valid Cat ws oR oL _ hR vL pL
  have pRR := inclR_port Cat oR oL _ pL
  have fO : Disc.front (plusKinds Cat ws) (inclR oR oL (inclL Cat oR oL (rotWraps Cat ws oR oL D A))) =
      WordNode.dualWord Y ++ (Y ++ discLetters Cat ws c₂ ++ Y) := by
    rw [inclR_front, inclL_front, fW]
  have lO : ∀ n, n ≤ (Disc.front (plusKinds Cat ws) (rotWraps Cat ws oR oL D A)).length →
      (rotWraps Cat ws oR oL D A).Placeable (plusKinds Cat ws) n →
      (inclR oR oL (inclL Cat oR oL (rotWraps Cat ws oR oL D A))).Placeable (plusKinds Cat ws) n := fun n hn h =>
    inclR_placeable Cat ws oR oL _ n (by rw [inclL_front]; exact hn) (inclL_placeable Cat ws oR oL _ n hn h)
  have lW : (Disc.front (plusKinds Cat ws) (rotWraps Cat ws oR oL D A)).length =
      Y.length + (Y.length + (discLetters Cat ws c₂).length + Y.length) := by
    rw [fW]; simp only [List.length_append, len_dualWord]
  refine ⟨⟨vR, fO.trans ?_, rfl, by show _ = _ ++ dualStr (plusKinds Cat ws) _; rw [dualStr_eq, dualWord_dualWord_disc]; rfl,
    rfl⟩, pRR, ?_, fun d₁ d₂ e => ?_⟩
  · rw [dualStr_eq, dualWord_dualWord_disc]; simp
  · show [] ++ (discLetters Cat ws c₂ ++ Y) = _
    rw [discLetters_append]; rfl
  · simp only [Disc.Placeable, Disc.front, List.length_append, List.length_nil, len_dualWord]
    by_cases h0 : (discLetters Cat ws d₁).length = 0
    · left; exact h0
    right; right; right
    refine ⟨by omega, ?_⟩
    rcases List.append_eq_append_iff.mp e with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · -- the gap falls in `c₁`, after the front of the map
      have hports : Cat.ports ws c₁ = Cat.ports ws a' ++ Cat.ports ws d₂ := by
        rw [h2]; simp [PlusCatalogue.ports]
      have hlen1 : (discLetters Cat ws d₁).length = (discLetters Cat ws c₂).length + (discLetters Cat ws a').length := by
        rw [h1, discLetters_append, List.length_append]
      have hla : (discLetters Cat ws a').length ≤ Y.length := by
        rw [hY, h2, discLetters_append, List.length_append]; omega
      have hsplit : ∃ D₁ D₂, D = D₁ ++ D₂ ∧ (Cat.pws ws D₂).length = (discLetters Cat ws a').length := by
        rcases hD0 : dualPorts (Cat.ports ws c₁) with _ | ⟨q0, D0⟩
        · refine ⟨D, [], by simp, ?_⟩
          have h0 : Cat.ports ws c₁ = [] := by simpa [dualPorts] using hD0
          rw [hports] at h0
          have : Cat.ports ws a' = [] := (List.append_eq_nil_iff.mp h0).1
          simp [PlusCatalogue.pws, discLetters, this]
        · refine ⟨dualPorts (Cat.ports ws d₂), dualPorts (Cat.ports ws a'), ?_, ?_⟩
          · rw [hD]; simp only [rotPorts, hD0]
            rw [← hD0, hports]; simp [dualPorts]
          · rw [pws_dualPorts, len_dualWord]; rfl
      obtain ⟨D₁, D₂, hD12, hlen⟩ := hsplit
      have := rotWraps_placeable_out Cat ws oR oL A D₁ D₂
      rw [← hD12, hpD, len_dualWord, fA, hlen, List.length_append] at this
      have hle := lO _ (by rw [lW]; omega) this
      rw [hlen1]
      rw [show (discLetters Cat ws c₂).length + (discLetters Cat ws a').length + 2 * Y.length =
        Y.length + (Y.length + (discLetters Cat ws c₂).length) + (discLetters Cat ws a').length by omega]
      exact hle
    · -- the gap falls in `c₂`, inside the front of the map
      have hlen1 : (discLetters Cat ws c₂).length = (discLetters Cat ws d₁).length + (discLetters Cat ws c').length := by
        rw [h1, discLetters_append, List.length_append]
      have hfJ : (Disc.front (plusKinds Cat ws) dJ).length = Y.length + (discLetters Cat ws c₂).length := by
        rw [hf, discLetters_append, List.length_append]
      have hq : Y.length + (discLetters Cat ws d₁).length ≤ (Disc.front (plusKinds Cat ws) A).length := by
        rw [fA, List.length_append]; omega
      have hpq := hpl (c₁ ++ d₁) c' (by rw [h1]; simp)
      rw [discLetters_append, List.length_append] at hpq
      have hpA : A.Placeable (plusKinds Cat ws) (Y.length + (discLetters Cat ws d₁).length) := by
        rw [hA]
        refine adjL_placeable Cat ws oR oL _ _ (by rw [adjR_front]; omega)
          (adjR_placeable Cat ws oR oL _ _ (by omega) hpq)
      have := rotWraps_placeable_in Cat ws oR oL A D _ hq hpA
      rw [hpD, len_dualWord] at this
      have hle := lO _ (by rw [lW]; omega) this
      rw [show (discLetters Cat ws d₁).length + 2 * Y.length =
        Y.length + (Y.length + (discLetters Cat ws d₁).length) by omega]
      exact hle


/-- **The wires of a side are wires of the kit**: the wire at which it is applied and the wire of its target. -/
def SideWires (K : RecordKit) : Option (RotSide P) → Prop
  | none => True
  | some sp => (∃ w, sp.incl.src = Cat.wl (K.wire w)) ∧ ∃ w, sp.adj.tgt = Cat.wl (K.wire w)



theorem SideSpec.ok {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT o) :
    SideOK Cat o ∧ SideWires Cat K o ∧ sideSrc o = Cat.flatW uS ∧ sideTgt o = Cat.flatW uT := by
  cases o with
  | none => obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, trivial, rfl, rfl⟩
  | some sp =>
      obtain ⟨a, b, N, x, y, rfl, rfl, ⟨w, hw⟩, ⟨w', hw'⟩, -, -, -, -, -, -, rfl⟩ := h
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨w, by simp [hw]⟩, ⟨w', by simp [hw']⟩⟩, ?_, ?_⟩ <;>
        simp [sideSrc, sideTgt, PlusCatalogue.flatW]

theorem rotPorts_ne_nil (c₁ : List Item) : rotPorts Cat ws c₁ ≠ [] := by
  unfold rotPorts; split <;> simp_all

/-- The port of the disc of a rotated form is the string of the wires of its two sides. -/
theorem rotDisc_port (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P)) :
    (rotDisc Cat ws oR oL c₁ c₂ dJ).port = sideSrc oR ++ sideSrc oL := by
  obtain ⟨q, D, hD⟩ := List.exists_cons_of_ne_nil (rotPorts_ne_nil Cat ws c₁)
  have hW : (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))).port =
      rotSideColours Cat oR ++ rotSideColours Cat oL := by rw [hD]; rfl
  show (inclR oR oL _).port = _
  exact inclR_port Cat oR oL _ (inclL_port Cat oR oL _ hW)

/-- **The items of a node `.rotMap tR tL j k`**, from those of its two sides and of the map `j`. -/
theorem rotMap_legs_disc (K : RecordKit) (r : Record) {i tR tL j k : ℕ} (hi : i < r.exprs.length)
    (he : r.exprs[i] = .rotMap tR tL j k) {src tgt : List Item} (hL : r.exprLegs K i = some (src, tgt)) :
    ∃ xR xL xJ cJ cR cL cLt cRt, tR < i ∧ tL < i ∧ j < i ∧ r.exprLegs K tR = some xR ∧ r.exprLegs K tL = some xL ∧
      r.exprLegs K j = some xJ ∧ splitItems r.program k xJ.2 = some cJ ∧
      splitItems r.program ((itemsWord r.program xR.1).length - k) xR.1 = some cR ∧
      splitItems r.program ((itemsWord r.program xL.1).length - k) xL.1 = some cL ∧
      splitItems r.program k xL.2 = some cLt ∧ splitItems r.program k xR.2 = some cRt ∧
      (itemsWord r.program cL.2 = WordNode.dualWord (itemsWord r.program cJ.1) ∧
        itemsWord r.program cR.1 ++ itemsWord r.program xL.2 = itemsWord r.program xR.1 ++ itemsWord r.program cLt.2 ∧
        itemsWord r.program xR.2 ++ itemsWord r.program cLt.2 =
          WordNode.dualWord (itemsWord r.program cJ.1) ++ itemsWord r.program xJ.1 ∧
        itemsWord r.program cR.2 = WordNode.dualWord (itemsWord r.program cJ.1) ∧
        itemsWord r.program cLt.1 = WordNode.dualWord (itemsWord r.program cJ.1) ∧
        itemsWord r.program cRt.1 = WordNode.dualWord (itemsWord r.program cJ.1)) ∧
      src = cR.1 ++ cL.1 ∧ tgt = cJ.2 ++ cJ.1 := by
  have h := exprLegs_eq K r i hi
  rw [hL, he] at h
  replace h := h.symm
  simp only [ENode.legs, Option.bind_eq_some_iff] at h
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, hc⟩ := h
  obtain ⟨hR, hxR⟩ := envSome' hxR
  obtain ⟨hL', hxL⟩ := envSome' hxL
  obtain ⟨hJ, hxJ⟩ := envSome' hxJ
  split_ifs at hc with hcond
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc).symm
  exact ⟨xR, xL, xJ, cJ, cR, cL, cLt, cRt, hR, hL', hJ, hxR, hxL, hxJ, hcJ, hcR, hc_l, hcLt, hcRt, hcond, rfl, rfl⟩


theorem inprog {Cat' : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
    {leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record} (H : ValueHyps Cat' dimE K wk m leg' r)
    (j : ℕ) (hj : j < r.exprs.length) (x : List Item × List Item) (hx : r.exprLegs K j = some x) :
    ∀ it ∈ x.1 ++ x.2, it.InProgram r.program := by
  obtain ⟨s, t, h, -, -, hin⟩ := H.typed j hj
  rw [hx] at h
  cases h
  exact hin

variable {Cat leg} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ} {r : Record}


/-- **The disc of a rotated form is a disc of the family** (Lemma 14.43, the proof): for a well-typed record whose items
carry no colour letter, where the disc of the map `j` of the form is right for its items, the disc of the node
`.rotMap tR tL j k` goes from the letters of the items of its source to those of its target, and a cup can be placed at
every gap of the items of its target. -/
theorem rotMap_ok (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) {i tR tL j k : ℕ}
    (hi : i < r.exprs.length) (he : r.exprs[i] = .rotMap tR tL j k) {src tgt : List Item}
    (hL : r.exprLegs K i = some (src, tgt)) {dJ : Option (Disc Letter (Piece P))}
    (hJ : ∀ S T, r.exprLegs K j = some (S, T) → ∀ Δ, dJ = some Δ →
      Δ.Valid (plusKinds Cat r.program) ∧ Δ.port = discLetters Cat r.program S ∧
      Disc.front (plusKinds Cat r.program) Δ = discLetters Cat r.program T ∧
      ∀ c₁ c₂, T = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat r.program) (discLetters Cat r.program c₁).length) :
    ∀ Δ, rotMapDisc Cat r.program leg K (r.exprLegs K) dJ i tR tL j k = some Δ →
      Δ.Valid (plusKinds Cat r.program) ∧ Δ.port = discLetters Cat r.program src ∧
      Disc.front (plusKinds Cat r.program) Δ = discLetters Cat r.program tgt ∧
      ∀ c₁ c₂, tgt = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat r.program) (discLetters Cat r.program c₁).length := by
  intro Δ hΔ
  obtain ⟨xR, xL, xJ, cJ, cR, cL, cLt, cRt, hR, hL', hJl, hxR, hxL, hxJ, hcJ, hcR, hc_l, hcLt, hcRt,
    ⟨-, -, t3, -, -, t6⟩, rfl, rfl⟩ := rotMap_legs_disc K r hi he hL
  obtain ⟨dJ', lR, lL, lJ, cJ', cR', cL', cLt', cRt', oR, oL, rfl, e2, e3, e4, f1, f2, f3, f4, f5, -, sR, sL, rfl⟩ :=
    rotMapDisc_eq_some Cat r.program leg hΔ
  rw [hxR, Option.some.injEq] at e2
  rw [hxL, Option.some.injEq] at e3
  rw [hxJ, Option.some.injEq] at e4
  subst e2 e3 e4
  rw [hcJ, Option.some.injEq] at f1
  rw [hcR, Option.some.injEq] at f2
  rw [hc_l, Option.some.injEq] at f3
  rw [hcLt, Option.some.injEq] at f4
  rw [hcRt, Option.some.injEq] at f5
  subst f1 f2 f3 f4 f5
  have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
      discLetters Cat r.program l = Cat.flatW (itemsWord r.program l) :=
    pws_ports H.pieces H.laws.dims.wl
  obtain ⟨vJ, pJ, fJ, plJ⟩ := hJ xJ.1 xJ.2 hxJ dJ' rfl
  obtain ⟨okR, -, srcR, tgtR⟩ := sR.ok
  obtain ⟨okL, -, srcL, tgtL⟩ := sL.ok
  have inJ := inprog H j (by omega) xJ hxJ
  have inR := inprog H tR (by omega) xR hxR
  have inL := inprog H tL (by omega) xL hxL
  have inI := inprog H i hi _ hL
  obtain ⟨sJ, -⟩ := splitItems_spec r.program k xJ.2 cJ hcJ
  obtain ⟨sRt, -⟩ := splitItems_spec r.program k xR.2 cRt hcRt
  obtain ⟨sLt, -⟩ := splitItems_spec r.program k xL.2 cLt hcLt
  have iwa : ∀ a b : List Item, itemsWord r.program (a ++ b) = itemsWord r.program a ++ itemsWord r.program b :=
    fun a b => by simp [itemsWord]
  have hJw : itemsWord r.program xJ.1 = itemsWord r.program cRt.2 ++ itemsWord r.program cLt.2 := by
    have := t3
    rw [sRt, iwa, t6, List.append_assoc] at this
    exact (List.append_cancel_left this).symm
  have hp : dJ'.port = sideTgt oR ++ sideTgt oL := by
    rw [pJ, hLe _ (fun it h => inJ it (List.mem_append_left _ h)), hJw, flatW_append, tgtR, tgtL]
  have hf : Disc.front (plusKinds Cat r.program) dJ' = discLetters Cat r.program (cJ.1 ++ cJ.2) := by
    rw [fJ, sJ]
  have hpl : ∀ d₁ d₂, cJ.1 ++ cJ.2 = d₁ ++ d₂ →
      dJ'.Placeable (plusKinds Cat r.program) (discLetters Cat r.program d₁).length := fun d₁ d₂ e =>
    plJ d₁ d₂ (by rw [sJ, e])
  have hc : ∀ a ∈ discLetters Cat r.program cJ.1, ¬ (plusKinds Cat r.program).colour a := fun a ha =>
    hnc i _ _ hL a (by rw [discLetters_append, discLetters_append, discLetters_append]
                       exact List.mem_append_right _ (List.mem_append_right _ ha))
  obtain ⟨v, p, f, pl⟩ := rotDisc_ok Cat r.program oR oL okR okL cJ.1 cJ.2 dJ' vJ hp hf hpl hc
  refine ⟨v, ?_, f, pl⟩
  rw [p, srcR, srcL, ← flatW_append, ← iwa, ← hLe _ (fun it h => inI it (List.mem_append_left _ h))]


/-- **The parts of every node are right** (Lemma 14.43, the proof): for a well-typed record with the laws of the
kit at the expansion, whose items carry no colour letter. -/
theorem parts_ok (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) :
    ∀ i, i < r.exprs.length → ∀ src tgt, r.exprLegs K i = some (src, tgt) →
      PartsOK Cat r.program (Record.partsAt Cat leg K r i) src tgt := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi src tgt hLi
  have hL := exprLegs_eq K r i hi
  rw [hLi] at hL
  have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
      discLetters Cat r.program l = Cat.flatW (itemsWord r.program l) :=
    pws_ports H.pieces H.laws.dims.wl
  obtain ⟨src', tgt', hLi', -, -, hin⟩ := H.typed i hi
  rw [hLi'] at hLi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hLi)
  have hnci := hnc i src' tgt' hLi'
  have hNB := H.below _ (List.getElem_mem hi)
  have hSp := H.spells _ (List.getElem_mem hi)
  rw [partsAt_eq Cat leg K r i hi]
  generalize hei : r.exprs[i] = e at hL hNB hSp
  cases e with
  | fixed t s g =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      simp only [nodeParts]
      split
      · next x _ =>
        refine partsOK_localParts Cat r.program x ?_ ?_
        · rw [hLe _ (fun it h => hin it (List.mem_append_left _ h)), itemsWord_map_node]
        · rw [hLe _ (fun it h => hin it (List.mem_append_right _ h)), itemsWord_map_node]
      · exact partsOK_none Cat r.program _ _
  | fixedMap t s g =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      simp only [nodeParts]
      split
      · next x _ =>
        refine partsOK_localParts Cat r.program x ?_ ?_
        · rw [hLe _ (fun it h => hin it (List.mem_append_left _ h)), itemsWord_map_node]
        · rw [hLe _ (fun it h => hin it (List.mem_append_right _ h)), itemsWord_map_node]
      · exact partsOK_none Cat r.program _ _
  | cup p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hp : p < r.program.length := by simpa [Item.InProgram] using hin (.node p false) (by simp)
      have e1 : discLetters Cat r.program [Item.node p false] = Cat.flatW (r.program.word p) := by
        rw [hLe _ (by simp [Item.InProgram, hp])]; simp [itemsWord, Item.word]
      have e2 : discLetters Cat r.program [Item.node p false, Item.node p true] =
          Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)) := by
        rw [hLe _ (by simp [Item.InProgram, hp])]
        simp [itemsWord, Item.word, flatW_append, flatW_dual H.laws.dims.wl]
      have hX : ∀ a ∈ Cat.flatW (r.program.word p), ¬ (plusKinds Cat r.program).colour a := fun a ha =>
        hnci a (by rw [List.nil_append, e2]; exact List.mem_append_left _ ha)
      have hd : (Disc.bend (Cat.flatW (r.program.word p)) : Disc Letter (Piece P)).Valid (plusKinds Cat r.program) ∧
          (Disc.bend (Cat.flatW (r.program.word p)) : Disc Letter (Piece P)).port = discLetters Cat r.program [] ∧
          Disc.front (plusKinds Cat r.program) (Disc.bend (Cat.flatW (r.program.word p))) =
            discLetters Cat r.program [Item.node p false, Item.node p true] ∧
          ∀ c₁ c₂, [Item.node p false, Item.node p true] = c₁ ++ c₂ →
            (Disc.bend (Cat.flatW (r.program.word p)) : Disc Letter (Piece P)).Placeable (plusKinds Cat r.program)
              (discLetters Cat r.program c₁).length := by
        refine ⟨hX, rfl, by rw [e2]; simp [Disc.front, dualStr_eq], fun c₁ c₂ e => ?_⟩
        apply bend_placeable
        match c₁, e with
        | [], _ => left; rfl
        | [_], e =>
            right; left
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
            rw [← e.1, e1]
        | [_, _], e =>
            right; right
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
            rw [← e.1, ← e.2.1, e2]; simp [len_dualWord]; omega
        | _ :: _ :: _ :: _, e => simp at e
      simp only [nodeParts]
      refine ⟨(fun Δ e => by cases e; exact hd), (fun b e => by cases e; exact body_of_disc Cat r.program hd),
        fun t e => ?_⟩
      cases e
      exact ⟨.cup _, trivial, rfl, by rw [e2]; simp [Term.tgt, plusKinds]⟩
  | ident p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hp : p < r.program.length := by simpa [Item.InProgram] using hin (.node p false) (by simp)
      have e1 : discLetters Cat r.program [Item.node p false] = Cat.flatW (r.program.word p) := by
        rw [hLe _ (by simp [Item.InProgram, hp])]; simp [itemsWord, Item.word]
      simp only [nodeParts]
      refine ⟨(fun Δ e => by cases e), (fun b e => ?_), (fun t e => ?_)⟩
      · cases e
        refine ⟨trivial, by simp [Body.src, e1], by simp [Body.front, e1], fun c₁ c₂ e => ?_⟩
        simp only [Body.Placeable, Body.headLeg]
        have hle : (discLetters Cat r.program c₁).length ≤ (Cat.flatW (r.program.word p)).length := by
          rw [← e1, e, discLetters_append, List.length_append]; omega
        by_cases h : (discLetters Cat r.program c₁).length < (Cat.flatW (r.program.word p)).length
        · left; exact h
        · right; left; exact ⟨by omega, trivial⟩
      · cases e
        exact ⟨.ident _, trivial, by simp [Term.src, e1], by simp [Term.tgt, e1]⟩
  | scalar c0 a =>
      simp only [ENode.legs] at hL
      by_cases ha : a < i
      · rw [if_pos ha] at hL
        simp only [nodeParts, if_pos ha]
        exact ih a ha (by omega) _ _ hL.symm
      · rw [if_neg ha] at hL; cases hL
  | juxt a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, hxy⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hb, hyb⟩ := envSome' hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy.symm
      have oka := ih a ha (by omega) _ _ hxa
      have okb := ih b hb (by omega) _ _ hyb
      simp only [nodeParts, if_pos ha, if_pos hb]
      exact partsOK_juxt Cat r.program oka okb none (fun _ e => by cases e)
  | mtensor a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, hxy⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hb, hyb⟩ := envSome' hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy.symm
      have oka := ih a ha (by omega) _ _ hxa
      have okb := ih b hb (by omega) _ _ hyb
      simp only [nodeParts, if_pos ha, if_pos hb]
      refine partsOK_juxt Cat r.program oka okb _ (fun t e => ?_)
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨pa, hpa, pb, hpb, rfl⟩ := e
      obtain ⟨i1, t1, s1, g1⟩ := oka.2.2 pa hpa
      obtain ⟨i2, t2, s2, g2⟩ := okb.2.2 pb hpb
      exact ⟨.tensor i1 i2, ⟨t1, t2⟩, by simp [Term.src, s1, s2, discLetters_append],
        by simp [Term.tgt, g1, g2, discLetters_append]⟩
  | placeCup p a n =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, c, hc, hxc⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxc.symm
      have oka := ih a ha (by omega) _ _ hxa
      obtain ⟨hsplit, -⟩ := splitItems_spec r.program n x.2 c hc
      have hp : p < r.program.length := by simpa [Item.InProgram] using hin (.node p false) (by simp)
      have e2 : discLetters Cat r.program [Item.node p false, Item.node p true] =
          Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)) := by
        rw [hLe _ (by simp [Item.InProgram, hp])]
        simp [itemsWord, Item.word, flatW_append, flatW_dual H.laws.dims.wl]
      have e1 : discLetters Cat r.program [Item.node p false] = Cat.flatW (r.program.word p) := by
        rw [hLe _ (by simp [Item.InProgram, hp])]; simp [itemsWord, Item.word]
      have hX : ∀ a ∈ Cat.flatW (r.program.word p), ¬ (plusKinds Cat r.program).colour a := fun a ha =>
        hnci a (by
          simp only [discLetters_append, List.mem_append]
          right; left; right; rw [e2]; exact List.mem_append_left _ ha)
      have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c := by
        rw [hxa]; exact hc
      simp only [nodeParts, if_pos ha, hlegs]
      refine ⟨fun Δ e => ?_, fun b e => ?_, fun t e => ?_⟩
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨da, hda, rfl⟩ := e
        obtain ⟨v1, p1, f1, pl1⟩ := oka.1 da hda
        have hpos := pl1 c.1 c.2 hsplit
        have hle : (discLetters Cat r.program c.1).length ≤ (Disc.front (plusKinds Cat r.program) da).length := by
          rw [f1, hsplit, discLetters_append, List.length_append]; omega
        exact cup_ok Cat r.program da c hsplit v1 p1 f1 pl1 hX
          (cupBlocks_flatten Cat r.program H.laws.dims.wl H.back hp _) e1 e2 hpos hle
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨da, hda, rfl⟩ := e
        obtain ⟨v1, p1, f1, pl1⟩ := oka.1 da hda
        have hpos := pl1 c.1 c.2 hsplit
        have hle : (discLetters Cat r.program c.1).length ≤ (Disc.front (plusKinds Cat r.program) da).length := by
          rw [f1, hsplit, discLetters_append, List.length_append]; omega
        exact body_of_disc Cat r.program (cup_ok Cat r.program da c hsplit v1 p1 f1 pl1 hX
          (cupBlocks_flatten Cat r.program H.laws.dims.wl H.back hp _) e1 e2 hpos hle)
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨t0, ht0, e⟩ := e
        obtain ⟨i0, ty0, s0, g0⟩ := oka.2.2 t0 ht0
        cases t0 with
        | ident w =>
            simp only [portCup, Option.some.injEq] at e
            subst e
            simp only [Term.src, Term.tgt] at s0 g0
            refine ⟨.tensor (.ident _) (.tensor (.cup _) (.ident _)), ⟨trivial, trivial, trivial⟩,
              by simp [Term.src, plusKinds, s0], ?_⟩
            simp only [Term.tgt, plusKinds]
            rw [discLetters_append, discLetters_append, e2, g0, hsplit, discLetters_append]
            simp [List.take_left', List.drop_left']
        | _ => simp [portCup] at e
  | rotate a k =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, hxc⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      split_ifs at hxc with hx1
      simp only [Option.map_eq_some_iff] at hxc
      obtain ⟨c, hc, hcc⟩ := hxc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcc.symm
      have oka := ih a ha (by omega) _ _ hxa
      obtain ⟨hsplit, -⟩ := splitItems_spec r.program k x.2 c hc
      have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c := by
        rw [hxa]; exact hc
      simp only [nodeParts, if_pos ha, hlegs]
      split
      · rename_i da c' hda hc'
        cases hc'
        obtain ⟨v1, p1, f1, pl1⟩ := oka.1 da hda
        rw [hx1] at p1
        rw [hx1]
        exact partsOK_discParts Cat r.program (rot_ok Cat r.program da c hsplit v1 p1 f1 pl1
          (fun a ha => hnci a (by rw [hx1, List.nil_append, discLetters_append]; exact List.mem_append_right _ ha)))
      · exact partsOK_none Cat r.program _ _
  | close a n p =>
      replace hL := hL.symm
      obtain ⟨la, cc, dd, hla, hcc, hdd, hw⟩ := legs_close' hL
      obtain ⟨ha, hxa⟩ := envSome' hla
      have hres : ENode.legs K r.program (fun j => if j < i then r.exprLegs K j else none) (.close a n p) =
          some (la.1, cc.1 ++ dd.2) := by
        unfold ENode.legs
        simp [hla, hcc, hdd, hw]
      rw [hres, Option.some.injEq] at hL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hL
      have oka := ih a ha (by omega) _ _ hxa
      obtain ⟨hs1, -⟩ := splitItems_spec r.program n la.2 cc hcc
      obtain ⟨hs2, -⟩ := splitItems_spec r.program _ cc.2 dd hdd
      have hina := inprog H a (by omega) la hxa
      have hp : p < r.program.length := hNB
      have eY : discLetters Cat r.program dd.1 = Cat.flatW (r.program.word p) ++
          WordNode.dualWord (Cat.flatW (r.program.word p)) := by
        rw [hLe _ (fun it h => hina it (List.mem_append_right _ (by rw [hs1, hs2]; simp [h]))), hw,
          flatW_append, flatW_dual H.laws.dims.wl]
      have hlegs : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some (cc, dd) := by
        rw [hxa]; simp [hcc, hdd]
      simp only [nodeParts, if_pos ha, hlegs]
      split
      · rename_i da cd' hda hcd'
        cases hcd'
        obtain ⟨v1, p1, f1, pl1⟩ := oka.1 da hda
        exact partsOK_discParts Cat r.program (close_ok Cat r.program da cc dd hs1 hs2 v1 p1 f1 pl1 eY (.cap (Cat.flatAddr r.program p, true)))
      · exact partsOK_none Cat r.program _ _
  | apply mm a =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, hxy⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hm, hym⟩ := envSome' hy
      split_ifs at hxy with hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hxy).symm
      have oka := ih a ha (by omega) _ _ hxa
      have okm := ih mm hm (by omega) _ _ hym
      have hw' : discLetters Cat r.program x.2 = discLetters Cat r.program y.1 := by
        rw [hLe _ (fun it h => inprog H a (by omega) x hxa it (List.mem_append_right _ h)),
          hLe _ (fun it h => inprog H mm (by omega) y hym it (List.mem_append_left _ h)), hw]
      simp only [nodeParts, if_pos ha, if_pos hm]
      exact comp_ok Cat r.program oka okm hw'
  | mcomp a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, hxy⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hb, hyb⟩ := envSome' hy
      split_ifs at hxy with hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hxy).symm
      have oka := ih a ha (by omega) _ _ hxa
      have okb := ih b hb (by omega) _ _ hyb
      have hw' : discLetters Cat r.program x.2 = discLetters Cat r.program y.1 := by
        rw [hLe _ (fun it h => inprog H a (by omega) x hxa it (List.mem_append_right _ h)),
          hLe _ (fun it h => inprog H b (by omega) y hyb it (List.mem_append_left _ h)), hw]
      simp only [nodeParts, if_pos ha, if_pos hb, hyb, Option.map_some]
      exact regroup_ok Cat r.program oka okb hw'
  | transport _ _ _ => simp only [nodeParts]; exact partsOK_none Cat r.program _ _
  | detached t w =>
      rcases hlt : t.items with _ | l
      · simp [ENode.legs, hlt] at hL
      simp only [ENode.legs, hlt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hw := (H.laws.detached r.program t w).1
      simp only [nodeParts, hw]
      split
      · next Δ hΔ =>
        have hc : ∀ a ∈ Cat.pws r.program (Cat.ports r.program (dualItems l)), ¬ (plusKinds Cat r.program).colour a :=
          fun a ha => hnci a (by rw [discLetters_append]; exact List.mem_append_right _ ha)
        have hsp := hSp t w rfl
        obtain ⟨tm, -, -, hv, hp, hf, -, -⟩ := detached_ok leg H.laws.dims.wl H.pieces H.legs H.back
          (kindsVal_pieceVal Cat r.program) (pieceVal_ok Cat r.program H.pieces) H.laws.pass hΔ hNB hsp hlt hc
        refine partsOK_discParts Cat r.program ⟨hv, ?_, hf, detached_place leg H.laws.dims.wl H.pieces H.legs H.back
          (kindsVal_pieceVal Cat r.program) (pieceVal_ok Cat r.program H.pieces) H.laws.pass hΔ hNB hsp hlt hc⟩
        rw [hp]
        show Cat.wl (K.wire w) = Cat.pws r.program (Cat.ports r.program [Item.wire (K.wire w)])
        have : Cat.ports r.program [Item.wire (K.wire w)] = leafPorts Cat r.program (Cat.wl (K.wire w)) := by
          simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, leafPorts]
        rw [this, pws_leafPorts _ (H.pieces.wlListed _)]
      · exact partsOK_none Cat r.program _ _
  | bend a k =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, c, hc, hcc⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcc.symm
      have oka := ih a ha (by omega) _ _ hxa
      have hina := inprog H a (by omega) x hxa
      obtain ⟨hsplit, -⟩ := splitItems_spec r.program k x.1 c hc
      have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program k la.1) = some c := by
        rw [hxa]; exact hc
      simp only [nodeParts, if_pos ha, hlegs]
      split
      · rename_i da c' hda hc'
        cases hc'
        obtain ⟨v1, p1, f1, pl1⟩ := oka.1 da hda
        have hin1 : ∀ it ∈ c.1, it.InProgram r.program :=
          fun it h => hina it (List.mem_append_left _ (by rw [hsplit]; simp [h]))
        have hd : WordNode.dualWord (discLetters Cat r.program (dualItems c.1)) = discLetters Cat r.program c.1 := by
          rw [hLe _ (inProgram_dualItems_disc r.program c.1 hin1), hLe _ hin1, itemsWord_dualItems_disc, flatW_dual H.laws.dims.wl,
            dualWord_dualWord_disc]
        exact partsOK_discParts Cat r.program (bendL_ok Cat r.program da c hsplit v1 p1 f1 pl1 hd)
      · exact partsOK_none Cat r.program _ _
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · next Δ hΔ =>
        refine partsOK_discParts Cat r.program (rotMap_ok H hnc hi hei hLi' (fun S T hS Δ' hΔ' => ?_) Δ hΔ)
        by_cases hj : j < i
        · rw [if_pos hj] at hΔ'; exact (ih j hj (by omega) S T hS).1 Δ' hΔ'
        · rw [if_neg hj] at hΔ'; cases hΔ'
      · exact partsOK_none Cat r.program _ _

end SymPlGH.Paper.Section14Composite
