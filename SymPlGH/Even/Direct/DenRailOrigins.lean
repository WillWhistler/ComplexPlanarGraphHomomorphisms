module

public import SymPlGH.Even.Direct.Cut.CutOrigins
public import SymPlGH.Even.Direct.RecipeCupsOff
public import SymPlGH.Even.Direct.PureCaps
public import SymPlGH.Even.Direct.RailCap
public import SymPlGH.Even.Direct.Cut.CutFactorWords

/-!
# The origins of the keys are explicit or off the rails

Lemmas 14.22, 14.23, 14.36 and 14.37 (the rails are never selected at a block; the strips read their far
word, the leaves their old letters, a transport its new current). At the word node of an owner the pieces of a key are
the explicit letters of a table, or stretches of words: the letter of a transport, the two halves of an island strip,
the letters of a leaf, the words of a cup and of a read cap. When these stretches are off the rails (`OffFacts`),
every key reads explicit words only or stretches off the rails (`passPieces_explicitOrOff`), and so do its numbered
pieces (`numberPieces_explicit`, `numberPieces_off`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Raw

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A raw piece is a stretch off the rails.** -/
def RawOff (P : DecoProgram) (rail : Letter → Bool) : RawPiece R → Prop
  | .inl _ => False
  | .inr (w, b, s, e, _) => railIn P rail w b s e = false

/-- **Numbering explicit pieces keeps them explicit.** -/
theorem numberPieces_explicit : ∀ (i : ℕ) (l : List (RawPiece R)), (∀ q ∈ l, ∃ s, q = .inl s) →
    ∀ q ∈ numberPieces i l, ∃ s, q = .inl s
  | _, [], _, q, hq => absurd hq List.not_mem_nil
  | i, .inl s :: ps, h, q, hq => by
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨s, rfl⟩
      · exact numberPieces_explicit i ps (fun x hx => h x (List.mem_cons_of_mem _ hx)) q hq
  | _, .inr (w, b, s, e, f) :: _, h, _, _ => by
      obtain ⟨_, hx⟩ := h _ List.mem_cons_self
      cases hx

/-- **Numbered stretches off the rails carry no rail.** -/
theorem numberPieces_off (P : DecoProgram) (rail : Letter → Bool) : ∀ (i : ℕ) (l : List (RawPiece R)),
    (∀ q ∈ l, RawOff P rail q) → (numberPieces i l).any (pieceHasRail P rail) = false
  | _, [], _ => rfl
  | _, .inl _ :: _, h => absurd (h _ List.mem_cons_self) id
  | i, .inr (w, b, s, e, true) :: ps, h => by
      have h0 : railIn P rail w b s e = false := h _ List.mem_cons_self
      simp only [numberPieces, List.any_cons, pieceHasRail, h0, Bool.false_or]
      exact numberPieces_off P rail (i + 1) ps fun x hx => h x (List.mem_cons_of_mem _ hx)
  | i, .inr (w, b, s, e, false) :: ps, h => by
      have h0 : railIn P rail w b s e = false := h _ List.mem_cons_self
      simp only [numberPieces, List.any_cons, pieceHasRail, h0, Bool.false_or]
      exact numberPieces_off P rail i ps fun x hx => h x (List.mem_cons_of_mem _ hx)

end Raw

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState)

/-- **The word of an address is off the rails** in both orientations of its node. -/
def WordOff (a : ℕ) : Prop := ∀ b, ∀ t ∈ decoWordAt (Dd.prog p) (Dd.raOf p a) b, rail t.1 = false

/-- The facts of a recipe that put the stretches of its keys off the rails: its cups and its caps off the rail words
on words off the rails, the letter of a transport off the rails, the halves of an island strip off the rails, the
words of its leaves off the rails. -/
structure OffFacts (r : Recipe) : Prop where
  cups : r.CupsIn (WordOff Dd rail p)
  caps : r.CapsIn fun w => railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) = false → WordOff Dd rail p w
  transports : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l = transportLabel →
    railIn (Dd.prog p) rail (Dd.raOf p t) true 0 1 = false
  strips : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel → ∀ b,
    coreOf l = some (.sl b) →
      railIn (Dd.prog p) rail (Dd.raOf p t) true 0
          (((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) = false ∧
        railIn (Dd.prog p) rail (Dd.raOf p t) false ((Dd.segsAt p (Dd.raOf p t)).length -
          ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2)
          (Dd.segsAt p (Dd.raOf p t)).length = false
  leaves : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel → ∀ b,
    coreOf l = some (.dl b) → WordOff Dd rail p t

variable {NT Dd transportLabel coreOf rail p}

/-- The off facts of a composite hold for its left factor. -/
theorem OffFacts.comp_left {f g : Recipe} (h : OffFacts NT Dd transportLabel coreOf rail p (.comp f g)) :
    OffFacts NT Dd transportLabel coreOf rail p f :=
  ⟨h.cups.1, h.caps.1, fun l s t hc => h.transports l s t (List.mem_append_left _ hc),
    fun l s t hc => h.strips l s t (List.mem_append_left _ hc),
    fun l s t hc => h.leaves l s t (List.mem_append_left _ hc)⟩

/-- The off facts of a composite hold for its right factor. -/
theorem OffFacts.comp_right {f g : Recipe} (h : OffFacts NT Dd transportLabel coreOf rail p (.comp f g)) :
    OffFacts NT Dd transportLabel coreOf rail p g :=
  ⟨h.cups.2, h.caps.2, fun l s t hc => h.transports l s t (List.mem_append_right _ hc),
    fun l s t hc => h.strips l s t (List.mem_append_right _ hc),
    fun l s t hc => h.leaves l s t (List.mem_append_right _ hc)⟩

/-- The off facts of a tensor hold for its left factor. -/
theorem OffFacts.tensor_left {f g : Recipe} (h : OffFacts NT Dd transportLabel coreOf rail p (.tensor f g)) :
    OffFacts NT Dd transportLabel coreOf rail p f :=
  ⟨h.cups.1, h.caps.1, fun l s t hc => h.transports l s t (List.mem_append_left _ hc),
    fun l s t hc => h.strips l s t (List.mem_append_left _ hc),
    fun l s t hc => h.leaves l s t (List.mem_append_left _ hc)⟩

/-- The off facts of a tensor hold for its right factor. -/
theorem OffFacts.tensor_right {f g : Recipe} (h : OffFacts NT Dd transportLabel coreOf rail p (.tensor f g)) :
    OffFacts NT Dd transportLabel coreOf rail p g :=
  ⟨h.cups.2, h.caps.2, fun l s t hc => h.transports l s t (List.mem_append_right _ hc),
    fun l s t hc => h.strips l s t (List.mem_append_right _ hc),
    fun l s t hc => h.leaves l s t (List.mem_append_right _ hc)⟩

/-- A word off the rails has no rails in any range. -/
theorem railIn_of_wordOff {a : ℕ} (h : WordOff Dd rail p a) (b : Bool) (s e : ℕ) :
    railIn (Dd.prog p) rail (Dd.raOf p a) b s e = false := by
  unfold railIn
  rw [List.any_eq_false]
  intro t ht
  rw [h b t (List.mem_of_mem_drop (List.mem_of_mem_take ht))]
  exact Bool.false_ne_true

/-- **The letter of a word off the rails is off the rails.** -/
theorem letterPiece_off {t : ℕ} (h : WordOff Dd rail p t) (j : ℕ) (d : Bool) :
    RawOff (R := R) (Dd.prog p) rail (letterPiece Dd rail p t j d) := by
  unfold letterPiece
  cases d
  · exact railIn_of_wordOff h true _ _
  · exact railIn_of_wordOff h false _ _

/-- **Every key of the word nodes of a recipe reads explicit words only or stretches off the rails**
(Lemmas 14.22 and 14.36). -/
theorem passPieces_explicitOrOff :
    ∀ (r : Recipe), OffFacts NT Dd transportLabel coreOf rail p r → ∀ (offW : ℕ),
      ∀ x ∈ passPieces X NT Dd hpos transportLabel coreOf rail p r offW,
        (∀ q ∈ x.2, ∃ s, q = .inl s) ∨ ∀ q ∈ x.2, RawOff (Dd.prog p) rail q
  | .coupon l s t, h, offW, x, hx => by
      simp only [passPieces] at hx
      by_cases hl1 : NT.listOne l = true
      · simp only [hl1, ↓reduceIte] at hx
        have hc : Expr.coupon l s t ∈ leavesOf (.coupon l s t) := by simp [leavesOf]
        by_cases htl : l = transportLabel
        · simp only [htl, ↓reduceIte, List.mem_singleton] at hx
          subst hx
          refine Or.inr fun q hq => ?_
          simp only [List.mem_singleton] at hq
          subst hq
          exact h.transports l s t hc hl1 htl
        · simp only [htl, ↓reduceIte] at hx
          cases hco : coreOf l with
          | none =>
              rw [hco] at hx
              cases htab : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
              | none => simp [htab] at hx
              | some e =>
                  simp only [htab, Option.map_some, Option.toList_some, List.mem_singleton] at hx
                  subst hx
                  refine Or.inl fun q hq => ?_
                  simp only [List.mem_singleton] at hq
                  exact ⟨_, hq⟩
          | some k =>
              rw [hco] at hx
              cases k with
              | sl sg =>
                  simp only [List.mem_singleton] at hx
                  subst hx
                  obtain ⟨h1, h2⟩ := h.strips l s t hc hl1 htl sg hco
                  refine Or.inr fun q hq => ?_
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl
                  · exact h1
                  · exact h2
              | dl sg =>
                  simp only [List.mem_singleton] at hx
                  subst hx
                  have hw := h.leaves l s t hc hl1 htl sg hco
                  refine Or.inr fun q hq => ?_
                  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
                  rcases hj with rfl | rfl | rfl | rfl <;> exact letterPiece_off hw j _
              | _ =>
                  cases htab : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                    (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
                  | none => simp [htab] at hx
                  | some e =>
                      simp only [htab, Option.map_some, Option.toList_some, List.mem_singleton] at hx
                      subst hx
                      refine Or.inl fun q hq => ?_
                      simp only [List.mem_singleton] at hq
                      exact ⟨_, hq⟩
      · simp only [hl1] at hx
        exact absurd hx (by simp)
  | .identity _, _, _, x, hx => by simp [passPieces] at hx
  | .cup w, h, offW, x, hx => by
      simp only [passPieces, List.mem_singleton] at hx
      subst hx
      have hw : WordOff Dd rail p w := h.cups
      refine Or.inr fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact railIn_of_wordOff hw true _ _
      · exact railIn_of_wordOff hw false _ _
  | .cap w, h, offW, x, hx => by
      simp only [passPieces] at hx
      split at hx
      · exact absurd hx List.not_mem_nil
      · rename_i hrw
        simp only [List.mem_singleton] at hx
        subst hx
        have hw : WordOff Dd rail p w := h.caps (by simpa using hrw)
        refine Or.inr fun q hq => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact railIn_of_wordOff hw false _ _
        · exact railIn_of_wordOff hw true _ _
  | .comp f g, h, offW, x, hx => by
      simp only [passPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passPieces_explicitOrOff f h.comp_left _ x hx
      · exact passPieces_explicitOrOff g h.comp_right _ x hx
  | .tensor f g, h, offW, x, hx => by
      simp only [passPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passPieces_explicitOrOff f h.tensor_left _ x hx
      · exact passPieces_explicitOrOff g h.tensor_right _ x hx

/-- **No stretch of a node off the rails in both orientations carries a rail.** -/
theorem railIn_of_nodeOff {P : DecoProgram} {w : ℕ} (h : ∀ b, ∀ t ∈ decoWordAt P w b, rail t.1 = false) (b : Bool)
    (s e : ℕ) : railIn P rail w b s e = false := by
  unfold railIn
  rw [List.any_eq_false]
  intro t ht
  rw [h b t (List.mem_of_mem_drop (List.mem_of_mem_take ht))]
  exact Bool.false_ne_true

/-- **The pieces of a port off the rails, and their mirrors, are stretches off the rails.** -/
theorem portPieces_off (q : ℕ × Bool)
    (hq : ∀ vk, portVertex p q = some vk → ∀ b, ∀ t ∈ decoWordAt (Dd.prog p) (Dd.addrOf p q.1) b, rail t.1 = false) :
    (∀ x ∈ portPieces (R := R) Dd rail p q, RawOff (Dd.prog p) rail x) ∧
      ∀ n, ∀ x ∈ (portPieces (R := R) Dd rail p q).map (mirrorPiece n), RawOff (Dd.prog p) rail x := by
  unfold portPieces
  cases hv : portVertex p q with
  | none => exact ⟨fun x hx => absurd hx List.not_mem_nil, fun _ x hx => by simp at hx⟩
  | some vk =>
      have hoff := hq vk hv
      refine ⟨fun x hx => ?_, fun n x hx => ?_⟩
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact railIn_of_nodeOff hoff _ _ _
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
        exact railIn_of_nodeOff hoff _ _ _

/-- A successful lookup comes from an entry of the table. -/
theorem mem_lookup_pieces {α : Type} {l : List (ℕ × α)} {k : ℕ} {a : α} (h : l.lookup k = some a) : (k, a) ∈ l := by
  obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp h
  rw [hl]
  simp

/-- **Every origin of a key reads explicit words only or stretches carrying no rail**
(Lemmas 14.22, 14.23, 14.36 and 14.37): at the word node of an owner by `passPieces_explicitOrOff`,
at the cups and caps of rotations and
ribbons the stretches of ports off the rails. -/
theorem originPieces_explicitOrOff
    (hown : ∀ v r, (vertexAt p v).1 = .inr r → OffFacts NT Dd transportLabel coreOf rail p r)
    (hports : ∀ q vk, portVertex p q = some vk →
      ∀ b, ∀ t ∈ decoWordAt (Dd.prog p) (Dd.addrOf p q.1) b, rail t.1 = false) (o : KeyOrigin) :
    (∀ q ∈ originPieces X NT Dd hpos transportLabel coreOf rail p o, ∃ s, q = .inl s) ∨
      (originPieces X NT Dd hpos transportLabel coreOf rail p o).any (pieceHasRail (Dd.prog p) rail) = false := by
  cases o with
  | word v k =>
      simp only [originPieces]
      split
      · rename_i r hr
        cases hlk : (passPieces X NT Dd hpos transportLabel coreOf rail p r 0).lookup k with
        | none => exact Or.inl fun q hq => by simp [numberPieces] at hq
        | some l =>
            rcases passPieces_explicitOrOff X hpos r (hown v r hr) 0 (k, l) (mem_lookup_pieces hlk) with h | h
            · exact Or.inl (numberPieces_explicit 0 l h)
            · exact Or.inr (numberPieces_off _ rail 0 l h)
      · exact Or.inl fun q hq => absurd hq List.not_mem_nil
  | rotCup q₀ _ =>
      simp only [originPieces]
      have h := portPieces_off (R := R) q₀ (hports q₀)
      refine Or.inr (numberPieces_off _ rail 0 _ fun q hq => ?_)
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 _ q (List.mem_reverse.mp hq)
      · exact h.1 q hq
  | rotCap q₀ _ =>
      simp only [originPieces]
      have h := portPieces_off (R := R) q₀ (hports q₀)
      refine Or.inr (numberPieces_off _ rail 0 _ fun q hq => ?_)
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 _ q (List.mem_reverse.mp hq)
      · exact h.1 q hq
  | ribCap q₀ _ q₁ _ =>
      simp only [originPieces]
      refine Or.inr (numberPieces_off _ rail 0 _ fun q hq => ?_)
      rcases List.mem_append.mp hq with hq | hq
      · exact (portPieces_off (R := R) q₀ (hports q₀)).1 q hq
      · exact (portPieces_off (R := R) q₁ (hports q₁)).1 q hq

end Owner

end CutGraph

end SymPlGH.Record.Direct
