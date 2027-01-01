module

public import SymPlGH.Even.Direct.Cut.CutOrigins
public import SymPlGH.Even.Direct.StretchPure
public import SymPlGH.Even.Direct.RecipeCupsOff
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Cut.CutStartLetters
public import SymPlGH.Even.Direct.TerminalTables
public import SymPlGH.Even.Direct.Cut.CutOwnerTablesRoute
public import SymPlGH.Even.Direct.RecipeAnchorsShape

/-!
# The pieces read at the keys are pure

Lemmas 14.36 and 14.37 (Section 14: the rails are summed
letters, never selected at a block; a reader puts them back at their places), Lemma 14.37 (the strip of an island
core runs its far word `Y` of old letters around the enlarged port), Section 14 (a transport through a word of old
letters from a current), Section 14 (every owner is an old-only disk).

Every stretch read at a key is pure, so the merged value of a key has one block per piece (`railBlocks_of_pure`): the
letter of a transport and the letters of a leaf are stretches of one letter; the two halves of an island strip are its
far word `Y` and the dual of `Y`, off the rails; a cup and a cap read their whole word in both orientations, a pure
word; a port reads stretches of its ribbon, off the rails; an input reads the source word of a transport, a pure word
(`passPieces_pure`, `passInputPieces_pure`, `portPieces_pure`, `originPieces_pure`, `inputPieces_pure`).

At the respelled terminal state of the route these facts hold (`routePieces_pure`): the words of the owners are read by
their copies with one segment per letter, the cups close words off the rails (`CupsOffAt`), the caps are pure, the
island strips and the transports sit at the shapes of the typing of the route, and the ribbons are words of old
letters. A pure piece stays pure in an extension of the program and at a node with the same word (`PiecePure.extend`,
`PiecePure.moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Stretches of pure words -/

section Words

variable {rail : Letter → Bool}

/-- **Every stretch of a word of one flag is pure.** -/
theorem stretchPure_of_all {W : DecoWord} {f : Bool} (h : ∀ t ∈ W, rail t.1 = f) (s e : ℕ) :
    StretchPure rail W s e :=
  ⟨f, fun t ht => h t (List.mem_of_mem_drop (List.mem_of_mem_take ht))⟩

/-- The letters of the dual reading of a node are the duals of the letters of its forward reading. -/
theorem mem_decoWordAt_false {P : DecoProgram} {i : ℕ} {t : DecoLetter} (ht : t ∈ decoWordAt P i false) :
    ∃ u ∈ decoWordAt P i true, t.1 = dualLetter u.1 := by
  simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  exact ⟨u, by simpa [decoWordAt] using hu, rfl⟩

/-- **A node whose word is a pure word reads pure stretches in both orientations**, when a letter and its dual are
rails together. -/
theorem stretchPure_of_pureWord (hdual : ∀ a, rail (dualLetter a) = rail a) {P : DecoProgram} {i : ℕ} {W : Word}
    (hW : (decoWordAt P i true).map Prod.fst = W) (hp : PureWord rail W) (b : Bool) (s e : ℕ) :
    StretchPure rail (decoWordAt P i b) s e := by
  have key : ∀ f : Bool, (∀ a ∈ W, rail a = f) → ∀ t ∈ decoWordAt P i b, rail t.1 = f := by
    intro f hf t ht
    have hfw : ∀ u ∈ decoWordAt P i true, rail u.1 = f := fun u hu =>
      hf u.1 (hW ▸ List.mem_map_of_mem hu)
    cases b with
    | true => exact hfw t ht
    | false =>
        obtain ⟨u, hu, e⟩ := mem_decoWordAt_false ht
        rw [e, hdual]
        exact hfw u hu
  rcases hp with h | h
  · exact stretchPure_of_all (key true h) s e
  · exact stretchPure_of_all (key false h) s e

/-- **A stretch of at most one place is pure.** -/
theorem stretchPure_of_le_one (W : DecoWord) {s e : ℕ} (h : e - s ≤ 1) : StretchPure rail W s e :=
  stretchPure_of_length_le_one rail W s e (le_trans (List.length_take_le _ _) h)

/-- **The two halves of an island strip are off the rails** (Lemma 14.37): a target `Y · [Aᵛ, Aᵛ, A] · Yᵛ` over a source
`[Aᵛ, Aᵛ, A]`, `Y` off the rails, read on its first `|Y|` letters and on the last `|Y|` letters of its dual reading. -/
theorem stretchPure_stripHalves (hdual : ∀ a, rail (dualLetter a) = rail a) {P : DecoProgram} {i : ℕ} {A : ℕ}
    {Y : Word} (hY : ∀ y ∈ Y, rail y = false)
    (hW : (decoWordAt P i true).map Prod.fst = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)) {n m : ℕ}
    (hn : n = (Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)).length) (hm : m = (enlargedLegWord A).length) :
    StretchPure rail (decoWordAt P i true) 0 ((n - m) / 2) ∧
      StretchPure rail (decoWordAt P i false) (n - (n - m) / 2) n := by
  have hk : (n - m) / 2 = Y.length := by
    subst hn hm
    simp only [List.length_append, length_dualWord]
    omega
  have hlenP : (decoWordAt P i true).length = n := by
    rw [hn, ← hW, List.length_map]
  rw [hk]
  refine ⟨⟨false, fun t ht => ?_⟩, ⟨false, fun t ht => ?_⟩⟩
  · simp only [List.drop_zero, Nat.sub_zero] at ht
    have h1 : t.1 ∈ ((decoWordAt P i true).take Y.length).map Prod.fst := List.mem_map_of_mem ht
    rw [List.map_take, hW, List.take_left' rfl] at h1
    exact hY _ h1
  · have hfalse : decoWordAt P i false = ((decoWordAt P i true).reverse).map DecoLetter.dual := by
      simp [decoWordAt]
    rw [hfalse] at ht
    have ht' := List.mem_of_mem_take ht
    rw [← List.map_drop, List.mem_map] at ht'
    obtain ⟨u, hu, rfl⟩ := ht'
    rw [List.drop_reverse, hlenP, show n - (n - Y.length) = Y.length by omega, List.mem_reverse] at hu
    have h1 : u.1 ∈ ((decoWordAt P i true).take Y.length).map Prod.fst := List.mem_map_of_mem hu
    rw [List.map_take, hW, List.take_left' rfl] at h1
    show rail (dualLetter u.1) = false
    rw [hdual]
    exact hY _ h1

end Words

/-- An entry found by `lookup` is an entry of the list. -/
theorem pieces_lookup_mem {α : Type} {l : List (ℕ × α)} {k : ℕ} {a : α} (h : l.lookup k = some a) : (k, a) ∈ l := by
  obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp h
  rw [hl]
  simp

/-! ## Pure raw pieces -/

namespace CutGraph

section Raw

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A pure piece before the numbering of the parts.** -/
def RawPiecePure (P : DecoProgram) (rail : Letter → Bool) : RawPiece R → Prop
  | .inl _ => True
  | .inr (w, b, s, e, _) => StretchPure rail (decoWordAt P w b) s e

/-- **Numbering the parts keeps the pieces pure.** -/
theorem numberPieces_pure (P : DecoProgram) (rail : Letter → Bool) :
    ∀ (i : ℕ) (l : List (RawPiece R)), (∀ q ∈ l, RawPiecePure P rail q) →
      ∀ q ∈ numberPieces i l, PiecePure P rail q
  | _, [], _, q, hq => absurd hq List.not_mem_nil
  | i, .inl s :: ps, h, q, hq => by
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · trivial
      · exact numberPieces_pure P rail i ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) q hq
  | i, .inr (w, b, s, e, true) :: ps, h, q, hq => by
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h _ (List.mem_cons_self ..)
      · exact numberPieces_pure P rail (i + 1) ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) q hq
  | i, .inr (w, b, s, e, false) :: ps, h, q, hq => by
      simp only [numberPieces, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h _ (List.mem_cons_self ..)
      · exact numberPieces_pure P rail i ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) q hq

end Raw

/-! ## The pieces of an owner recipe -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState)

/-- **The piece of one letter is pure.** -/
theorem letterPiece_pure (t j : ℕ) (d : Bool) :
    RawPiecePure (R := R) (Dd.prog p) rail (letterPiece Dd rail p t j d) := by
  unfold letterPiece
  cases d
  · exact stretchPure_of_le_one _ (by omega)
  · exact stretchPure_of_le_one _ (by omega)

/-- The facts of a recipe that make its pieces pure: the words of its addresses read by their nodes, with one segment
per letter; pure words at its cups and caps; the island strips at their shapes, the far word off the rails; and the
sources of its transports pure. -/
structure PureFacts (r : Recipe) : Prop where
  words : ∀ a ∈ r.addresses, (decoWordAt (Dd.prog p) (Dd.raOf p a) true).map Prod.fst = p.1.1.word a
  segs : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length
  cups : r.CupsIn fun w => PureWord rail (p.1.1.word w)
  caps : r.PureCaps p.1.1 rail
  strips : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel →
    (∃ b, coreOf l = some (.sl b)) → ∃ A Y, (∀ y ∈ Y, rail y = false) ∧ p.1.1.word s = enlargedLegWord A ∧
      p.1.1.word t = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)
  sources : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l = transportLabel →
    PureWord rail (p.1.1.word s)

variable {X NT Dd transportLabel coreOf rail p}

/-- The pure facts of a composite hold for its left factor. -/
theorem PureFacts.comp_left {f g : Recipe} (h : PureFacts NT Dd transportLabel coreOf rail p (.comp f g)) :
    PureFacts NT Dd transportLabel coreOf rail p f :=
  ⟨fun a ha => h.words a (List.mem_append_left _ ha), fun a ha => h.segs a (List.mem_append_left _ ha), h.cups.1,
    h.caps.1, fun l s t hc => h.strips l s t (List.mem_append_left _ hc),
    fun l s t hc => h.sources l s t (List.mem_append_left _ hc)⟩

/-- The pure facts of a composite hold for its right factor. -/
theorem PureFacts.comp_right {f g : Recipe} (h : PureFacts NT Dd transportLabel coreOf rail p (.comp f g)) :
    PureFacts NT Dd transportLabel coreOf rail p g :=
  ⟨fun a ha => h.words a (List.mem_append_right _ ha), fun a ha => h.segs a (List.mem_append_right _ ha), h.cups.2,
    h.caps.2, fun l s t hc => h.strips l s t (List.mem_append_right _ hc),
    fun l s t hc => h.sources l s t (List.mem_append_right _ hc)⟩

/-- The pure facts of a tensor hold for its left factor. -/
theorem PureFacts.tensor_left {f g : Recipe} (h : PureFacts NT Dd transportLabel coreOf rail p (.tensor f g)) :
    PureFacts NT Dd transportLabel coreOf rail p f :=
  ⟨fun a ha => h.words a (List.mem_append_left _ ha), fun a ha => h.segs a (List.mem_append_left _ ha), h.cups.1,
    h.caps.1, fun l s t hc => h.strips l s t (List.mem_append_left _ hc),
    fun l s t hc => h.sources l s t (List.mem_append_left _ hc)⟩

/-- The pure facts of a tensor hold for its right factor. -/
theorem PureFacts.tensor_right {f g : Recipe} (h : PureFacts NT Dd transportLabel coreOf rail p (.tensor f g)) :
    PureFacts NT Dd transportLabel coreOf rail p g :=
  ⟨fun a ha => h.words a (List.mem_append_right _ ha), fun a ha => h.segs a (List.mem_append_right _ ha), h.cups.2,
    h.caps.2, fun l s t hc => h.strips l s t (List.mem_append_right _ hc),
    fun l s t hc => h.sources l s t (List.mem_append_right _ hc)⟩

variable (X) in
/-- **The pieces at the word nodes of a recipe are pure** (Lemmas 14.36 and 14.37). -/
theorem passPieces_pure (hdual : ∀ a, rail (dualLetter a) = rail a) :
    ∀ (r : Recipe), PureFacts NT Dd transportLabel coreOf rail p r → ∀ (offW : ℕ),
      ∀ x ∈ passPieces X NT Dd hpos transportLabel coreOf rail p r offW, ∀ q ∈ x.2,
        RawPiecePure (Dd.prog p) rail q
  | .coupon l s t, h, offW, x, hx, q, hq => by
      simp only [passPieces] at hx
      by_cases hl1 : NT.listOne l = true
      · simp only [hl1, ↓reduceIte] at hx
        by_cases htl : l = transportLabel
        · simp only [htl, ↓reduceIte, List.mem_singleton] at hx
          subst hx
          simp only [List.mem_singleton] at hq
          subst hq
          exact letterPiece_pure Dd rail p t 0 false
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
                  simp only [List.mem_singleton] at hq
                  subst hq
                  trivial
          | some k =>
              rw [hco] at hx
              cases k with
              | sl sg =>
                  simp only [List.mem_singleton] at hx
                  subst hx
                  obtain ⟨A, Y, hY, hs, ht⟩ := h.strips l s t (by simp [leavesOf]) hl1 htl ⟨sg, hco⟩
                  have hst := stretchPure_stripHalves hdual hY (P := Dd.prog p) (i := Dd.raOf p t)
                    (by rw [h.words t (by simp [Expr.addresses]), ht])
                    (n := (Dd.segsAt p (Dd.raOf p t)).length) (m := (Dd.segsAt p (Dd.raOf p s)).length)
                    (by rw [h.segs t (by simp [Expr.addresses]), ht])
                    (by rw [h.segs s (by simp [Expr.addresses]), hs])
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl
                  · exact hst.1
                  · exact hst.2
              | dl sg =>
                  simp only [List.mem_singleton] at hx
                  subst hx
                  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
                  rcases hj with rfl | rfl | rfl | rfl <;> exact letterPiece_pure Dd rail p t j _
              | _ =>
                  cases htab : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                    (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
                  | none => simp [htab] at hx
                  | some e =>
                      simp only [htab, Option.map_some, Option.toList_some, List.mem_singleton] at hx
                      subst hx
                      simp only [List.mem_singleton] at hq
                      subst hq
                      trivial
      · simp only [hl1] at hx
        exact absurd hx List.not_mem_nil
  | .identity _, _, _, x, hx, _, _ => by simp [passPieces] at hx
  | .cup w, h, offW, x, hx, q, hq => by
      simp only [passPieces, List.mem_singleton] at hx
      subst hx
      have hw := h.words w (by simp [Expr.addresses])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact stretchPure_of_pureWord hdual hw h.cups _ _ _
  | .cap w, h, offW, x, hx, q, hq => by
      simp only [passPieces] at hx
      split at hx
      · exact absurd hx List.not_mem_nil
      · simp only [List.mem_singleton] at hx
        subst hx
        have hw := h.words w (by simp [Expr.addresses])
        have hp : PureWord rail (p.1.1.word w) := h.caps
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact stretchPure_of_pureWord hdual hw hp _ _ _
  | .comp f g, h, offW, x, hx, q, hq => by
      simp only [passPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passPieces_pure hdual f h.comp_left _ x hx q hq
      · exact passPieces_pure hdual g h.comp_right _ x hx q hq
  | .tensor f g, h, offW, x, hx, q, hq => by
      simp only [passPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passPieces_pure hdual f h.tensor_left _ x hx q hq
      · exact passPieces_pure hdual g h.tensor_right _ x hx q hq

/-- **The pieces at the inputs of a recipe are pure**: the source word of a transport is pure. -/
theorem passInputPieces_pure (hdual : ∀ a, rail (dualLetter a) = rail a) :
    ∀ (r : Recipe), PureFacts NT Dd transportLabel coreOf rail p r → ∀ (offW : ℕ),
      ∀ x ∈ passInputPieces NT Dd transportLabel p (R := R) r offW, RawPiecePure (Dd.prog p) rail x.2
  | .coupon l s t, h, offW, x, hx => by
      simp only [passInputPieces] at hx
      split at hx
      · rename_i hc
        simp only [List.mem_singleton] at hx
        subst hx
        exact stretchPure_of_pureWord hdual (h.words s (by simp [Expr.addresses]))
          (h.sources l s t (by simp [leavesOf]) hc.1 hc.2) _ _ _
      · exact absurd hx List.not_mem_nil
  | .identity _, _, _, x, hx => by simp [passInputPieces] at hx
  | .cup _, _, _, x, hx => by simp [passInputPieces] at hx
  | .cap _, _, _, x, hx => by simp [passInputPieces] at hx
  | .comp f g, h, offW, x, hx => by
      simp only [passInputPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passInputPieces_pure hdual f h.comp_left _ x hx
      · exact passInputPieces_pure hdual g h.comp_right _ x hx
  | .tensor f g, h, offW, x, hx => by
      simp only [passInputPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passInputPieces_pure hdual f h.tensor_left _ x hx
      · exact passInputPieces_pure hdual g h.tensor_right _ x hx

/-- **The pieces of a port are pure** when its ribbon is off the rails, in both orientations, and so are their
mirrors. -/
theorem portPieces_pure (q : ℕ × Bool)
    (hq : ∀ vk, portVertex p q = some vk → ∀ b, ∀ t ∈ decoWordAt (Dd.prog p) (Dd.addrOf p q.1) b, rail t.1 = false) :
    (∀ x ∈ portPieces (R := R) Dd rail p q, RawPiecePure (Dd.prog p) rail x) ∧
      ∀ n, ∀ x ∈ (portPieces (R := R) Dd rail p q).map (mirrorPiece n), RawPiecePure (Dd.prog p) rail x := by
  unfold portPieces
  cases hv : portVertex p q with
  | none => exact ⟨fun x hx => absurd hx List.not_mem_nil, fun _ x hx => by simp at hx⟩
  | some vk =>
      have hoff := hq vk hv
      refine ⟨fun x hx => ?_, fun n x hx => ?_⟩
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact stretchPure_of_all (hoff _) _ _
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
        exact stretchPure_of_all (hoff _) _ _

variable (X) in
/-- **The pieces read at every origin of a key are pure** (Lemmas 14.36 and 14.37): the pieces of the word
nodes of an owner, and the pieces of the ports at the cups and caps of rotations and ribbons. -/
theorem originPieces_pure (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hown : ∀ v r, (vertexAt p v).1 = .inr r → PureFacts NT Dd transportLabel coreOf rail p r)
    (hports : ∀ q vk, portVertex p q = some vk →
      ∀ b, ∀ t ∈ decoWordAt (Dd.prog p) (Dd.addrOf p q.1) b, rail t.1 = false) :
    ∀ o, ∀ q ∈ originPieces X NT Dd hpos transportLabel coreOf rail p o, PiecePure (Dd.prog p) rail q := by
  intro o
  cases o with
  | word v k =>
      simp only [originPieces]
      split
      · rename_i r hr
        refine numberPieces_pure _ _ 0 _ fun q hq => ?_
        cases hlk : (passPieces X NT Dd hpos transportLabel coreOf rail p r 0).lookup k with
        | none => rw [hlk] at hq; exact absurd hq List.not_mem_nil
        | some l =>
            rw [hlk, Option.getD_some] at hq
            exact passPieces_pure X hpos hdual r (hown v r hr) 0 (k, l) (pieces_lookup_mem hlk) q hq
      · intro q hq
        exact absurd hq List.not_mem_nil
  | rotCup q₀ _ =>
      simp only [originPieces]
      have h := portPieces_pure (R := R) q₀ (hports q₀)
      refine numberPieces_pure _ _ 0 _ fun q hq => ?_
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 _ q (List.mem_reverse.mp hq)
      · exact h.1 q hq
  | rotCap q₀ _ =>
      simp only [originPieces]
      have h := portPieces_pure (R := R) q₀ (hports q₀)
      refine numberPieces_pure _ _ 0 _ fun q hq => ?_
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 _ q (List.mem_reverse.mp hq)
      · exact h.1 q hq
  | ribCap q₀ _ q₁ _ =>
      simp only [originPieces]
      refine numberPieces_pure _ _ 0 _ fun q hq => ?_
      rcases List.mem_append.mp hq with hq | hq
      · exact (portPieces_pure (R := R) q₀ (hports q₀)).1 q hq
      · exact (portPieces_pure (R := R) q₁ (hports q₁)).1 q hq

/-- **The pieces read at the input of every origin are pure.** -/
theorem inputPieces_pure (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hown : ∀ v r, (vertexAt p v).1 = .inr r → PureFacts NT Dd transportLabel coreOf rail p r) :
    ∀ o, ∀ q ∈ inputPieces (R := R) NT Dd transportLabel p o, PiecePure (Dd.prog p) rail q := by
  intro o
  cases o with
  | word v k =>
      simp only [inputPieces]
      split
      · rename_i r hr
        refine numberPieces_pure _ _ 0 _ fun q hq => ?_
        cases hlk : (passInputPieces NT Dd transportLabel p (R := R) r 0).lookup k with
        | none => rw [hlk] at hq; exact absurd hq List.not_mem_nil
        | some x =>
            rw [hlk, Option.toList_some, List.mem_singleton] at hq
            rw [hq]
            exact passInputPieces_pure hdual r (hown v r hr) 0 (k, x) (pieces_lookup_mem hlk)
      · intro q hq
        exact absurd hq List.not_mem_nil
  | _ => intro q hq; exact absurd hq List.not_mem_nil

end Owner

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The owners of the respelled terminal state of the route have the facts of pure pieces** (Lemma 14.37): their
words read by their copies with one segment per letter, their cups and caps pure, their island strips at the strip
shape with the far word old, their transports from a word of old letters and a current. -/
theorem routePureFacts {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) :
    ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      PureFacts (routeTableSide X).NT (routeDeco X p) TL CO (routeRail X) (respellState p) r := by
  intro v r hr
  have wf := hT.wellFormed
  have hv : v < (respellState p).1.2.2.length := by
    by_contra hlt
    have hnone : (respellState p).1.2.2[v]? = none := List.getElem?_eq_none (by omega)
    simp [vertexAt, hnone] at hr
  have hvm := vertexAt_mem (respellState p) hv
  have typed' := MacroState.routeTyped_respell (T := TT) (routeTyping X) wf typed
  have hcups' := hcups.respell wf.recipes
  have hcaps' := hcaps.respell wf.recipes
  have haddr : ∀ a ∈ r.addresses, a ∈ recipeAddrs (respellState p) := by
    intro a ha
    unfold recipeAddrs
    rw [List.mem_dedup]
    refine List.mem_flatMap.mpr ⟨_, hvm, ?_⟩
    rw [hr]
    exact ha
  refine ⟨fun a ha => ?_, fun a ha => routeDeco_segs_length X hT hprobes typed hlabels hvm hr ha,
    (hcups' _ hvm r hr).mono fun w h => pureWord_of_off h, hcaps' _ hvm r hr, ?_, ?_⟩
  · show (((routeDeco X p).prog (respellState p)).word ((routeDeco X p).raOf (respellState p) a)).map Prod.fst = _
    rw [word_eraseDecorated]
    exact words_derivedRa _ (respellState p) (haddr a ha)
  · intro l s t hc hl1 htl ⟨b, hk⟩
    obtain ⟨-, -, -, hisl, -⟩ := typed'.2.2.2 _ hvm r hr (l, s, t) (triple_of_coupon_mem_leavesOf hc)
    obtain ⟨s', hs'⟩ := mem_islandLabels_of_routeCoreOf TT hk
    have hsh := coreShapeAt_of_coreShapeOf (routeCoreNodup X (routeTyping X)) hk (hisl s' hs')
    obtain ⟨Y, hY, hYw⟩ := hsh
    obtain ⟨h1, h2⟩ := Prod.mk.inj hYw
    exact ⟨_, Y, fun y hy => routeRail_old X y (hY y hy), h1, h2⟩
  · intro l s t hc _ htl
    obtain ⟨htr, -⟩ := typed'.2.2.2 _ hvm r hr (l, s, t) (triple_of_coupon_mem_leavesOf hc)
    obtain ⟨W, M, hW, hM, hsw, -⟩ := htr htl
    refine pureWord_of_off ?_
    rw [hsw]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact routeRail_old X a (hW a ha)
    · rw [List.mem_singleton.mp ha]
      exact (routeTyping X).cur_offRail M hM

/-- **The ribbons of the respelled terminal state of the route are off the rails in both orientations** (Lemma 14.34):
the word of a ribbon in the decorated replay is its word in the drawing, a word of old letters. -/
theorem routePortsOff {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) :
    ∀ q vk, portVertex (respellState p) q = some vk → ∀ b,
      ∀ t ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).addrOf (respellState p) q.1) b,
        routeRail X t.1 = false := by
  intro q₀ vk hq b t ht
  obtain ⟨u, k⟩ := vk
  have hF := route_seg_facts X hT hprobes typed hlabels
  have hT' := respellState_terminal TT p hT hprobes
  obtain ⟨hu, hk, rfl⟩ := portVertex_spec hq
  have he := port_mem_ribbons hF hu hk
  have hw : (((routeDeco X p).prog (respellState p)).word
      ((routeDeco X p).addrOf (respellState p) (portOf (respellState p) u k).1)).map Prod.fst =
      macroWord (respellState p).1 (portOf (respellState p) u k).1 := by
    have h1 := ribbonWord_terminal (NT := (routeTableSide X).NT) (listOne := LO) (tsrc := TS) (rail := routeRail X) he
    erw [h1]
    exact (replayLetters_terminal hF he).1
  have hold : ∀ x ∈ decoWordAt ((routeDeco X p).prog (respellState p))
      ((routeDeco X p).addrOf (respellState p) (portOf (respellState p) u k).1) true, routeRail X x.1 = false := by
    intro x hx
    have hx' : x.1 ∈ macroWord (respellState p).1 (portOf (respellState p) u k).1 := by
      rw [← hw]
      exact List.mem_map_of_mem hx
    exact routeRail_old X x.1 (hT'.oldLetters _ he _ hx')
  cases b with
  | true => exact hold t ht
  | false =>
      obtain ⟨x, hx, e⟩ := mem_decoWordAt_false ht
      rw [e, routeRail_dual]
      exact hold x hx

/-- **Every piece read at a key of the route, and at its input, is pure** (Lemmas 14.36 and 14.37): at the
respelled terminal state, at every origin, so the merged value has one block per piece. -/
theorem routePieces_pure {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) :
    (∀ o, ∀ q ∈ originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) o,
        PiecePure ((routeDeco X p).prog (respellState p)) (routeRail X) q) ∧
      ∀ o, ∀ q ∈ inputPieces (R := RD) (routeTableSide X).NT (routeDeco X p) TL (respellState p) o,
        PiecePure ((routeDeco X p).prog (respellState p)) (routeRail X) q :=
  ⟨originPieces_pure XE hpos (routeRail_dual X) (routePureFacts X hT hprobes typed hlabels hcaps hcups)
      (routePortsOff X hT hprobes typed hlabels),
    inputPieces_pure (routeRail_dual X) (routePureFacts X hT hprobes typed hlabels hcaps hcups)⟩

end Route

end CutGraph

/-! ## Pure pieces in other programs -/

section Carry

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A pure piece stays pure in an extension of the program**, its node in the program. -/
theorem PiecePure.extend {P P' : DecoProgram} (hext : ∃ more, P' = P ++ more) {rail : Letter → Bool} :
    ∀ {q : KeyPiece R₀}, (∀ w b s e i, q = .inr (w, b, s, e, i) → w < P.length) → PiecePure P rail q →
      PiecePure P' rail q
  | .inl _, _, _ => trivial
  | .inr (w, b, s, e, i), hlt, h => by
      obtain ⟨more, rfl⟩ := hext
      have hw : (P ++ more).word w = P.word w := DecoProgram.word_append P more (hlt w b s e i rfl)
      show StretchPure rail (decoWordAt (P ++ more) w b) s e
      have h' : StretchPure rail (decoWordAt P w b) s e := h
      simpa only [decoWordAt, hw] using h'

/-- **A pure stretch piece stays pure at a node of another program with the same word.** -/
theorem PiecePure.moved {P P' : DecoProgram} {rail : Letter → Bool} {w w' : ℕ} {b : Bool} {s e : ℕ}
    {i : Option ℕ} (hw : P'.word w' = P.word w) (h : PiecePure (R₀ := R₀) P rail (.inr (w, b, s, e, i))) :
    PiecePure (R₀ := R₀) P' rail (.inr (w', b, s, e, i)) := by
  show StretchPure rail (decoWordAt P' w' b) s e
  have h' : StretchPure rail (decoWordAt P w b) s e := h
  simpa only [decoWordAt, hw] using h'

end Carry

end SymPlGH.Record.Direct
