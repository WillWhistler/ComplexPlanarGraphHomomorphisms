module

public import SymPlGH.Paper.Section14CompositeBodies
public import SymPlGH.Paper.Section14CompositeSourcesFrame

/-!
# The constructions (C1) of the nodes, read in a final record (Section 14.10, Lemma 14.43, 'A port is bounded')

A construction (C1) is **fine** (`Body.Fine`) when its discs with its room for cuts, its strings of legs with the room,
and the letters of its legs are bounded. A cup placed in its front keeps it fine (`Body.fine_insertCup`): the discs and
the room together do not grow, nor the strings of legs and the room (`Body.counts_insertCup`), and the letters of the
legs stay (`Body.legLetters_insertCup`). A construction (C1) of boundedly many discs, strings of legs and letters of legs
(`Body.Size`) is fine, the room being at most the number of letters.

A node is **checked** (`Record.BodyOK`) when the construction of its disc, if that disc is a construction (C1), is
fine. Every node of a record is checked when every node is of the following kinds or is checked by the move that writes
it (`ENode.BCritical`: a map applied to a node, a composite of two maps, and a bending): a fixed tensor, whose legs are
those of a coupon of the signature (`fixed_flat_length`); a juxtaposition and a tensor product, of two discs; a placed
cup; a fixed scalar times a node; the map of a detached tree, of one disc; and the nodes without a construction (C1)
(`bodyOK_of_not_critical`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Generic

variable {W A : Type} (K : Kinds W A)

/-- **A fine construction (C1)**: its discs with its room for cuts at most `D`, its strings of legs with the room at
most `B`, and its letters of legs at most `L`. -/
def Body.Fine (D B L : ℕ) (b : Body W A) : Prop :=
  b.discs + b.cutRoom ≤ D ∧ b.legStrings + b.cutRoom ≤ B ∧ b.legLetters ≤ L

/-- **A construction (C1) of at most `d` discs, `k` strings of legs and `l` letters of legs.** -/
def Body.Size (d k l : ℕ) (b : Body W A) : Prop := b.discs ≤ d ∧ b.legStrings ≤ k ∧ b.legLetters ≤ l

theorem Body.Size.fine {d k l : ℕ} {b : Body W A} (h : Body.Size d k l b) : Body.Fine (d + l) (k + l) l b := by
  have := Body.cutRoom_le_legLetters b
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, h3⟩

theorem Body.Size.mono {d k l d' k' l' : ℕ} {b : Body W A} (h : Body.Size d k l b) (hd : d ≤ d') (hk : k ≤ k')
    (hl : l ≤ l') : Body.Size d' k' l' b :=
  ⟨h.1.trans hd, h.2.1.trans hk, h.2.2.trans hl⟩

theorem Body.Fine.mono {D B L D' B' L' : ℕ} {b : Body W A} (h : Body.Fine D B L b) (hd : D ≤ D') (hk : B ≤ B')
    (hl : L ≤ L') : Body.Fine D' B' L' b :=
  ⟨h.1.trans hd, h.2.1.trans hk, h.2.2.trans hl⟩

theorem Body.legStrings_append : ∀ a b : Body W A, (a.append b).legStrings = a.legStrings + b.legStrings
  | .nil, b => by simp [Body.append, Body.legStrings]
  | .disc d r, b => by simp only [Body.append, Body.legStrings, Body.legStrings_append r b]
  | .leg w r, b => by simp only [Body.append, Body.legStrings, Body.legStrings_append r b]; omega

theorem Body.legLetters_append : ∀ a b : Body W A, (a.append b).legLetters = a.legLetters + b.legLetters
  | .nil, b => by simp [Body.append, Body.legLetters]
  | .disc d r, b => by simp only [Body.append, Body.legLetters, Body.legLetters_append r b]
  | .leg w r, b => by simp only [Body.append, Body.legLetters, Body.legLetters_append r b]; omega

theorem Body.Size.append {d k l d' k' l' : ℕ} {a b : Body W A} (ha : Body.Size d k l a) (hb : Body.Size d' k' l' b) :
    Body.Size (d + d') (k + k') (l + l') (a.append b) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [Body.discs_append]; omega
  · rw [Body.legStrings_append]; omega
  · rw [Body.legLetters_append]; omega

theorem Body.size_nil : Body.Size 0 0 0 (.nil : Body W A) := by simp [Body.Size, Body.discs, Body.legStrings, Body.legLetters]

theorem Body.size_disc (d : Disc W A) : Body.Size 1 0 0 (.disc d .nil) := by
  simp [Body.Size, Body.discs, Body.legStrings, Body.legLetters]

theorem Body.size_leg (w : List W) : Body.Size 0 1 w.length (.leg w .nil : Body W A) := by
  simp [Body.Size, Body.discs, Body.legStrings, Body.legLetters]

theorem Body.size_two (d d' : Disc W A) : Body.Size 2 0 0 (.disc d (.disc d' .nil)) := by
  simp [Body.Size, Body.discs, Body.legStrings, Body.legLetters]

/-- **A cup placed in a front keeps the letters of the legs.** -/
theorem Body.legLetters_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W),
    (b.insertCup K n X).legLetters = b.legLetters
  | .nil, _, X => by unfold Body.insertCup; simp [Body.legLetters]
  | .disc d r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.legLetters]
      · simp only [Body.legLetters]; exact Body.legLetters_insertCup r _ X
  | .leg w r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp only [Body.legLetters, List.length_take, List.length_drop]; omega
      · simp only [Body.legLetters]; rw [Body.legLetters_insertCup r _ X]

/-- **A cup placed inside the front of a fine construction (C1) keeps it fine.** -/
theorem Body.fine_insertCup {D B L : ℕ} {b : Body W A} {n : ℕ} {X : List W} (h : Body.Fine D B L b) (h1 : 1 ≤ n)
    (h2 : n < (Body.front K b).length) : Body.Fine D B L (b.insertCup K n X) := by
  obtain ⟨c1, c2⟩ := Body.counts_insertCup K b n X h1 h2
  obtain ⟨f1, f2, f3⟩ := h
  exact ⟨by omega, by omega, by rw [Body.legLetters_insertCup]; exact f3⟩

/-- **A cup placed in the front of a disc**: when the disc is a construction (C1), the new construction is fine if the
old one is; otherwise a new construction (C1) is one of two discs. -/
theorem Disc.fine_insertCup {D B L : ℕ} (hD : 2 ≤ D) (Δ : Disc W A) (n : ℕ) (X : List W)
    (h : ∀ p lam b, Δ = .local p lam b → Body.Fine D B L b) :
    ∀ p lam b, Δ.insertCup K n X = .local p lam b → Body.Fine D B L b := by
  have two : ∀ (d d' : Disc W A), Body.Fine D B L (.disc d (.disc d' .nil)) := fun d d' =>
    ((Body.size_two d d').fine).mono (by omega) (by omega) (by omega)
  intro p lam b e
  cases Δ with
  | «local» q l b0 =>
      unfold Disc.insertCup at e
      split_ifs at e with e1 e2
      · cases e; exact two _ _
      · cases e; exact two _ _
      · cases e
        simp only [Disc.front] at e2
        exact Body.fine_insertCup K (h _ _ b0 rfl) (by omega) (by omega)
  | wrap q Y chi d =>
      unfold Disc.insertCup at e
      split_ifs at e <;> cases e <;> exact two _ _
  | bend Y =>
      unfold Disc.insertCup at e
      split_ifs at e <;> cases e <;> exact two _ _
  | pairing d L' Y R pp =>
      unfold Disc.insertCup at e
      split_ifs at e <;> cases e <;> exact two _ _
  | bendFront q d Y =>
      unfold Disc.insertCup at e
      split_ifs at e <;> cases e <;> exact two _ _

/-- **The cups of the blocks of a string placed in the front of a disc**, nested: a construction (C1) that arises is
fine when the old one is. -/
theorem Disc.fine_insertCups {D B L : ℕ} (hD : 2 ≤ D) : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)),
    (∀ p lam b, Δ = .local p lam b → Body.Fine D B L b) →
    ∀ p lam b, Δ.insertCups K n Xs = .local p lam b → Body.Fine D B L b
  | Δ, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.fine_insertCups hD _ _ Xs (Disc.fine_insertCup K hD Δ n X h)

end Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-! ## The legs of a fixed tensor -/

/-- **The largest number of outputs of a coupon** of the signature. -/
def couponWidth (P : PlusData) : ℕ := Finset.univ.sup fun k : Fin P.R.signature.coupons => (P.R.signature.output k).length

theorem output_le_couponWidth (k : Fin P.R.signature.coupons) : (P.R.signature.output k).length ≤ couponWidth P :=
  Finset.le_sup (f := fun k : Fin P.R.signature.coupons => (P.R.signature.output k).length) (Finset.mem_univ k)

/-- **The legs of a fixed tensor are those of a coupon**: the front of the local tensor of a fixed tensor has at most as
many letters as a coupon has outputs. -/
theorem fixed_flat_length (ws : WordProgram) (i : ℕ) {t : ℕ} {u v : Word} {x : CExpr P.R.signature}
    (h : Cat.occSelAt ws leg i 0 (Cat.fixed t u v) (Cat.flatW u) (Cat.flatW v) = some x) :
    (Cat.flatW v).length ≤ couponWidth P := by
  unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at h
  rcases hk : Cat.fixed t u v with _ | k
  · rw [hk] at h; cases h
  · have := (Cat.fixed_words t u v k hk).2
    have e : (Cat.flatW v).length = (P.R.signature.output k).length := by
      rw [this, List.length_map]; rfl
    rw [e]; exact output_le_couponWidth k

/-! ## Checked nodes -/

variable (D B L : ℕ)

/-- **A node is checked**: the construction of its disc, if that disc is a construction (C1), is fine. -/
def Record.BodyOK (R : Record) (j : ℕ) : Prop :=
  ∀ p lam b, (Record.partsAt Cat leg K R j).disc = some (.local p lam b) → Body.Fine D B L b

/-- **The nodes that a move checks itself**: a map applied to a node, a composite of two maps, and a bending. -/
def ENode.BCritical : ENode → Prop
  | .apply _ _ => True
  | .mcomp _ _ => True
  | .bend _ _ => True
  | _ => False

/-- The environment of a node: the parts of the earlier nodes. -/
abbrev env_at (R : Record) (j : ℕ) : ℕ → NodeParts P :=
  fun a => if a < j then Record.partsAt Cat leg K R a else ⟨none, none, none⟩

variable {Cat leg K D B L}

/-- **When every node is checked, the constructions (C1) of the discs of the nodes are bounded.** -/
theorem Record.bodiesBounded_of_bodyOK {R : Record} (h : ∀ j, j < R.exprs.length → Record.BodyOK Cat leg K D B L R j) :
    Record.BodiesBounded Cat leg K R D L B := by
  intro j Δ hΔ p lam b e
  subst e
  have hj := Record.lt_of_partsAt_disc Cat leg K R hΔ
  obtain ⟨h1, h2, h3⟩ := h j hj p lam b hΔ
  exact ⟨by omega, h3, by omega⟩

theorem envAt_disc_local {R : Record} {j : ℕ} (hlt : ∀ i, i < j → Record.BodyOK Cat leg K D B L R i) :
    ∀ a p lam b, (env_at Cat leg K R j a).disc = some (.local p lam b) → Body.Fine D B L b := by
  intro a p lam b e
  by_cases ha : a < j
  · rw [env_at, if_pos ha] at e; exact hlt a ha p lam b e
  · rw [env_at, if_neg ha] at e; cases e

/-- **A node that the moves need not check is checked** when the earlier nodes are. -/
theorem bodyOK_of_not_critical (hD : 2 ≤ D) (hW : couponWidth P ≤ L) (hDW : couponWidth P ≤ D)
    (hBW : couponWidth P + 1 ≤ B) {R : Record} {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e) (hc : ¬ ENode.BCritical e)
    (hlt : ∀ i, i < j → Record.BodyOK Cat leg K D B L R i) : Record.BodyOK Cat leg K D B L R j := by
  have hj : j < R.exprs.length := lt_of_getElem?_some he
  have hE := envAt_disc_local (Cat := Cat) (leg := leg) (K := K) hlt
  have two : ∀ (d d' : Disc Letter (Piece P)), Body.Fine D B L (.disc d (.disc d' .nil)) := fun d d' =>
    ((Body.size_two d d').fine).mono (by omega) (by omega) (by omega)
  intro p lam b hΔ
  rw [partsAt_eq Cat leg K R j hj, getElem_of_getElem?_some he] at hΔ
  cases e with
  | fixed t s g =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · next x hx =>
        simp only [localParts, Option.some.injEq, Disc.local.injEq] at hΔ
        obtain ⟨-, -, rfl⟩ := hΔ
        have := fixed_flat_length Cat leg R.program j hx
        exact ((Body.size_leg _).fine).mono (by omega) (by omega) (by omega)
      · cases hΔ
  | fixedMap t s g =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · next x hx =>
        simp only [localParts, Option.some.injEq, Disc.local.injEq] at hΔ
        obtain ⟨-, -, rfl⟩ := hΔ
        have := fixed_flat_length Cat leg R.program j hx
        exact ((Body.size_leg _).fine).mono (by omega) (by omega) (by omega)
      · cases hΔ
  | cup p => simp [nodeParts] at hΔ
  | ident p => simp [nodeParts] at hΔ
  | scalar c a => exact hE a p lam b hΔ
  | juxt a b' =>
      simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨da, -, db, -, e⟩ := hΔ
      simp only [Disc.local.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact two _ _
  | mtensor a b' =>
      simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨da, -, db, -, e⟩ := hΔ
      simp only [Disc.local.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact two _ _
  | placeCup q a n =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · simp only [Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, e⟩ := hΔ
        exact Disc.fine_insertCups _ hD da _ _ (fun p' l' b' e' => hE a p' l' b' (by rw [hda, e'])) p lam b e
      · cases hΔ
  | rotate a k =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · simp [discParts] at hΔ
      · cases hΔ
  | close a n q =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · simp [discParts] at hΔ
      · cases hΔ
  | apply m a => exact absurd trivial hc
  | mcomp a b' => exact absurd trivial hc
  | bend a k => exact absurd trivial hc
  | transport _ _ _ => simp [nodeParts] at hΔ
  | detached t w =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · split at hΔ
        · next Δ hdd =>
          simp only [discParts, Option.some.injEq] at hΔ
          subst hΔ
          unfold detachedDisc at hdd
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdd
          obtain ⟨_, _, _, _, _, _, _, _, e⟩ := hdd
          simp only [Disc.local.injEq] at e
          obtain ⟨-, -, rfl⟩ := e
          exact ((Body.size_disc _).fine).mono (by omega) (by omega) (by omega)
        · cases hΔ
      · cases hΔ
  | rotMap tR tL j' k =>
      simp only [nodeParts] at hΔ
      split at hΔ
      · next Δ' hd =>
        obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
          rotMapDisc_eq_some Cat R.program leg hd
        simp only [discParts, Option.some.injEq, rotDisc] at hΔ
        cases hΔ
      · cases hΔ

end SymPlGH.Paper.Section14Composite
