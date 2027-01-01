module

public import SymPlGH.Paper.Section14CompositeBodiesFrame

/-!
# The maps of the stored forms in a construction (C1) (Section 14.10, Lemma 14.43, 'A port is bounded')

A map applied after a local tensor puts its discs and legs into the construction (C1) of the composite (`compParts`).
The map of a stored form puts at most one disc and one string of at most `c` letters there (`Record.MapShape.size`):
it is a node with at most one disc (`nodeParts_body_one`: every node but a juxtaposition, a tensor product, an
identity and a fixed scalar), a fixed scalar times such a map, or the identity of a string of at most `c` letters.
That shape is read off the expressions and the program (`Record.MapShape`), so it holds in every record that extends
the record (`Record.MapShape.extend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-! ## Nodes with at most one disc in a construction -/

/-- **A node that puts at most one disc into a construction (C1)**: neither a juxtaposition, nor a tensor product, nor
an identity, nor a fixed scalar. -/
def ENode.OneDisc : ENode → Prop
  | .juxt _ _ => False
  | .mtensor _ _ => False
  | .ident _ => False
  | .scalar _ _ => False
  | _ => True

/-- The parts of a disc put the disc alone into a construction. -/
def NodeParts.OneBody (np : NodeParts P) : Prop := ∀ b, np.body = some b → ∃ d, b = .disc d .nil

theorem oneBody_none : NodeParts.OneBody (⟨none, none, none⟩ : NodeParts P) := fun b e => by cases e

theorem oneBody_discParts (d : Disc Letter (Piece P)) : NodeParts.OneBody (discParts d) := fun b e => by
  simp only [discParts, Option.some.injEq] at e
  exact ⟨d, e.symm⟩

theorem oneBody_compParts (ws : WordProgram) (na nm : NodeParts P) : (compParts Cat ws na nm).OneBody := by
  unfold compParts
  split
  · split_ifs
    · exact oneBody_discParts _
    · exact oneBody_none
  · exact oneBody_none

theorem oneBody_regroupParts (ws : WordProgram) (na nb : NodeParts P) (T : Option (List Item)) :
    (regroupParts Cat ws na nb T).OneBody := by
  unfold regroupParts
  split
  · split_ifs
    · exact oneBody_discParts _
    · exact oneBody_compParts Cat ws _ _
  · exact oneBody_compParts Cat ws _ _

/-- **A node with at most one disc puts at most that disc into a construction (C1).** -/
theorem nodeParts_body_one (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (env : ℕ → NodeParts P) (i : ℕ) {e : ENode} (he : ENode.OneDisc e) :
    (nodeParts Cat ws leg K legs G env i e).OneBody := by
  intro b hb
  cases e with
  | fixed t s g =>
      simp only [nodeParts] at hb
      split at hb
      · simp only [localParts, Option.some.injEq] at hb; exact ⟨_, hb.symm⟩
      · cases hb
  | fixedMap t s g =>
      simp only [nodeParts] at hb
      split at hb
      · simp only [localParts, Option.some.injEq] at hb; exact ⟨_, hb.symm⟩
      · cases hb
  | cup p =>
      simp only [nodeParts, Option.some.injEq] at hb; exact ⟨_, hb.symm⟩
  | placeCup p a n =>
      simp only [nodeParts] at hb
      split at hb
      · simp only [Option.map_eq_some_iff] at hb
        obtain ⟨da, -, rfl⟩ := hb
        exact ⟨_, rfl⟩
      · cases hb
  | rotate a k =>
      simp only [nodeParts] at hb
      split at hb
      · exact oneBody_discParts _ b hb
      · cases hb
  | close a n p =>
      simp only [nodeParts] at hb
      split at hb
      · exact oneBody_discParts _ b hb
      · cases hb
  | bend a k =>
      simp only [nodeParts] at hb
      split at hb
      · exact oneBody_discParts _ b hb
      · cases hb
  | apply m a => exact oneBody_compParts Cat ws _ _ b hb
  | mcomp a m => exact oneBody_regroupParts Cat ws _ _ _ b hb
  | transport _ _ _ => simp [nodeParts] at hb
  | rotMap tR tL j k =>
      simp only [nodeParts] at hb
      split at hb
      · exact oneBody_discParts _ b hb
      · cases hb
  | detached t w =>
      simp only [nodeParts] at hb
      split at hb
      · split at hb
        · exact oneBody_discParts _ b hb
        · cases hb
      · cases hb
  | juxt _ _ => exact absurd he id
  | mtensor _ _ => exact absurd he id
  | ident _ => exact absurd he id
  | scalar _ _ => exact absurd he id

/-! ## The shape of a map -/

variable (c : ℕ)

/-- **A map of at most one disc and one string of at most `c` letters**, read off the expressions and the program: a
node with at most one disc, a fixed scalar times such a map, or the identity of a string of at most `c` letters. -/
inductive Record.MapShape (r : Record) : ℕ → Prop
  | one {m : ℕ} {e : ENode} : r.exprs[m]? = some e → ENode.OneDisc e → Record.MapShape r m
  | scalar {m c₀ a : ℕ} : r.exprs[m]? = some (.scalar c₀ a) → a < m → Record.MapShape r a → Record.MapShape r m
  | ident {m p : ℕ} : r.exprs[m]? = some (.ident p) → p < r.program.length →
      (Cat.flatW (r.program.word p)).length ≤ c → Record.MapShape r m

/-- **The first node is a node with at most one disc.** -/
def Record.Node0 (r : Record) : Prop := ∃ e, r.exprs[0]? = some e ∧ ENode.OneDisc e

/-- **The maps of the stored forms** have the shape. -/
def Record.FormShape (r : Record) : Prop := ∀ fm ∈ r.forms, Record.MapShape Cat c r fm.map

variable {Cat leg K c}

theorem Record.MapShape.extend {r R : Record} (h : r.Extends R) {m : ℕ} (hm : Record.MapShape Cat c r m) :
    Record.MapShape Cat c R m := by
  induction hm with
  | one e ho => exact .one (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ho
  | scalar e ha _ ih => exact .scalar (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ha ih
  | ident e hp hc =>
      obtain ⟨more, hmore⟩ := h.program
      refine .ident (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e))
        (by rw [hmore, List.length_append]; omega) (by rw [extends_word h hp]; exact hc)

theorem Record.Node0.extend {r R : Record} (h : r.Extends R) (h0 : Record.Node0 r) : Record.Node0 R := by
  obtain ⟨e, he, ho⟩ := h0
  exact ⟨e, by rw [← he]; exact extends_getElem? h (lt_of_getElem?_some he), ho⟩

theorem Record.Node0.shape {r : Record} (h0 : Record.Node0 r) : Record.MapShape Cat c r 0 := by
  obtain ⟨e, he, ho⟩ := h0
  exact .one he ho

/-- **A map of the shape puts at most one disc and one string of at most `c` letters into a construction (C1).** -/
theorem Record.MapShape.size {R : Record} {m : ℕ} (hm : Record.MapShape Cat c R m) :
    ∀ b, (Record.partsAt Cat leg K R m).body = some b → Body.Size 1 1 c b := by
  induction hm with
  | @one m e he ho =>
      intro b hb
      have hj : m < R.exprs.length := lt_of_getElem?_some he
      rw [partsAt_eq Cat leg K R m hj, getElem_of_getElem?_some he] at hb
      obtain ⟨d, rfl⟩ := nodeParts_body_one Cat leg K _ _ _ _ _ ho b hb
      exact (Body.size_disc d).mono le_rfl (by omega) (by omega)
  | @scalar m c₀ a he ha _ ih =>
      intro b hb
      have hj : m < R.exprs.length := lt_of_getElem?_some he
      rw [partsAt_eq Cat leg K R m hj, getElem_of_getElem?_some he] at hb
      simp only [nodeParts, if_pos ha] at hb
      exact ih b hb
  | @ident m p he hp hc =>
      intro b hb
      have hj : m < R.exprs.length := lt_of_getElem?_some he
      rw [partsAt_eq Cat leg K R m hj, getElem_of_getElem?_some he] at hb
      simp only [nodeParts, Option.some.injEq] at hb
      subst hb
      exact (Body.size_leg _).mono (by omega) le_rfl hc

/-- The maps of the stored forms, read in a record that extends the record. -/
theorem Record.FormShape.size {r R : Record} (hF : Record.FormShape Cat c r) (h : r.Extends R) {fm : BVForm}
    (hfm : fm ∈ r.forms) : ∀ b, (Record.partsAt Cat leg K R fm.map).body = some b → Body.Size 1 1 c b :=
  ((hF fm hfm).extend h).size

end SymPlGH.Paper.Section14Composite
