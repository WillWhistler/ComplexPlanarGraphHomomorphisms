module

public import SymPlGH.Paper.Section14RecordPlusRunsSeries
public import SymPlGH.Paper.Section14RecordPlusRunsChainWhole
public import SymPlGH.Paper.Section14RecordPlusRunInv

/-!
# An operation that renames the letters of the items (Lemma 14.39(d): a regrouping)

Some operations of the moves leave the program, the expressions and the contents of the faces as they are and only
rename the letters of the items of the readings and of the trees: re-rooting a tree (the crossings on the path under
new keys, their sides exchanged), merging two crossings, absorbing a crossing into a readout leaf. Such an operation
is given by a map `Φ` of the letters of the diagram that is its own inverse and fixes the letters of the contents,
and a map `Ψ` of the occurrences of the nodes, its own inverse (`Record.RunIso`): they take letters, joins, ends,
occurrences and the steps of their chains of the one diagram to those of the other. Then the
runs of the two diagrams correspond letter by letter, and the operation keeps the runs of the diagram
(`plusRunInvW_of_runIso`) and the invariant of the expansion (`plusInv_of_runIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The same program, expressions and contents -/

/-- **Two records with the same program, the same expressions, the same contents of their faces and the same stored
forms.** -/
structure Record.SameContents (r r' : Record) : Prop where
  program : r'.program = r.program
  exprs : r'.exprs = r.exprs
  faces : r'.faces.length = r.faces.length
  content : ∀ f, Record.faceContent r' f = Record.faceContent r f
  forms : r'.forms = r.forms

section Same

variable {Cat K} {r r' : Record} (h : Record.SameContents r r')
include h

theorem nodeTagged_of_same (i : ℕ) : Record.nodeTagged Cat K r' i = Record.nodeTagged Cat K r i := by
  unfold Record.nodeTagged Record.exprLegs
  rw [h.program, h.exprs]

theorem contentTagged_of_same (f : ℕ) :
    Record.nodeTagged Cat K r' (Record.faceContent r' f) = Record.nodeTagged Cat K r (Record.faceContent r f) := by
  rw [nodeTagged_of_same h, h.content]

theorem legWords_of_same : Record.legWords Cat K r' = Record.legWords Cat K r := by
  funext i j
  unfold Record.legWords
  rw [h.program, h.exprs]

theorem runStarts_of_same : Record.runStarts Cat K r' = Record.runStarts Cat K r := by
  funext i j o
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
  rw [legWords_of_same h]

theorem markerAux_of_same : Record.markerAux Cat K r' = Record.markerAux Cat K r := by
  funext e
  unfold Record.markerAux Record.legAux Record.legLetter
  rw [legWords_of_same h]

theorem wAuxEnd_of_same (f : ℕ) (y : ℕ × ℕ) : Record.WAuxEnd Cat K r' f y ↔ Record.WAuxEnd Cat K r f y := by
  unfold Record.WAuxEnd
  rw [contentTagged_of_same h, markerAux_of_same h]

theorem wStart_of_same (f : ℕ) (y : ℕ × ℕ) : Record.WStart Cat K r' f y ↔ Record.WStart Cat K r f y := by
  unfold Record.WStart
  rw [contentTagged_of_same h, runStarts_of_same h]

theorem covered_of_same : Record.Covered Cat K r' ↔ Record.Covered Cat K r := by
  unfold Record.Covered
  rw [h.program, h.exprs]

end Same

/-! ## A renaming of the letters -/

/-- **An operation that renames the letters of the items**, from `r` to `r'`, by a map `Φ` of the letters that is its
own inverse and fixes the letters of the contents: the program, the expressions and the contents stay; `Φ` takes the
letters, the ends and the occurrences of each diagram to those of the other, and every join of each into a run of the
other; the shared leaves stay; for every node `q` a map `back q` takes the occurrences of `q` in `r'` to occurrences
in `r`, a map `fwd q` takes every step of a chain of `r` into a chain of `r'`, and every occurrence of `r'` is chained
to the image of its image. The occurrences are mapped for the nodes
`Old q`; a node that is not old (one that the operation writes) is not a leaf, and its occurrences in `r'` lie on one
run for each letter and are chained. -/
structure Record.RunIso (r r' : Record) (Φ : WPos → WPos) (back fwd : ℕ → WBlock → WBlock) (Old : ℕ → Prop) :
    Prop where
  same : Record.SameContents r r'
  inv : ∀ x, Φ (Φ x) = x
  content : ∀ f y, Φ (.content f y) = .content f y
  letter : ∀ x, Record.WLetter Cat K r' x → Record.WLetter Cat K r (Φ x)
  join : ∀ a b, Record.WJoin Cat K r a b → Record.WLinked Cat K r' (Φ a) (Φ b)
  join' : ∀ a b, Record.WJoin Cat K r' a b → Record.WLinked Cat K r (Φ a) (Φ b)
  wend : ∀ x, Record.WEnd Cat K r x → Record.WEnd Cat K r' (Φ x)
  wend' : ∀ x, Record.WEnd Cat K r' x → Record.WEnd Cat K r (Φ x)
  occ : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r q p x → Record.WOcc Cat K r' q p (Φ x)
  occ' : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x → Record.WOcc Cat K r q p (Φ x)
  shared : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q
  sideAux : ∀ κ k, Record.WSideAux Cat r' κ k → ∃ κ' k', Φ (.side κ 2 k) = .side κ' 2 k' ∧ Record.WSideAux Cat r κ' k'
  sideStart : ∀ κ k, Record.WSideStart Cat r κ k →
    ∃ κ' k', Φ (.side κ 2 k) = .side κ' 2 k' ∧ Record.WSideStart Cat r' κ' k'
  sideStart' : ∀ κ k, Record.WSideStart Cat r' κ k →
    ∃ κ' k', Φ (.side κ 2 k) = .side κ' 2 k' ∧ Record.WSideStart Cat r κ' k'
  block' : ∀ q, Old q → ∀ B, Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r q (back q B)
  step : ∀ q, Old q → ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' →
    Record.WStep Cat K r q B B' → Record.WChainLinked Cat K r' q (fwd q B) (fwd q B')
  backFwd : ∀ q, Old q → ∀ B, Record.WBlockAt Cat K r' q B → Record.WChainLinked Cat K r' q B (fwd q (back q B))
  newLeaf : ∀ q, ¬ Old q → ¬ ∃ c o, r'.program.getD q .empty = .letter c o
  newRibbons : ∀ q < r'.program.length, ¬ Old q → ∀ p x y, Record.WOcc Cat K r' q p x →
    Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y
  newChains : ∀ q < r'.program.length, ¬ Old q → ∀ B B', Record.WBlockAt Cat K r' q B →
    Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B'

section Iso

variable {Cat K} {r r' : Record} {Φ : WPos → WPos} {back fwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}
  (h : Record.RunIso Cat K r r' Φ back fwd Old)
include h

/-- **The runs correspond**: two letters lie on one run of `r'` exactly when their images lie on one run of `r`. -/
theorem Record.RunIso.linked (x x' : WPos) : Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r (Φ x) (Φ x') :=
  wLinked_iff_of_maps Cat K Φ Φ h.join' h.join (fun x => by rw [h.inv]; exact Relation.EqvGen.refl _) x x'

theorem Record.RunIso.twoEnds {x : WPos} (hx : Record.TwoEnds Cat K r (Φ x)) : Record.TwoEnds Cat K r' x :=
  twoEnds_of_maps Cat K Φ Φ h.linked h.wend h.wend' (fun a _ => h.inv a) (fun a _ => h.inv a) hx

theorem Record.RunIso.old_of_leaf {q : ℕ} (hl : ∃ c o, r'.program.getD q .empty = .letter c o) : Old q :=
  Classical.byContradiction fun ho => h.newLeaf q ho hl

theorem Record.RunIso.old_of_shared {q : ℕ} (hs : Record.SharedLeaf K r' q) : Old q :=
  h.old_of_leaf (by obtain ⟨⟨c, o, e, -⟩, -⟩ := hs; exact ⟨c, o, e⟩)

/-- **A renaming of the letters keeps the runs of the diagram.** -/
theorem plusRunInvW_of_runIso (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' := by
  have hs := h.same
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' e e' he he' hf hf' hc
    rw [contentTagged_of_same hs] at he he'
    rw [hs.faces] at hf hf'
    exact hr.codes f f' e e' he he' hf hf' hc
  · intro x hx
    exact h.twoEnds (hr.arcs (Φ x) (h.letter x hx))
  · intro x hx hex
    have hex' : (∃ f y, f < r.faces.length ∧ Record.WAuxEnd Cat K r f y ∧
          Record.WLinked Cat K r (Φ x) (.content f y)) ∨
        (∃ κ k, Record.WSideAux Cat r κ k ∧ Record.WLinked Cat K r (Φ x) (.side κ 2 k)) := by
      rcases hex with ⟨f, y, hf, hy, hl⟩ | ⟨κ, k, ha, hl⟩
      · rw [hs.faces] at hf
        rw [wAuxEnd_of_same hs] at hy
        rw [h.linked, h.content] at hl
        exact .inl ⟨f, y, hf, hy, hl⟩
      · obtain ⟨κ', k', e, ha'⟩ := h.sideAux κ k ha
        rw [h.linked, e] at hl
        exact .inr ⟨κ', k', ha', hl⟩
    obtain ⟨a, ⟨ha, hla⟩, huniq⟩ := hr.starts (Φ x) (h.letter x hx) hex'
    refine ⟨Φ a, ⟨?_, by rw [h.linked, h.inv]; exact hla⟩, ?_⟩
    · rcases ha with ⟨f₀, y₀, rfl, hf₀, hy₀⟩ | ⟨κ, k, rfl, hk⟩
      · rw [h.content]
        exact .inl ⟨f₀, y₀, rfl, by rw [hs.faces]; exact hf₀, (wStart_of_same hs f₀ y₀).mpr hy₀⟩
      · obtain ⟨κ', k', e, hk'⟩ := h.sideStart κ k hk
        rw [e]
        exact .inr ⟨κ', k', rfl, hk'⟩
    · rintro a' ⟨ha', hla'⟩
      have hst : ((∃ f y, Φ a' = .content f y ∧ f < r.faces.length ∧ Record.WStart Cat K r f y) ∨
          (∃ κ k, Φ a' = .side κ 2 k ∧ Record.WSideStart Cat r κ k)) := by
        rcases ha' with ⟨f₁, y₁, rfl, hf₁, hy₁⟩ | ⟨κ, k, rfl, hk⟩
        · rw [hs.faces] at hf₁
          rw [wStart_of_same hs] at hy₁
          exact .inl ⟨f₁, y₁, h.content f₁ y₁, hf₁, hy₁⟩
        · obtain ⟨κ', k', e, hk'⟩ := h.sideStart' κ k hk
          exact .inr ⟨κ', k', e, hk'⟩
      rw [h.linked] at hla'
      rw [← huniq _ ⟨hst, hla'⟩, h.inv]
  · intro q hq hsh p x hx
    have ho := h.old_of_shared hsh
    rw [hs.program] at hq
    rw [h.shared] at hsh
    exact hr.sharedNoOcc q hq hsh p (Φ x) (h.occ' q ho p x hx)
  · intro q hq hsh hex B₁ B₂ h₁ h₂
    by_cases ho : Old q
    · rw [hs.program] at hq
      rw [h.shared] at hsh
      obtain ⟨p, x, hx⟩ := hex
      exact wChainLinked_of_maps Cat K (back q) (fwd q) (h.step q ho) (h.backFwd q ho)
        h₁ h₂ (hr.chains q hq hsh ⟨p, _, h.occ' q ho p x hx⟩ _ _ (h.block' q ho B₁ h₁) (h.block' q ho B₂ h₂))
    · exact h.newChains q hq ho B₁ B₂ h₁ h₂
  · intro q hq hsh p x y hx hy
    by_cases ho : Old q
    · rw [hs.program] at hq
      rw [h.shared] at hsh
      rw [h.linked]
      exact hr.ribbons q hq hsh p _ _ (h.occ' q ho p x hx) (h.occ' q ho p y hy)
    · exact h.newRibbons q hq ho p x y hx hy
  · intro q hq q' hq' hl hl' hsh hsh' p p' x y hx hy hxy
    have ho := h.old_of_leaf hl
    have ho' := h.old_of_leaf hl'
    rw [hs.program] at hq hq' hl hl'
    rw [h.shared] at hsh hsh'
    rw [h.linked] at hxy
    exact hr.leafWires q hq q' hq' hl hl' hsh hsh' p p' _ _ (h.occ' q ho p x hx) (h.occ' q' ho' p' y hy) hxy

/-- **A renaming of the letters keeps the invariant of the expansion.** -/
theorem plusInv_of_runIso (hr : PlusInv Cat K r) : PlusInv Cat K r' :=
  ⟨plusRunInvW_of_runIso h hr.runs, (covered_of_same h.same).mpr hr.covered,
    formsRun_of_eq h.same.program h.same.exprs h.same.faces h.same.content h.same.forms h.shared hr.forms⟩

end Iso

/-! ## Renamings that exchange two sets of letters -/

/-- **The exchange of the letters `x` with `m x`**: `m` takes the letters of one set (`inA`) to those of another
(`inB`) and `m'` back; every other letter stays. -/
def exchangeW (inA inB : WPos → Prop) [DecidablePred inA] [DecidablePred inB] (m m' : WPos → WPos) (x : WPos) :
    WPos :=
  if inA x then m x else if inB x then m' x else x

theorem exchangeW_inv {inA inB : WPos → Prop} [DecidablePred inA] [DecidablePred inB] {m m' : WPos → WPos}
    (hAB : ∀ x, inA x → ¬ inB x) (hm : ∀ x, inA x → inB (m x)) (hm' : ∀ x, inB x → inA (m' x))
    (h₁ : ∀ x, inA x → m' (m x) = x) (h₂ : ∀ x, inB x → m (m' x) = x) (x : WPos) :
    exchangeW inA inB m m' (exchangeW inA inB m m' x) = x := by
  by_cases ha : inA x
  · have hb := hm x ha
    have ha' : ¬ inA (m x) := fun h => hAB _ h hb
    simp only [exchangeW, ha, ite_true, ha', ite_false, hb, h₁ x ha]
  · by_cases hb : inB x
    · have ha' := hm' x hb
      simp only [exchangeW, ha, ite_false, hb, ite_true, ha', h₂ x hb]
    · simp only [exchangeW, ha, hb, ite_false]

end SymPlGH.Paper.Section14Record
