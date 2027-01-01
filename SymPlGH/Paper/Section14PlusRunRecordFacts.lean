module

public import SymPlGH.Paper.Section14PlusNoTOnly
public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14PlusSeamWiresExist
public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14CompositeRotationRoute
public import SymPlGH.Paper.Section14RecordPlusRotSides
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The invariants of the closed record of an outcome of the run, for Lemma 14.36

At the closed record `r` of an outcome of the run of Lemma 14.23 at the matrix of the datum, read with the legs of the
discs: its nodes refer to earlier nodes only and the nodes below its root are visited once each (from the invariant of
the run, `Record.BelowSep`, at its one face); it has the hypotheses of the value and no colour legs, the laws of the
rotated forms hold at the kit, the seams have their wires, the words of its program are listed and old, and it is
covered. The two sides of the map of every rotated form are identities of nodes of the program, or maps `β⁻¹` of the
string of a node past a wire (`Record.RotSides`), whose items are one wire and the node in the source and the node and
one wire in the target (`rotSide_shape`); so every side is an identity or has one wire in its source and in its target
(`rotNodeAt_shape`). The keys of its expansion have no repetition. All of it is collected in `runRecordFacts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The inverse map `β⁻¹` of the kit of the route** goes from a letter and the string to the string and a letter. -/
theorem recordTransport_inv_shape (W : Word) (w : ℕ) :
    ∃ x y, (recordTransport X W w true).src = x :: W ∧ (recordTransport X W w true).tgt = W ++ [y] := by
  unfold recordTransport
  by_cases hw : w ∈ bankWires X
  · simp only [hw, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩
  · simp only [hw, ↓reduceIte]
    exact ⟨(w, false), _, rfl, rfl⟩

/-- **A side of the map of a rotated form is an identity or has one wire in its source and in its target**: a side
that is the map `β⁻¹` of the string of a node past a wire has the items `a`, the node in its source and the node, `b`
in its target, and its cuts after all but `k = |word p|` letters of the source and after `k` letters of the target
leave the wire `a` first and the wire `b` last. -/
theorem rotSide_shape (t' : ℕ) {r : Record} {i k t : ℕ} (hs : r.RotSide i k t)
    (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    {l : List Item × List Item} (hl : r.exprLegs (recordKit X t') t = some l) {c c' : List Item × List Item}
    (hc : splitItems r.program ((itemsWord r.program l.1).length - k) l.1 = some c)
    (hc' : splitItems r.program k l.2 = some c') :
    (∃ p, r.exprs.getD t (.cup 0) = .ident p) ∨ ∃ a b, c.1 = [.wire a] ∧ c'.2 = [.wire b] := by
  obtain ⟨-, p, hp, hk, hid | ⟨w, htr⟩⟩ := hs
  · exact Or.inl ⟨p, by rw [List.getD_eq_getElem?_getD, hid]; rfl⟩
  · right
    obtain ⟨ht, he⟩ := List.getElem?_eq_some_iff.mp htr
    rw [exprLegs_eq _ r t ht, he] at hl
    obtain ⟨x, y, hsrc, htgt⟩ := recordTransport_inv_shape X (r.program.word p) w
    have hV : (recordKit X t').transport (r.program.word p) w true = recordTransport X (r.program.word p) w true :=
      rfl
    simp only [ENode.legs, hV, hsrc, htgt, Bool.not_true, Option.some.injEq] at hl
    subst hl hk
    have hL : (r.program.word p).length ≠ 0 := fun h0 => hne p hp (List.length_eq_zero_iff.mp h0)
    simp only [kitItems, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.drop_append_of_le_length le_rfl] at hc hc'
    refine ⟨x, y, ?_, ?_⟩
    · simp [itemsWord, Item.word, splitItems] at hc
      rw [← hc]
    · simp [splitItems, Item.word, hL] at hc'
      rw [← hc']

/-- **Every side of the map of a rotated form is an identity of a node or has one wire in its source and in its
target**, at a record whose maps of rotations read sides of rotations and whose program has no empty word. -/
theorem rotNodeAt_shape (t' : ℕ) {r : Record} (hrs : r.RotSides)
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) :
    ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt (recordKit X t') r i tR tL j k cJ cR cL cLt cRt →
      ((∃ p, r.exprs.getD tR (.cup 0) = .ident p) ∨ ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧
        ((∃ p, r.exprs.getD tL (.cup 0) = .ident p) ∨ ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]) := by
  intro i tR tL j k cJ cR cL cLt cRt hnode
  obtain ⟨hi, lR, lL, lJ, hR, hL, -, -, hcR, hcL, hcLt, hcRt, -⟩ := hnode
  have hi' : r.exprs[i]? = some (.rotMap tR tL j k) := by
    rw [List.getD_eq_getElem?_getD] at hi
    cases h : r.exprs[i]? with
    | none => rw [h] at hi; cases hi
    | some e => rw [h] at hi; exact congrArg some hi
  obtain ⟨sR, sL⟩ := hrs i tR tL j k hi'
  exact ⟨rotSide_shape X t' sR hne hR hcR hcRt, rotSide_shape X t' sL hne hL hcL hcLt⟩

/-- **The invariants of the closed record `r` of an outcome of the run with the root `root`** that Lemma 14.36 reads:
its root, its nodes referring to earlier nodes, the nodes below its root visited once, its one face and the separation
of the nodes below its faces, the sides of its maps of rotated forms, the hypotheses of the value read with the legs
of the discs and no colour legs, the laws of the rotated forms at the kit, the wires of the seams, the listed and old
words of its program, its cover, and the keys of its expansion without repetition. -/
structure RunRecordFacts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (r : Record) (root : ℕ) :
    Prop where
  rootEq : r.rootNode = root
  root_lt : root < r.exprs.length
  backward : r.ExprsBackward
  belowNodup : (r.below (r.exprs.length + 1) r.rootNode).Nodup
  belowSep : r.BelowSep
  faces : r.faces ≠ []
  rotShape : ∀ i tR tL j k cJ cR cL cLt cRt,
    RotNodeAt (recordKit X Cp.tagPeriod) r i tR tL j k cJ cR cL cLt cRt →
      ((∃ p, r.exprs.getD tR (.cup 0) = .ident p) ∨ ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧
        ((∃ p, r.exprs.getD tL (.cup 0) = .ident p) ∨ ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b])
  value : ValueHyps (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
    (routeBlocks X).wl H.concrete.pieces.scalars (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) r
  noColour : NoColourLegs (concreteCat X) (recordKit X Cp.tagPeriod) r
  rotLaws : RotLaws (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
  seams : SeamWiresExist (concreteCat X) r.program (plusSeamCands X)
  wordsListed : (concreteCat X).WordsListed r.program
  oldWords : (concreteCat X).OldWords r.program
  covered : r.Covered (concreteCat X) (recordKit X Cp.tagPeriod)
  textKeys_nodup : (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
    (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r).Nodup

variable {X}

/-- **The closed record of every outcome of the run has the invariants that Lemma 14.36 reads** (`RunRecordFacts`). -/
theorem runRecordFacts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) : RunRecordFacts X H r root := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, hroot, hlt, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hleg : LegsRead (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) :=
    legsRead_stdLegS _ _
  have hH := Record.discHyps_run H (SymPlGH.Paper.Section14Record.detachedReads X) H.concrete.pieces.scalars
    (fun x' => Record.detachedShapes_run H x') x r hmem _ hleg
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; simp
  have hN : (r.below (r.exprs.length + 1) r.rootNode).Nodup := by
    obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil hf
    have h1 := hinv.belowSep.1
    rw [hfs] at h1
    simp only [List.map_cons, List.flatMap_cons] at h1
    have hr : r.rootNode = f.2.2 := by simp [Record.rootNode, hfs]
    rw [hr]
    exact (List.nodup_append.mp h1).1
  exact
    { rootEq := hroot
      root_lt := hroot ▸ hlt
      backward := hinv.exprBackward
      belowNodup := hN
      belowSep := hinv.belowSep
      faces := hf
      rotShape := rotNodeAt_shape X Cp.tagPeriod hH.value.rots hinv.wordsNonempty
      value := hH.value
      noColour := hH.noColour
      rotLaws := route_rotLaws X Cp.tagPeriod
      seams := plusSeamWiresExist X r.program
      wordsListed := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
      oldWords := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
      covered := hplus.covered
      textKeys_nodup := Record.textKeys_nodup (concreteCat X) (recordKit X Cp.tagPeriod) hinv.exprBackward hN }

end Route

end SymPlGH.Paper.Section14Composite
