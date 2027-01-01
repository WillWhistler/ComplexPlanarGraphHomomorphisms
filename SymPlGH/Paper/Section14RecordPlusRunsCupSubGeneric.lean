module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivData

/-!
# A chain of placed cups gives a subdivision by cups and a crossing (Lemma 14.8)

Let `r'` be a record over a program that extends the program of `r`, with expressions extending those of `r` by nodes
without local tensors, and let `σ` rename the plus program of `r` into that of `r'`. Suppose that every face away from
`fa` expands as before, renamed, and that the face `fa` expands to the chain of cups on the pieces `pn` placed at the
cut `s` of its content, renamed (`Cat.chainE`, `Cat.cupDatas`). Suppose further that the slots of the faces are those
of a subdivision: the faces away from `fa` and `fW` read as before, the moved letters `u, …, u + L - 1` of `fW` are
replaced by the far side of a new crossing `K₀`, and `fa` reads the moved slots and the near side of `K₀` at the cut
`A`; and that the crossings of `r'` are those of `r` with `K₀` by the node `Y`, which has `L` letters, the readouts
staying. Then `r'` is a subdivision of `r` by cups and a crossing (`Record.cupSub_of_chain`), the letters of the content
of `fa` tracing by `Cat.traceR` to the old letters and to the first letters of the cups (`Cat.cupFwdR`).

When the two records share their program and expressions, the renaming is the identity
(`Record.cupSub_of_chain_same`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A chain of placed cups at a cut of the content of `fa`, with the moved letters of `fW` replaced by the far side of
a new crossing `K₀` by the node `Y`, is a subdivision by cups and a crossing.** -/
theorem Record.cupSub_of_chain {r r' : Record} {σ : ℕ → ℕ}
    (hR : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) σ)
    (hK : K.DetachedLocal) (hB : Backward r.program) (hE : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    {more : WordProgram} {es : List ENode} (hp : r'.program = r.program ++ more) (he : r'.exprs = r.exprs ++ es)
    (hes : ∀ e ∈ es, e.NoLegs) (hlen : r'.faces.length = r.faces.length)
    {fa fW u L K₀ Y A : ℕ} (hfa : fa < r.faces.length) (hfW : fW < r.faces.length)
    (hold : ∀ f < r.faces.length, f ≠ fa → Record.tagF Cat K r' f = renameP σ (Record.tagF Cat K r f))
    (s : List Item × List Item) (pn : List ℕ)
    (htagA : Record.tagF Cat K r' fa = Cat.chainE r'.program (renameP σ (Record.tagF Cat K r fa))
      (Cat.cupDatas r'.program s pn pn.length))
    (hX : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      Cat.pLen r'.program (Cat.ports r'.program (s.1 ++ s.2)))
    (hAs : Cat.pLen r'.program (Cat.ports r'.program s.1) = A)
    (hLs : Cat.pLen r'.program (Cat.ports r'.program (fwdItems pn)) = L)
    (htgtLen : ∀ f < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length)
    (hsO : ∀ f < r.faces.length, f ≠ fa → f ≠ fW → Record.readingSlots Cat r' f = Record.readingSlots Cat r f)
    (hsW : fW ≠ fa → Record.readingSlots Cat r' fW = replL u (farSlots K₀ L) (Record.readingSlots Cat r fW))
    (hsA : Record.readingSlots Cat r' fa = insL A (((Record.readingSlots Cat r fW).drop u).take L ++ nearSlots K₀ L)
      (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa))
    (huL : u + L ≤ (Record.readingSlots Cat r fW).length)
    (hAle : A ≤ (Record.readingSlots Cat r fa).length)
    (hapart : fa = fW → A ≤ u ∨ u + L ≤ A)
    (hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ = K₀ ∧ p = Y) ∨ (κ, p) ∈ Record.crossingItems r)
    (hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ ≠ K₀ ∧ p < r.program.length)
    (hreads : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems r' ↔ (κ, p, e) ∈ Record.readoutItems r)
    (hreadRel : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems r → κ ≠ K₀ ∧ p < r.program.length)
    (hlenY : Record.itemLen Cat r' Y = L)
    (hfreshS : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀) :
    Record.CupSub Cat K r r' fa fW u L K₀ Y A
      (Cat.traceR r'.program (Cat.plusProgram r'.program) (renameP σ (Record.tagF Cat K r fa))
        (Cat.cupDatas r'.program s pn pn.length).reverse)
      (Cat.cupFwdR r'.program (Cat.plusProgram r'.program) (renameP σ (Record.tagF Cat K r fa))
        (Cat.cupDatas r'.program s pn pn.length).reverse) := by
  obtain ⟨-, hstarts, haux⟩ := markers_noLegs (Cat := Cat) (K := K) hK hB hE hp he hes
  have hX' : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      Cat.pLen r'.program (Cat.ports r'.program (s.1 ++ s.2)) := hX
  exact {
    len := hlen
    hfa := hfa
    hfW := hfW
    letterO := fun f hf hne y => by rw [hold f hf hne]; exact runLetter_progRename hR _ y
    joinsO := fun f hf hne a b φ => by rw [hold f hf hne]; exact runJoins_progRename hR _ 0 a b φ
    tgtO := fun f hf hne => by rw [hold f hf hne]; exact runTgt_progRename hR _ 0
    letterA := fun y hy => by
      rw [htagA] at hy
      exact PlusCatalogue.chainR_letter hR _ s _ hX' y hy
    joinsA := fun a b φ h => by
      rw [htagA] at h
      exact PlusCatalogue.chainR_joins hR _ s _ a b φ h
    linkA := fun y => by rw [htagA]; exact PlusCatalogue.chainR_linked _ _ y
    oldJoinA := fun a b φ h => by rw [htagA]; exact PlusCatalogue.chainR_oldJoin hR _ s _ a b φ h
    tgtA := by rw [htagA, ← hAs]; exact PlusCatalogue.chainR_tgt hR _ s _ hX'
    cfLen := by rw [PlusCatalogue.chainR_cfLen, hLs]
    cfNodup := PlusCatalogue.cupFwdR_nodup _ _
    slotsO := hsO
    slotsW := hsW
    slotsA := hsA
    uL := huL
    tgtLen := htgtLen
    hA := hAle
    apart := hapart
    cross := fun κ p => by
      rw [hcross κ p]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact .inr ⟨rfl, rfl, (hcross _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact .inl h
      · rintro (h | ⟨rfl, rfl, -⟩)
        · exact .inr h
        · exact .inl ⟨rfl, rfl⟩
    memY := fun _ => (hcross _ _).mpr (.inl ⟨rfl, rfl⟩)
    freshC := fun p h => (hcrossRel _ p h).1 rfl
    reads := hreads
    freshR := fun p e h => (hreadRel _ p e h).1 rfl
    lenY := fun _ => hlenY
    itemLenC := fun κ p h => itemLen_extend Cat ⟨more, hp⟩ (hcrossRel κ p h).2
    itemLenR := fun κ p e h => ⟨itemLen_extend Cat ⟨more, hp⟩ (hreadRel κ p e h).2,
      fun d' o => readoutPairs_ext (Cat := Cat) (r := r) hB ⟨more, hp⟩ d' p (hreadRel κ p e h).2 o⟩
    freshS := hfreshS
    markersEq := ⟨fun m => (m.1, m.2.1, renamePort σ m.2.2), fun _ => ⟨rfl, rfl⟩, fun f hf => by
      by_cases hfa' : f = fa
      · subst hfa'
        rw [htagA, PlusCatalogue.markers_chainE, markers_progRename hR]
      · rw [hold f hf hfa', markers_progRename hR]⟩
    markerTr := fun e he => PlusCatalogue.chainR_marker hR _ _ e he
    legsEq := fun f _ e _ => ⟨by rw [hstarts], by rw [haux]⟩
    wordR := fun κ p e h => by rw [hp, WordProgram.word_append _ _ (hreadRel κ p e h).2] }

/-- **A program contains itself under the identity.** -/
theorem progRename_id (A : WordProgram) : ProgRename A A id where
  inj := Function.injective_id
  le := fun _ => le_rfl
  kids := fun _ _ _ => Iff.rfl
  node := fun a => by show A.getD a .empty = _; cases A.getD a .empty <;> rfl

theorem renameP_id {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} : ∀ c : CExpr S, renameP id c = c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [renameP, renameP_id f, renameP_id g]
  | .tensor f g => by simp only [renameP, renameP_id f, renameP_id g]

/-- **Over the same program and expressions, a chain of placed cups at a cut of the content of `fa`, with the moved
letters of `fW` replaced by the far side of a new crossing `K₀` by the node `Y`, is a subdivision by cups and a
crossing.** -/
theorem Record.cupSub_of_chain_same {r r' : Record}
    (hK : K.DetachedLocal) (hB : Backward r.program) (hE : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hp : r'.program = r.program) (he : r'.exprs = r.exprs) (hlen : r'.faces.length = r.faces.length)
    {fa fW u L K₀ Y A : ℕ} (hfa : fa < r.faces.length) (hfW : fW < r.faces.length)
    (hold : ∀ f < r.faces.length, f ≠ fa → Record.tagF Cat K r' f = Record.tagF Cat K r f)
    (s : List Item × List Item) (pn : List ℕ)
    (htagA : Record.tagF Cat K r' fa = Cat.chainE r.program (Record.tagF Cat K r fa)
      (Cat.cupDatas r.program s pn pn.length))
    (hX : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      Cat.pLen r.program (Cat.ports r.program (s.1 ++ s.2)))
    (hAs : Cat.pLen r.program (Cat.ports r.program s.1) = A)
    (hLs : Cat.pLen r.program (Cat.ports r.program (fwdItems pn)) = L)
    (htgtLen : ∀ f < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length)
    (hsO : ∀ f < r.faces.length, f ≠ fa → f ≠ fW → Record.readingSlots Cat r' f = Record.readingSlots Cat r f)
    (hsW : fW ≠ fa → Record.readingSlots Cat r' fW = replL u (farSlots K₀ L) (Record.readingSlots Cat r fW))
    (hsA : Record.readingSlots Cat r' fa = insL A (((Record.readingSlots Cat r fW).drop u).take L ++ nearSlots K₀ L)
      (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa))
    (huL : u + L ≤ (Record.readingSlots Cat r fW).length)
    (hAle : A ≤ (Record.readingSlots Cat r fa).length)
    (hapart : fa = fW → A ≤ u ∨ u + L ≤ A)
    (hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ = K₀ ∧ p = Y) ∨ (κ, p) ∈ Record.crossingItems r)
    (hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ ≠ K₀ ∧ p < r.program.length)
    (hreads : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems r' ↔ (κ, p, e) ∈ Record.readoutItems r)
    (hreadRel : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems r → κ ≠ K₀ ∧ p < r.program.length)
    (hlenY : Record.itemLen Cat r' Y = L)
    (hfreshS : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀) :
    Record.CupSub Cat K r r' fa fW u L K₀ Y A
      (Cat.traceR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
        (Cat.cupDatas r.program s pn pn.length).reverse)
      (Cat.cupFwdR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
        (Cat.cupDatas r.program s pn pn.length).reverse) := by
  have hR : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) id := by
    rw [hp]; exact progRename_id _
  have H := Record.cupSub_of_chain (Cat := Cat) (K := K) hR hK hB hE (more := []) (es := [])
    (by rw [hp, List.append_nil]) (by rw [he, List.append_nil]) (by simp) hlen hfa hfW
    (fun f hf hne => by rw [renameP_id]; exact hold f hf hne) s pn
    (by rw [renameP_id, hp]; exact htagA) (by rw [hp]; exact hX) (by rw [hp]; exact hAs) (by rw [hp]; exact hLs) htgtLen hsO hsW hsA
    huL hAle hapart hcross hcrossRel hreads hreadRel hlenY hfreshS
  rw [renameP_id, hp] at H
  exact H

end SymPlGH.Paper.Section14Record
