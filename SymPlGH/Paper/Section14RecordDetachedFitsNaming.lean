module

public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# Closed trees that fit their strings (Lemma 14.22)

A closed tree of a record fits its strings (`ctreeFits`) whatever the names of its legs
(`ctreeFits_toCTree_naming`): the names enter only through their number. A fitting tree has the listed readouts of
its side (`ctreeFits_decsIn`), is read on the wires as a good tree (`detachedG_good_of_fits`), and fits on every
program that extends the program below its nodes (`ctreeFits_toCTree_append`). A well-formed closed tree with the
listed readouts of its side and no leaf fits under every naming (`ctreeFits_of_ok`). The absorbed crossings of a split
readout leaf on a program that refers backwards are at most the address of its node (`readoutShape_depth_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit

/-- **The absorbed crossings of a split readout leaf are at most the address of its node**, on a program that refers
backwards. -/
theorem readoutShape_depth_le {ws : WordProgram} (hB : Backward ws) :
    ∀ (d p : ℕ), p < ws.length → ReadoutShape ws d p → d ≤ p
  | 0, _, _, _ => Nat.zero_le _
  | d + 1, p, hp, ⟨x, z, hs, _, hz, _, hr⟩ => by
    have ih := readoutShape_depth_le hB d z hz hr
    have hzp : z < p := by
      unfold readoutSplit at hs
      have hg : ws.getD p .empty = ws[p] := by simp [List.getD_eq_getElem?_getD, hp]
      have hBp := hB p hp
      rw [hg] at hs
      revert hBp hs
      cases ws[p] with
      | cat l y =>
        intro hs hBp
        simp only at hBp hs
        have hl : l < ws.length := by omega
        have hgl : ws.getD l .empty = ws[l] := by simp [List.getD_eq_getElem?_getD, hl]
        have hBl := hB l hl
        rw [hgl] at hs
        revert hBl hs
        cases ws[l] with
        | cat a b =>
          intro hs hBl
          simp only [Option.some.injEq, Prod.mk.injEq] at hs hBl
          omega
        | _ => intro hs _; simp at hs
      | _ => intro hs _; simp at hs
    omega

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

variable (B : KitBlocks X) (s : Bool)

/-- The tree of a readout leaf fits its strings whatever the names of its legs. -/
theorem ctreeFits_readoutC_naming (nm nm' : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ),
      ctreeFits B s (readoutC nm key k Xs start len) ↔ ctreeFits B s (readoutC nm' key k Xs start len)
  | [], start, len => by simp only [readoutC, ctreeFits, length_names]
  | X :: Xs, start, len => by
    simp only [readoutC, ctreeFits, length_names, ctreeFits_readoutC_naming nm nm' key k Xs]

mutual
/-- **A closed tree of a record fits its strings whatever the names of its legs.** -/
theorem ctreeFits_toCTree_naming (ws : WordProgram) (nm nm' : Naming) :
    ∀ t : RTree, ctreeFits B s (t.toCTree ws nm) ↔ ctreeFits B s (t.toCTree ws nm')
  | .equality cs => by
    simp only [RTree.toCTree, ctreeFits]
    exact cforestFits_toCForest_naming ws nm nm' cs
  | .crossing _ _ _ c => by
    simp only [RTree.toCTree, ctreeFits, length_names, ctreeFits_toCTree_naming ws nm nm' c]
  | .readout _ _ _ _ => by
    simp only [RTree.toCTree]
    exact ctreeFits_readoutC_naming B s nm nm' _ _ _ _ _
  | .corner _ => by simp only [RTree.toCTree, ctreeFits]

/-- A closed forest of a record fits its strings whatever the names of its legs. -/
theorem cforestFits_toCForest_naming (ws : WordProgram) (nm nm' : Naming) :
    ∀ cs : RForest, cforestFits B s (cs.toCForest ws nm) ↔ cforestFits B s (cs.toCForest ws nm')
  | .nil => by simp only [RForest.toCForest, cforestFits]
  | .cons t rest => by
    simp only [RForest.toCForest, cforestFits, ctreeFits_toCTree_naming ws nm nm' t,
      cforestFits_toCForest_naming ws nm nm' rest]
end

mutual
/-- **A fitting tree has the listed readouts of its side.** -/
theorem ctreeFits_decsIn : ∀ t : CTree, ctreeFits B s t → t.DecsIn (B.decs s)
  | .copy cs, h => cforestFits_decsIn cs h
  | .strip _ _ _ c, ⟨_, _, hc⟩ => ctreeFits_decsIn c hc
  | .decoder _ _, ⟨_, hd⟩ => hd
  | .leaf _, h => h.elim

/-- A fitting forest has the listed readouts of its side. -/
theorem cforestFits_decsIn : ∀ cs : CForest, cforestFits B s cs → cs.DecsIn (B.decs s)
  | .nil, _ => trivial
  | .cons t rest, ⟨ht, hr⟩ => ⟨ctreeFits_decsIn t ht, cforestFits_decsIn rest hr⟩
end

/-- **A well-formed closed tree with the listed readouts of its side and no leaf fits its strings under the fixed
naming**, from any naming of its legs. -/
theorem ctreeFits_of_ok (letters : List ℕ) (t : RTree) (ws : WordProgram) (nm : Naming)
    (hw : (t.toCTree ws nm).WF (Ks B s) letters) (hd : (t.toCTree ws nm).DecsIn (B.decs s))
    (hl : (t.toCTree ws nm).leaves = []) : ctreeFits B s (t.toCTree ws nm0) :=
  (ctreeFits_toCTree_naming B s ws nm nm0 t).mp (ctreeFits_of B s letters _ hw hd hl)

/-- **A fitting tree stays fitting on a program with nodes appended**, when its nodes lie below the program and the
program refers backwards. -/
theorem ctreeFits_toCTree_append (t : RTree) (ws more : WordProgram) (hB : Backward ws)
    (hb : t.NodesBelow ws.length) (h : ctreeFits B s (t.toCTree ws nm0)) :
    ctreeFits B s (t.toCTree (ws ++ more) nm0) := by
  rw [RTree.toCTree_append ws more hB nm0 nm0 t hb fun _ _ _ _ => rfl]
  exact h

/-- **A fitting closed tree is read on the wires as a good tree.** -/
theorem detachedG_good_of_fits (t : RTree) (ws : WordProgram) (h : ctreeFits (routeBlocks X) s (t.toCTree ws nm0)) :
    (detachedG X s t ws).Good (routeTable X (routeTyping X)) s :=
  ctreeG_good (routeBlocks X) s _ h

end Route

end SymPlGH.Paper.Section14Record
