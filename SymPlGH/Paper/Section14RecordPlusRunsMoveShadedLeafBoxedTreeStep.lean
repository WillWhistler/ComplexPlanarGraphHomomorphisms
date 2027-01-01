module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedFacts

/-!
# The runs of the shaded doubled leaf: the closed tree of the leaf put into the box (Lemma
14.39(d), Lemma 14.22)

From the record before the box (`Record.slPreBox`) the closed tree `tu₀` of the leaf is made one tree
(`Record.slTreeRec`, a re-rooting that renames nothing) and then put into the box with its cups regrouped along its
contour (`Record.slTreeBoxed`, a tree put into a box). Both steps keep the runs of the diagram
(`Record.slTreeBoxed_links`), given the facts of the record before the box (distinct keys over its trees, its readings
read sides of its crossings and readout leaves of its trees, the expansions of its nodes) and the facts of the box: it
is a tangle whose places are paired as the map of `tu₀` pairs them, its legs read the map of `tu₀`, the markers have
distinct codes, the chains through the box, and no occurrence of a new letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The closed tree of the leaf put into the box keeps the runs of the diagram** (see the head of the file), the nodes
below `n₀` and the letters being old. -/
theorem slTreeBoxed_links {π : TPt → TPt}
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d)
    (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup)
    (hitems : ∀ f, f < (r.slPreBox ops R d).faces.length →
      ∀ it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)),
      (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops R d)) ∨
        (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops R d)))
    (hslot : SlotOK (r.slTreeRec ops R d) (r.slTu₀ d)) (hback : Backward R.program)
    (hEx : Record.ExpOK Cat K (r.slPreBox ops R d))
    (htangle : Tangle (Cat.plusProgram R.program)
      (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCoarse ops scale d N).2.node) 0 π)
    (hsrc : (runSrc (Cat.plusProgram R.program)
      (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCoarse ops scale d N).2.node) 0).length = 0)
    (htgt : (runTgt (Cat.plusProgram R.program)
      (Record.nodeTagged Cat K (r.slPreBox ops R d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat R.program (r.slTu₀ d))
    (hpair : ∀ j, j < mapTreeLen Cat R.program (r.slTu₀ d) →
      (match mapTreePart Cat R.program (r.slTu₀ d) j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x))
    (hla : Cat.LettersApart) (htr : Cat.TransColour)
    {ta : List Item} (hlm : (r.slPreBox ops R d).exprLegs K (r.slCoarse ops scale d N).2.node = some ([], ta))
    (hw : itemsWord R.program ta = mapTreeWord R.program (r.slTu₀ d))
    (codes : PlusRunInvW Cat K (r.slTreeRec ops R d) → ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.slTreeBoxed ops scale R d N)
        (Record.faceContent (r.slTreeBoxed ops scale R d N) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.slTreeBoxed ops scale R d N)
        (Record.faceContent (r.slTreeBoxed ops scale R d N) f')) →
      f < (r.slTreeBoxed ops scale R d N).faces.length → f' < (r.slTreeBoxed ops scale R d N).faces.length →
      e.2.1 = e'.2.1 → f = f' ∧ e = e')
    {n₀ : ℕ} (hn₀ : n₀ ≤ R.program.length)
    (hB : PlusRunInvW Cat K (r.slTreeRec ops R d) →
      Record.TreeBox Cat K (r.slTreeRec ops R d) (r.slTreeBoxed ops scale R d N) (r.slTu₀ d)
        (r.slBoxKf ops R d) π →
      Record.TreeBoxBlocks Cat K (r.slTreeRec ops R d) (r.slTreeBoxed ops scale R d N) (r.slTu₀ d)
        (r.slBoxKf ops R d) n₀)
    (newLetters : ∀ q, n₀ ≤ q → (∃ c o, R.program.getD q .empty = .letter c o) →
      ∀ p x, ¬ Record.WOcc Cat K (r.slTreeBoxed ops scale R d N) q p x) :
    List.IsChain (Record.RunLink Cat K)
      [r.slPreBox ops R d, r.slTreeRec ops R d, r.slTreeBoxed ops scale R d N] := by
  set S := r.slPreBox ops R d with hS
  set S' := r.slTreeRec ops R d with hS'
  have hRI := slTreeRec_rerootItems ops r R d hidx hdarts hE hkeys
  have hpk := slTreeRec_perm ops r R d treeAdd_keys hidx hdarts hE
  have hpc := slTreeRec_perm ops r R d treeAdd_crossT hidx hdarts hE
  have hpr := slTreeRec_perm ops r R d treeAdd_readouts hidx hdarts hE
  have hk' : (S'.trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  -- the tree at its place
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp hidx).1
  have hi : S'.vertexTrees[r.slTuIdx d]? = some (r.slTuRoot d, r.slTu₀ d) := by
    show ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d)[r.slTuIdx d]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_self hlt]
  -- the same crossings and readout leaves
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems S' ↔ (κ, p) ∈ Record.crossingItems S := by
    intro κ p
    unfold Record.crossingItems
    rw [flatMap_crossingsKN_T, flatMap_crossingsKN_T]
    exact (hpc.map _).mem_iff
  have hrd : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems S' ↔ (κ, p, d') ∈ Record.readoutItems S := by
    intro κ p d'
    exact hpr.mem_iff
  have hfaces : S'.faces = S.faces := rfl
  have hB0 : ∀ κ ∈ S.trees.flatMap RTree.keys, κ < S.sbKeyBound := fun κ hκ =>
    lt_foldr_max_succ _ κ (List.mem_append_left _ hκ)
  have hkf : ∀ j, S.sbKeyBound ≤ r.slBoxKf ops R d j := fun j => by
    simp only [slBoxKf, slFreshKey, ← hS]; omega
  refine .cons_cons (Record.RunLink.reroot hRI) (.cons_cons ?_ (.singleton _))
  refine treeBoxed_runLink (Cat := Cat) (K := K) hi hk' hslot hback
    (fun f hf it hit hκ => treeBoxed_read hi hk' (fun f hf it hit => by
        rcases hitems f hf it hit with ⟨b, hb, p, hp⟩ | ⟨hb, p, d', hp⟩
        · exact .inl ⟨b, hb, p, (hcr _ _).mpr hp⟩
        · exact .inr ⟨hb, p, d', (hrd _ _ _).mpr hp⟩) f hf it hit hκ)
    (fun j j' _ _ h => by unfold slBoxKf at h; omega)
    (fun j _ hj => by
      have := hB0 _ (hpk.mem_iff.mp hj)
      have := hkf j; omega)
    (fun j _ f hf it hit he => by
      have h1 : it.key < S.sbKeyBound :=
        lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, mem_allItems_of_faceReading hit, rfl⟩))
      have := hkf j; omega)
    htangle hsrc htgt hpair hla htr ⟨hEx.listed, hEx.old, hEx.typed, hEx.cov⟩ hlm hw (fun p => treeBoxed_itemNodes hi hk' p) codes hn₀ hB newLetters

end Record

end SymPlGH.Paper.Section14Record
