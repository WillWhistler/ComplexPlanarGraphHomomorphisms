module

public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Problem.CrossMatchedComponents
public import SymPlGH.Problem.SupportBlockAllReduction
public import SymPlGH.Problem.Field.FieldRelabelFiniteQuery
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport

/-!
# Extraction of one matched sheet block

Corollary 4.6 and Theorem 25.5, sorted mode, with Section 18: the masked block
`B ⊙ [u = s + b]` of a zero-free edge is a direct sum of the blocks of
matched words. The support component through a row of word zero consists of
the rows of word zero and the columns of word `b`, and its restriction is
the symmetric block of `B` on those rows and columns. Component extraction
(`supportBlockAllFiniteQuery`) and a relabelling of colours give an exact
finite query from that block to the masked block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.RootedRestriction
open scoped Classical

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- Corollary 4.6, Theorem 25.5 and Section 18, sorted mode: the block of `B` on the rows of
word zero and the columns of word `b` has an exact finite query to the
masked block `B ⊙ [u = s + b]`. -/
theorem nonempty_matchedBlockQuery (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation A) (x0 : Fin l) (zeroFree : ∀ i j, B i j ≠ 0) (b : G.Axis → Bool)
    (dist : Fin l → Fin r → ℕ)
    (hdist : ∀ x y, dist x y = 0 ↔ G.rightWord y = fun j => xor (G.leftWord x j) (b j))
    (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K)
    (read : ∀ i j, E.intoQbar (block i j) = if dist i j = 0 then F.intoQbar (B i j) else 0)
    {m n : ℕ} (rows : Fin m ≃ {x // G.leftWord x = fun _ => false})
    (cols : Fin n ≃ {y // G.rightWord y = b}) :
    Nonempty (PublicFiniteQuery
      (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation
      (unmarkedPresentation E block).symmetricBlockPresentation) := by
  let P := unmarkedPresentation E block
  let target := P.symmetricBlockPresentation
  let left : Fin l → G.Axis → Bool := G.leftWord
  let right : Fin r → G.Axis → Bool := fun y j => xor (G.rightWord y j) (b j)
  let site : G.Axis → Bool := fun _ => false
  have matched (x : Fin l) (y : Fin r) :
      (G.rightWord y = fun j => xor (G.leftWord x j) (b j)) ↔ left x = right y := by
    constructor
    · intro h
      funext j
      simp only [left, right, h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · intro h
      funext j
      have := congrFun h j
      simp only [left, right] at this
      rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have support (x : Fin l) (y : Fin r) : P.block x y ≠ 0 ↔ left x = right y := by
    change block x y ≠ 0 ↔ _
    rw [← map_ne_zero E.intoQbar, read, ← matched, ← hdist]
    by_cases h : dist x y = 0
    · simp only [h, ite_true, iff_true]
      exact (map_ne_zero F.intoQbar).mpr (zeroFree x y)
    · simp [h]
  obtain ⟨a0, -, ha0⟩ := G.left_onto (G.leftCore x0) site
  obtain ⟨b0, -, hb0⟩ := G.right_onto (G.leftCore x0) b
  have atRight : right b0 = site := by
    funext j
    simp only [right, site, hb0, Bool.xor_self]
  obtain ⟨c, hc⟩ := exists_crossSiteComponent P left right support site a0 b0 ha0 atRight
  let S := supportBlockFinset target c
  have members (v : Fin (l + r)) : v ∈ S ↔ jointCrossSite left right v = site :=
    (mem_supportBlockFinset target c v).trans (hc v)
  let child := target.restrictToFinset S
  have q1 := (supportBlockAllFiniteQuery target c).recodeValues (ghPublicAnswerReader E)
    (ghFieldAnswerToPublic E) (ghPublicAnswerReader_run E) (ghFieldAnswerToPublic_run E)
  have rightIff (y : Fin r) : G.rightWord y = b ↔ right y = site := by
    constructor
    · intro h
      funext j
      simp only [right, site, h, Bool.xor_self]
    · intro h
      funext j
      have := congrFun h j
      simp only [right, site] at this
      revert this
      cases G.rightWord y j <;> cases b j <;> simp
  let fibres := jointCrossSiteFibreEquiv left right site S members
  let sides : Fin m ⊕ Fin n ≃ {i // left i = site} ⊕ {j // right j = site} :=
    (rows.trans (Equiv.subtypeEquivRight fun x => Iff.rfl)).sumCongr
      (cols.trans (Equiv.subtypeEquivRight rightIff))
  let rename := finSumFinEquiv.symm.trans (sides.trans (fibres.trans (subsetIndexEquiv S).symm))
  let physical (v : Fin m ⊕ Fin n) : Fin (l + r) :=
    finSumFinEquiv (v.map (fun i => (rows i).val) (fun j => (cols j).val))
  have colour (v : Fin m ⊕ Fin n) :
      subsetColourEmbedding S (rename (finSumFinEquiv v)) = physical v := by
    change (subsetIndexEquiv S ((subsetIndexEquiv S).symm
      (fibres (sides (finSumFinEquiv.symm (finSumFinEquiv v)))))).val = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    change (jointCrossSiteFibreEquiv left right site S members (sides v)).val = _
    rw [jointCrossSiteFibreEquiv_val]
    cases v <;> rfl
  let B0 : Fin m → Fin n → F.K := fun i j => B (rows i).val (cols j).val
  have cross (i : Fin m) (j : Fin n) :
      F.intoQbar (B0 i j) = E.intoQbar (block (rows i).val (cols j).val) := by
    rw [read]
    have zero : dist (rows i).val (cols j).val = 0 := by
      rw [hdist, (cols j).property, (rows i).property]
      funext k
      simp
    simp only [zero, ↓reduceIte]
    rfl
  let Q := (unmarkedPresentation F B0).symmetricBlockPresentation
  have table (i j : Fin (m + n)) :
      Q.field.intoQbar (Q.interaction.table i j) =
        child.field.intoQbar (child.interaction.table (rename i) (rename j)) := by
    obtain ⟨u, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective i
    obtain ⟨v, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective j
    change _ = E.intoQbar ((target.restrictToFinset S).interaction.table _ _)
    rw [Presentation.restrictToFinset_table, colour, colour]
    change F.intoQbar (symmetricBlock B0 (finSumFinEquiv u) (finSumFinEquiv v)) =
      E.intoQbar (symmetricBlock block (physical u) (physical v))
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [physical, Sum.map_inl, Sum.map_inr, symmetricBlock, Equiv.symm_apply_apply,
        map_zero]
    · exact cross i j'
    · exact cross i' j
  obtain ⟨relabel⟩ := Presentation.nonempty_fieldRelabelFiniteQuery Q child rename table
  exact ⟨q1.comp relabel⟩

end SymPlGH.Structure
