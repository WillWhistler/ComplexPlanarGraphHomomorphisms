module

public import SymPlGH.Paper.Section14PlusDiscNodeTyping

/-!
# The cups placed in a front go at allowed places (Section 14.10, Lemma 14.43 and Lemma 14.47)

At a node `.placeCup p a n` of a well-typed record whose items carry no colour letter, the disc of the child `a` in the
family with the seams is valid, a cup can be placed in its front at the position of the gap `n` of the items of its
target, that position lies in the front, and the blocks of the string of `p` carry no colour letter
(`Record.placeCup_allowed`). The disc with the seams has the seams inserted into the disc of the child
(`Record.partsAt'_rel`), which is right for the items of the child (`parts_ok`); the seams change neither the front nor
the places where a cup can be placed, and the blocks spell the string of `p`, whose letters are those of an item of the
target of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {r : Record} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}

/-- **The cups placed in a front go at allowed places**: at a node `.placeCup p a n`, the disc of the child `a` in the
family with the seams is valid, a cup can be placed at the position of the gap `n` of the items of its target, which lies
in its front, and the blocks of the string of `p` carry no colour letter. -/
theorem Record.placeCup_allowed (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hS : SeamWiresExist Cat r.program cands) :
    ∀ (i p a n : ℕ), r.exprs[i]? = some (.placeCup p a n) →
      ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat leg cands K r a).disc = some da →
      da.Valid (plusKinds Cat r.program) ∧
        da.Placeable (plusKinds Cat r.program) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (plusKinds Cat r.program) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X,
          ¬ (plusKinds Cat r.program).colour w := by
  intro i p a n he c da hc hda
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hei : r.exprs[i] = .placeCup p a n := (List.getElem?_eq_some_iff.mp he).2
  obtain ⟨src', tgt', hLi', -, -, hin⟩ := HD.typed i hi
  have hL := exprLegs_eq K r i hi
  rw [hLi', hei] at hL
  replace hL := hL.symm
  unfold ENode.legs at hL
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
  obtain ⟨x, hx, c', hc', hxc⟩ := hL
  obtain ⟨ha, hxa⟩ := envSome' hx
  rw [hxa, Option.bind_some] at hc
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨-, rfl⟩ := Prod.mk.inj hxc
  obtain ⟨hsplit, -⟩ := splitItems_spec r.program n x.2 c hc
  have oka := parts_ok HD hnc a (by omega) _ _ hxa
  have hR := (Record.partsAt'_rel Cat leg cands K r hS a).1
  rw [hda] at hR
  rcases orel_elim hR with ⟨h1, -⟩ | ⟨d', da₀, h1, h0, hr⟩
  · cases h1
  cases h1
  obtain ⟨v₀, -, f₀, pl₀⟩ := oka.1 da₀ h0
  refine ⟨SeamRel.valid hr v₀, (SeamRel.placeable_iff hr _).mpr (pl₀ c.1 c.2 hsplit), ?_, ?_⟩
  · rw [SeamRel.front hr, f₀, hsplit, discLetters_append, List.length_append]; omega
  · intro X hX w hw
    have hp : p < r.program.length := by
      simpa [Item.InProgram] using hin (.node p false) (by simp)
    have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
        discLetters Cat r.program l = Cat.flatW (itemsWord r.program l) :=
      pws_ports HD.pieces HD.laws.dims.wl
    have e1 : discLetters Cat r.program [Item.node p false] = Cat.flatW (r.program.word p) := by
      rw [hLe _ (by simp [Item.InProgram, hp])]; simp [itemsWord, Item.word]
    have hwf : w ∈ Cat.flatW (r.program.word p) := by
      rw [← cupBlocks_flatten Cat r.program HD.laws.dims.wl HD.back hp (Record.gapPlan Cat K r)]
      exact List.mem_flatten.mpr ⟨X, hX, hw⟩
    refine hnc i _ _ hLi' w ?_
    rw [← e1] at hwf
    simp only [discLetters_append, List.mem_append]
    right; left; right
    have : discLetters Cat r.program [Item.node p false, Item.node p true] =
        discLetters Cat r.program [Item.node p false] ++ discLetters Cat r.program [Item.node p true] := by
      rw [← discLetters_append]; rfl
    rw [this]; exact List.mem_append_left _ hwf

end SymPlGH.Paper.Section14Record
