module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartArc
public import SymPlGH.Paper.Section14PlusDiscFamilyStartSign

/-!
# The reader at the other end of a band from a coupon

The link uses the band, and also the reader if the band ends at its source.
A coupon port occupies at most one position among all bands, including the choice of side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- Either the target of the reader faces the port or the port faces its source. -/
def ReaderBandEnd (ws : WordProgram) (D : CExpr P.R.signature) (x w : ℕ × ℕ) : Prop :=
  x.2 = 1 ∧ (ReaderBand ws D 0 x w ∨ ReaderBand ws D 0 w (x.1, 0))

variable {ws : WordProgram} {D : CExpr P.R.signature} {x x' w : ℕ × ℕ}

/-- The reader and the opposite port are on the same run. A selection with a
variable at target number one has length one, by the numbering of its letters. -/
theorem ReaderBandEnd.linked (h : ReaderBandEnd ws D x w) {i : ℕ} (hv : (x, i) ∈ varLetters D 0 0) :
    RunLinked ws D x w := by
  obtain ⟨hx, hband⟩ := h
  rcases hband with ⟨T, S, hTS, j, ht, hs⟩ | ⟨T, S, hTS, j, ht, hs⟩
  · exact Relation.EqvGen.rel _ _ (runJoins_of_compPairs ws D 0 hTS ht hs)
  have hr : RunJoins ws D 0 x (x.1, 0) false := by
    rcases varLetters_leaf D 0 0 x i hv with ⟨a, hl, -⟩ | ⟨ls, k, hl, hk, he⟩
    · exact runJoins_of_mem_leaf ws D 0 hl ⟨Prod.ext rfl hx, rfl, rfl⟩
    · have hlen : ls.length = 1 := by omega
      exact runJoins_of_mem_leaf ws D 0 hl ⟨0, by omega, Prod.ext rfl (by simpa only [hlen] using hx), rfl, rfl⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨false, hr⟩)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (runJoins_of_compPairs ws D 0 hTS ht hs)))

/-- The tag at the port fixes the leaf number of the reader at the opposite end. -/
private theorem ReaderBandEnd.tag (h : ReaderBandEnd ws D x w) :
    ∃ (i : ℕ) (b : Bool) (j : ℕ) (T S : List (ℕ × ℕ)),
      (0 + i, b, j) ∈ bandTags w (compPairs ws D 0) 0 ∧ (compPairs ws D 0)[i]? = some (T, S) ∧
      ((if b then S else T)[j]?).map Prod.fst = some x.1 := by
  rcases h.2 with ⟨T, S, hTS, j, ht, hs⟩ | ⟨T, S, hTS, j, ht, hs⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hTS
    exact ⟨i, false, j, T, S, mem_bandTags w _ 0 i j false T S hi hs, hi, by simp [ht]⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hTS
    exact ⟨i, true, j, T, S, mem_bandTags w _ 0 i j true T S hi ht, hi, by simp [hs]⟩

/-- A port of an occurrence faces at most one reader. -/
theorem ReaderBandEnd.unique (h : ReaderBandEnd ws D x w) (h' : ReaderBandEnd ws D x' w)
    {k : Fin P.R.signature.coupons} (hw : (w.1, CExpr.occ k) ∈ leavesFrom D 0) : x = x' := by
  have hle : (bandPortList ws D 0).count w ≤ 1 :=
    readerArc_count_le hw (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))
  have hlen : (bandTags w (compPairs ws D 0) 0).length ≤ 1 := by
    rw [length_bandTags]
    simp only [bandPortList, List.count_append] at hle
    omega
  obtain ⟨i, b, j, T, S, hm, hi, hx⟩ := h.tag
  obtain ⟨i', b', j', T', S', hm', hi', hx'⟩ := h'.tag
  have he : (0 + i, b, j) = (0 + i', b', j') := by
    match hl : bandTags w (compPairs ws D 0) 0, hlen with
    | [], _ => rw [hl] at hm; simp at hm
    | [u], _ =>
        rw [hl, List.mem_singleton] at hm hm'
        exact hm.trans hm'.symm
  simp only [Prod.mk.injEq, Nat.zero_add] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hi'))
  exact Prod.ext (Option.some.inj (hx.symm.trans hx')) (h.1.trans h'.1.symm)


end SymPlGH.Paper.Section14Composite
