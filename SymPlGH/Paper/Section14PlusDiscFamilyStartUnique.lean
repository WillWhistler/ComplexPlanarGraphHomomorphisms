module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartBalance
public import SymPlGH.Paper.Section14PlusDiscFamilyStartGraph
public import SymPlGH.Paper.Section14PlusDiscFamilyStartBand
public import SymPlGH.Paper.Section14PlusDiscFamilyStartPort

/-! A closed flattened disc has at most one start on a run. A reader sits at
a positive coupon port. A second distinct positive port would give a third
end of the same run, since the signed sum of the ports on a run is zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record} {D : CExpr P.R.signature}

theorem DiscOccPort.sign_unique {x : ℕ × ℕ} {s t : ℤ} (hs : DiscOccPort Cat D x s)
    (ht : DiscOccPort Cat D x t) : s = t := by
  obtain ⟨k, hk, h⟩ := hs
  obtain ⟨l, hl, h'⟩ := ht
  have he := leaf_unique_of hk hl rfl
  cases he
  rcases h with ⟨a, ha, hs⟩ | ⟨i, a, hi, ha, hs⟩ <;>
      rcases h' with ⟨b, hb, ht⟩ | ⟨j, b, hj, hb, ht⟩
  · rw [ha] at hb
    cases hb
    omega
  · have := (List.getElem?_eq_some_iff.mp ha).1
    omega
  · have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  · obtain rfl : i = j := by omega
    rw [ha] at hb
    cases hb
    exact hs.symm.trans ht

/-- The positive port is unique even in the larger graph obtained by following
every crossing continuation and the legs of all selections. -/
theorem disc_positive_unique (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    (hc : ColTables Cat r.program D) (ht : CExpr.Typed P.X (Cat.plusProgram r.program) D [] [])
    {x y : ℕ × ℕ} (hx : DiscOccPort Cat D x 1) (hy : DiscOccPort Cat D y 1)
    (hxy : RunLinked (Cat.plusProgram r.program) D x y) : x = y := by
  obtain ⟨z, hxz, hz⟩ := disc_opp_port hinj hl hc ht hx
  have hn : x ≠ z := by rintro rfl; have := hx.sign_unique hz; omega
  have hn' : y ≠ z := by rintro rfl; have := hy.sign_unique hz; omega
  obtain ⟨_, h₁, -⟩ := hx
  obtain ⟨_, h₂, -⟩ := hy
  obtain ⟨_, h₃, -⟩ := hz
  exact Classical.byContradiction fun ne => disc_three_ends_false hc h₁ h₂ h₃ hxy hxz ne hn hn'

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program

variable (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program) (hc : ColTables Cat r.program D)
  (hp : DiscPositive Cat r.program D) (ht : CExpr.Typed P.X 𝐖 D [] [])
  (hnc : ∀ (o : ℕ) a, ((o, CExpr.read (P.X.letterOf a)) ∈ leavesFrom D 0 ∨
    (o, CExpr.select [P.X.letterOf a]) ∈ leavesFrom D 0) → a ∈ Cat.letters → Cat.isColour a = false)

include hinj hl hc hp ht hnc in
/-- Two variables that reach the same letter by chains have the same start. -/
theorem disc_start_unique {x x' z : ℕ × ℕ} {i j : ℕ} {s s' : List (FlowStep × Bool)}
    (hx : (x, i) ∈ varLetters D 0 0) (hx' : (x', j) ∈ varLetters D 0 0)
    (hs : LetterChainOK 𝐖 (plusPasses 𝐖) D x s z) (hs' : LetterChainOK 𝐖 (plusPasses 𝐖) D x' s' z) :
    x = x' := by
  obtain ⟨he, u, hu, hbu⟩ := disc_var_port hinj hp ht hnc hx
  obtain ⟨he', v, hv, hbv⟩ := disc_var_port hinj hp ht hnc hx'
  have bu : ReaderBandEnd 𝐖 D x u := ⟨he, hbu⟩
  have bv : ReaderBandEnd 𝐖 D x' v := ⟨he', hbv⟩
  have hr : RunLinked 𝐖 D u v :=
    .trans _ x _ (.symm _ _ (bu.linked hx)) (.trans _ z _ (disc_runLinked_of_chain hs)
      (.trans _ x' _ (.symm _ _ (disc_runLinked_of_chain hs')) (bv.linked hx')))
  obtain rfl := disc_positive_unique hinj hl hc ht hu hv hr
  obtain ⟨_, hw, -⟩ := hu
  exact bu.unique bv hw

end SymPlGH.Paper.Section14Composite
