module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-! Charging the maps of application nodes in the leg table (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)




/-- A cost with a uniform local allowance. -/
def DiscNodeCost (es : List ENode) (μ : ℕ → ℕ) (B : ℕ) : Prop :=
  ∀ i e, es[i]? = some e → μ i ≤ B + (e.refs.map μ).sum

/-- Each applied map has cost at most one local allowance per node. -/
def MapsPaid (es : List ENode) : Prop :=
  ∀ (μ : ℕ → ℕ) (B : ℕ), DiscNodeCost es μ B →
    ∀ m a, ENode.apply m a ∈ es → μ m ≤ es.length * B

/-- A block protects all new applications and may rely on the record it extends. -/
def MapsGrow (r s : Record) : Prop :=
  ∃ xs, s.exprs = r.exprs ++ xs ∧
    ∀ (μ : ℕ → ℕ) (B : ℕ), DiscNodeCost s.exprs μ B →
      ∀ m a, ENode.apply m a ∈ xs → μ m ≤ s.exprs.length * B

theorem DiscNodeCost.left {xs ys : List ENode} {μ : ℕ → ℕ} {B : ℕ}
    (h : DiscNodeCost (xs ++ ys) μ B) : DiscNodeCost xs μ B := by
  intro i e he
  apply h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose, he]

theorem DiscNodeCost.at_new {es xs ys : List ENode} {μ : ℕ → ℕ} {B : ℕ}
    (h : DiscNodeCost es μ B) (he : es = xs ++ ys)
    (j : ℕ) (e : ENode) (hj : ys[j]? = some e) :
    μ (xs.length + j) ≤ B + (e.refs.map μ).sum := by
  apply h
  rw [he, List.getElem?_append_right (by omega)]
  simpa using hj

namespace MapsGrow
variable {r s t : Record}
theorem of_exprs (h : s.exprs = r.exprs) : MapsGrow r s :=
  ⟨[], by simp [h], by simp⟩

theorem refl (r : Record) : MapsGrow r r := of_exprs rfl

theorem trans (h₁ : MapsGrow r s) (h₂ : MapsGrow s t) : MapsGrow r t := by
  obtain ⟨xs,hx,ha⟩ := h₁
  obtain ⟨ys,hy,hb⟩ := h₂
  refine ⟨xs ++ ys, by rw [hy,hx,List.append_assoc], ?_⟩
  intro μ B h m a hm
  rcases List.mem_append.mp hm with h₀|h₀
  · rw [hy] at h ⊢
    exact (ha μ B h.left m a h₀).trans (Nat.mul_le_mul_right _ (by simp))
  · exact hb μ B h m a h₀

theorem back (h₂ : MapsGrow s t) (h₁ : MapsGrow r s) : MapsGrow r t := h₁.trans h₂

theorem congr_left (h : s.exprs = r.exprs) (g : MapsGrow s t) : MapsGrow r t := (of_exprs h).trans g

theorem congr_right (h : t.exprs = s.exprs) (g : MapsGrow r s) : MapsGrow r t :=
  g.trans (of_exprs h)

theorem of_append {xs : List ENode} (he : s.exprs = r.exprs ++ xs)
    (hn : ∀ m a, ENode.apply m a ∉ xs) : MapsGrow r s :=
  ⟨xs,he,fun _ _ _ m a ha => (hn m a ha).elim⟩

theorem paid (h : MapsGrow r s) (hp : MapsPaid r.exprs) : MapsPaid s.exprs := by
  obtain ⟨xs,hx,hnew⟩ := h
  intro μ B h m a ha
  rw [hx] at ha
  rcases List.mem_append.mp ha with ha|ha
  · rw [hx] at h ⊢
    exact (hp μ B h.left m a ha).trans (Nat.mul_le_mul_right _ (by simp))
  · exact hnew μ B h m a ha
end MapsGrow


end SymPlGH.Paper.Section14Record
