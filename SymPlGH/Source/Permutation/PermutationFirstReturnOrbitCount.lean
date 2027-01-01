module

public import SymPlGH.Source.FinRotateFirstReturn

/-! Counts of first-return cycles and disjoint additional orbits. -/

@[expose] public section

namespace SymPlGH.Source.Permutation

/-- If every ambient orbit meets a mark, first return preserves orbit count. -/
theorem FirstReturnOnEmbedding.orbitCount_eq_of_cover
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {ambient : Equiv.Perm α} {ret : Equiv.Perm β} {embed : β → α}
    (hreturn : FirstReturnOnEmbedding ambient ret embed)
    (hinj : Function.Injective embed)
    (hcover : ∀ point, ∃ mark, ambient.SameCycle point (embed mark)) :
    orbitCount ambient = orbitCount ret :=
  (orbitCount_eq_of_orbitQuotient_equiv
    (hreturn.orbitQuotientEquivOfCoverage hinj hcover)).symm

/-- First-return cycles and additional distinct ambient cycles form a disjoint
family in the ambient orbit quotient. -/
def FirstReturnOnEmbedding.orbitEmbeddingWithRepresentatives
    {α β γ : Type*} [Finite α] [Finite β]
    {ambient : Equiv.Perm α} {ret : Equiv.Perm β} {embed : β → α}
    (hreturn : FirstReturnOnEmbedding ambient ret embed)
    (hinj : Function.Injective embed) (representative : γ → α)
    (hdistinct : ∀ first second,
      ambient.SameCycle (representative first) (representative second) → first = second)
    (hdisjoint : ∀ mark index, ¬ ambient.SameCycle (embed mark) (representative index)) :
    OrbitQuotient ret ⊕ γ ↪ OrbitQuotient ambient := by
  let sameCycle := hreturn.sameCycle_iff ambient ret embed hinj
  let marked : OrbitQuotient ret → OrbitQuotient ambient :=
    Quotient.map embed (by
      intro left right h
      exact (sameCycle left right).mpr h)
  let named : γ → OrbitQuotient ambient := fun index => ⟦representative index⟧
  refine ⟨Sum.elim marked named, Function.Injective.sumElim ?_ ?_ ?_⟩
  · intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro left right heq
    exact Quotient.sound ((sameCycle left right).mp (Quotient.exact heq))
  · intro first second heq
    exact hdistinct first second (Quotient.exact heq)
  · intro orbit index
    refine Quotient.inductionOn orbit ?_
    intro mark heq
    exact hdisjoint mark index (Quotient.exact heq)

/-- If the marks and the named cycles cover every ambient cycle, the bound
counts the full orbit quotient. -/
theorem FirstReturnOnEmbedding.orbitCount_eq_add_of_cover
    {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ] [DecidableEq α] [DecidableEq β]
    {ambient : Equiv.Perm α} {ret : Equiv.Perm β} {embed : β → α}
    (hreturn : FirstReturnOnEmbedding ambient ret embed)
    (hinj : Function.Injective embed) (representative : γ → α)
    (hdistinct : ∀ first second,
      ambient.SameCycle (representative first) (representative second) → first = second)
    (hdisjoint : ∀ mark index, ¬ ambient.SameCycle (embed mark) (representative index))
    (hcover : ∀ point, (∃ mark, ambient.SameCycle point (embed mark)) ∨
      (∃ index, ambient.SameCycle point (representative index))) :
    orbitCount ambient = orbitCount ret + Nat.card γ := by
  rw [← card_orbitQuotient ret, ← card_orbitQuotient ambient, ← Nat.card_sum]
  let e := hreturn.orbitEmbeddingWithRepresentatives hinj representative hdistinct hdisjoint
  refine (Nat.card_congr (Equiv.ofBijective e ⟨e.injective, ?_⟩)).symm
  intro orbit
  refine Quotient.inductionOn orbit ?_
  intro point
  rcases hcover point with ⟨mark, hmark⟩ | ⟨index, hindex⟩
  · exact ⟨Sum.inl ⟦mark⟧, Quotient.sound hmark.symm⟩
  · exact ⟨Sum.inr index, Quotient.sound hindex.symm⟩

end SymPlGH.Source.Permutation
