module

public import SymPlGH.Problem.Odd.OddSpectrumChartReordering
public import SymPlGH.Problem.PermutingFinitePGroups
public import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# The group of translations on the three spectrum charts

Support closure makes the three chart subgroups permute in pairs.
Their join acts transitively and has p-power order. Its center
therefore supplies a nonzero stabilizing translation of the spectrum.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped Pointwise

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ A}

/-- The homomorphism from the chart group to the permutations of the index set, given by
    translation. -/
def translationHom (chart : SpectrumChart spectrum C) : Multiplicative C →* Equiv.Perm I where
  toFun a := chart.translate (Multiplicative.toAdd a)
  map_one' := by
    ext t
    apply chart.coords.injective
    change chart.coords (chart.translate 0 t) = chart.coords t
    simp [chart.coords_translate]
  map_mul' a b := by
    ext t
    apply chart.coords.injective
    change chart.coords (chart.translate (Multiplicative.toAdd a + Multiplicative.toAdd b) t) =
      chart.coords (chart.translate (Multiplicative.toAdd a) (chart.translate (Multiplicative.toAdd b) t))
    simp only [chart.coords_translate]
    abel

/-- The group of translations of a spectrum chart, the range of its translation homomorphism. -/
def translationGroup (chart : SpectrumChart spectrum C) : Subgroup (Equiv.Perm I) :=
  chart.translationHom.range

/-- The translation group consists of the chart translations. -/
theorem translationGroup_carrier (chart : SpectrumChart spectrum C) :
    (chart.translationGroup : Set (Equiv.Perm I)) = Set.range chart.translate := rfl

/-- Each chart translation lies in the translation group. -/
theorem translate_mem_translationGroup (chart : SpectrumChart spectrum C) (x : C) :
    chart.translate x ∈ chart.translationGroup := ⟨Multiplicative.ofAdd x, rfl⟩

/-- The translation group is a `p`-group. -/
theorem isPGroup_translationGroup (chart : SpectrumChart spectrum C) (p : ℕ)
    (ambient : IsPGroup p (Multiplicative A)) : IsPGroup p chart.translationGroup := by
  have projected : IsPGroup p (Multiplicative C) := ambient.of_surjective chart.read.toMultiplicative
    (fun x => ⟨Multiplicative.ofAdd (spectrum (chart.coords.symm (Multiplicative.toAdd x))), by
      change chart.read (spectrum (chart.coords.symm (Multiplicative.toAdd x))) = Multiplicative.toAdd x
      rw [chart.agrees, Equiv.apply_symm_apply]⟩)
  exact projected.of_surjective chart.translationHom.rangeRestrict chart.translationHom.rangeRestrict_surjective

/-- The three chart actions generate a p-group under support closure. -/
theorem isPGroup_chartJoin [Finite I] [Finite C] [Finite D] [Finite F]
    (p : ℕ) (ambient : IsPGroup p (Multiplicative A)) (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (closes₁₂ : first.ClosesWith second third) (closes₁₃ : first.ClosesWith third second)
    (closes₂₃ : second.ClosesWith third first) :
    IsPGroup p ((first.translationGroup ⊔ second.translationGroup) ⊔ third.translationGroup :
      Subgroup (Equiv.Perm I)) := by
  apply isPGroup_sup_three_of_permute p _ _ _ _ _ _ (first.isPGroup_translationGroup p ambient)
    (second.isPGroup_translationGroup p ambient) (third.isPGroup_translationGroup p ambient)
  · simpa only [translationGroup_carrier] using first.ranges_permute second third closes₁₂
  · simpa only [translationGroup_carrier] using first.ranges_permute third second closes₁₃
  · simpa only [translationGroup_carrier] using second.ranges_permute third first closes₂₃

/-- The three translation groups together act transitively. -/
theorem chartJoin_transitive (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F) (t u : I) :
    ∃ σ : ((first.translationGroup ⊔ second.translationGroup) ⊔ third.translationGroup :
      Subgroup (Equiv.Perm I)), (σ : Equiv.Perm I) t = u := by
  let a := first.coords u - first.coords t
  have sub : first.translationGroup ≤ (first.translationGroup ⊔ second.translationGroup) ⊔
      third.translationGroup := le_trans le_sup_left le_sup_left
  refine ⟨⟨first.translate a, sub (first.translate_mem_translationGroup a)⟩, ?_⟩
  apply first.coords.injective
  change first.coords (first.translate a t) = _
  rw [first.coords_translate]
  dsimp only [a]
  abel

/-- A spectrum with several points and trivial common kernel has a
nonzero stabilizing ambient translation whenever its charts close. -/
theorem exists_stabilizing_translation [Finite I] [Nontrivial I] [Finite C] [Finite D] [Finite F]
    (p : ℕ) [Fact p.Prime] (ambient : IsPGroup p (Multiplicative A)) (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (closes₁₂ : first.ClosesWith second third) (closes₁₃ : first.ClosesWith third second)
    (closes₂₃ : second.ClosesWith third first)
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0) :
    ∃ a : A, a ≠ 0 ∧ (fun v => v + a) '' Set.range spectrum = Set.range spectrum := by
  let J := (first.translationGroup ⊔ second.translationGroup) ⊔ third.translationGroup
  have pGroup : IsPGroup p J := first.isPGroup_chartJoin p ambient second third closes₁₂ closes₁₃ closes₂₃
  have _ : Nontrivial J := by
    obtain ⟨t, u, different⟩ := exists_pair_ne I
    obtain ⟨σ, moved⟩ := first.chartJoin_transitive second third t u
    refine ⟨⟨σ, 1, fun eq => different ?_⟩⟩
    rw [eq] at moved
    exact moved
  have _ := pGroup.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center J)
  let permutation : Equiv.Perm I := (z.val : J).val
  have nonidentity : permutation ≠ 1 := fun eq => hz (Subtype.ext (Subtype.ext eq))
  have commutes (σ : Equiv.Perm I) (live : σ ∈ J) : permutation * σ = σ * permutation := by
    have center := Subgroup.mem_center_iff.mp z.property (⟨σ, live⟩ : J)
    exact (congrArg Subtype.val center).symm
  have sub₁ : first.translationGroup ≤ J := le_trans le_sup_left le_sup_left
  have sub₂ : second.translationGroup ≤ J := le_trans le_sup_right le_sup_left
  have sub₃ : third.translationGroup ≤ J := le_sup_right
  obtain ⟨a, ha, translate⟩ := first.exists_nonzero_ambient_translation second third
    permutation nonidentity intersection
    (fun x => commutes _ (sub₁ (first.translate_mem_translationGroup x)))
    (fun y => commutes _ (sub₂ (second.translate_mem_translationGroup y)))
    (fun z => commutes _ (sub₃ (third.translate_mem_translationGroup z)))
  refine ⟨a, ha, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨permutation t, translate t⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := permutation.surjective u
    exact ⟨spectrum t, ⟨t, rfl⟩, (translate t).symm⟩

end SymPlGH.TwoSorted.SpectrumChart
