module

public import SymPlGH.Even.Direct.Seed.SeedShapeWords

/-!
# The old ribbons of the seed are based at one

Lemma 14.21 (every exposed old strand is an H-packet word) and Lemma 14.23 (these properties
hold at the seed by the packet order). A ribbon of old letters of the seed drawing carries
a padded string `E.str s j` of a grade `j` between `1` and `N`, or the input word of a decoder, both based at the source
one (`SeedPlan.seed_oldBased`); the grades along the tail of a gadget stay between `1` and `N` (`tailRibbons_based`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The grades along the tail of a gadget stay between `1` and `N`, so the strings of the tail are based at one. -/
theorem tailRibbons_based (s : Bool) : ∀ (ds : List ℕ) (g d : ℕ), 1 ≤ g → g ≤ E.N →
    ∀ p ∈ tailRibbons T E nm s g d ds, PathChain T.letterPath 1 p.2 := by
  intro ds
  induction ds with
  | nil =>
      intro g d h₁ h₂ p hp
      simp only [tailRibbons,List.mem_singleton] at hp
      subst hp
      exact E.strBased s g h₁ h₂
  | cons e rest ih =>
      intro g d h₁ h₂ p hp
      have N1 := E.N_pos
      have pg₁ : 1 ≤ predGrade E.N g := by
        unfold predGrade
        by_cases h : g = 1
        · rw [ite_eq_left h]; omega
        · rw [ite_eq_right h]; omega
      have pg₂ : predGrade E.N g ≤ E.N := by
        unfold predGrade
        by_cases h : g = 1
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; omega
      simp only [tailRibbons,List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · exact E.strBased s g h₁ h₂
      · exact E.strBased s 1 le_rfl N1
      · exact E.strBased s _ pg₁ pg₂
      · exact ih _ _ pg₁ pg₂ p hp

/-- **Every ribbon of old letters of the seed is based at one** (for Lemma 14.13): it carries a padded string or
the input word of a decoder. -/
theorem SeedPlan.seed_oldBased (S : SeedPlan) (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    ∀ e ∈ (S.macro T E nm).ribbonNames, (∀ a ∈ macroWord (S.macro T E nm) e, a.1 ∈ T.oldLetters) →
      PathChain T.letterPath 1 (macroWord (S.macro T E nm) e) := by
  intro e he hold
  rw [S.ribbonNames_eq T E nm] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  rw [S.word_of_mem T E nm inj darts states hp] at hold ⊢
  obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
  have strandNot : ∀ s : Bool, ¬ (∀ a ∈ [(T.L.strand s,false)], a.1 ∈ T.oldLetters) := fun s h => by
    have := h _ List.mem_cons_self
    cases s
    · exact T.physicalLetters.1 (by simpa [PhysicalLabels.strand] using this)
    · exact T.physicalLetters.2.1 (by simpa [PhysicalLabels.strand] using this)
  have hostNot : ¬ (∀ a ∈ [(T.L.host,false)], a.1 ∈ T.oldLetters) := fun h =>
    T.physicalLetters.2.2 (h _ List.mem_cons_self)
  simp only [gadgetRibbons,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hpv
  rcases hpv with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | hpv)
  · exact absurd hold (strandNot _)
  · exact absurd hold hostNot
  · exact absurd hold hostNot
  · exact absurd hold (strandNot _)
  · exact E.zBased _ _ (states v hv)
  · exact absurd hold (strandNot _)
  · have N1 := E.N_pos
    refine tailRibbons_based T E nm v.shore _ _ _ (by unfold gradeOf; omega) ?_ p hpv
    unfold gradeOf
    have := Nat.mod_lt (v.rest.length + 1 - 1) N1
    omega

end SymPlGH.Record.Direct
