module

public import SymPlGH.Paper.Choices.Rigidity
public import SymPlGH.Paper.NormalForm.Defs

/-!
# The quotient test needs the magnitudes divided out

The test `SameWordRows` of the rigidity of reduced presentations compares two
rows column by column modulo roots of unity. On a block with magnitudes this
separates twins: the block `(1, 2)ᵀ(1, 2)` is in normal form with no bit at all
and two twins of magnitudes `1` and `2` (`rankOneTable_hasNormalForm`), yet its
two rows are not of the same word for the test (`not_sameWordRows_rankOne`).
This is why Step 3 divides the chosen magnitudes out before the bit vectors
are read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices SymPlGH.Structure.Grid

/-- The block `(1, 2)ᵀ(1, 2)`. -/
def rankOneTable : Fin 2 → Fin 2 → ℂ :=
  fun x y => (if x = 0 then 1 else 2) * (if y = 0 then 1 else 2)

theorem not_isOfFinOrder_half : ¬ IsOfFinOrder ((1 : ℂ) / 2) := by
  intro h
  have := norm_tors h
  norm_num at this

theorem not_isOfFinOrder_two : ¬ IsOfFinOrder (2 : ℂ) := by
  intro h
  have := norm_tors h
  norm_num at this

/-- **The test of words separates the two twins of `(1, 2)ᵀ(1, 2)`.** -/
theorem not_sameWordRows_rankOne : ¬ SameWordRows rankOneTable 0 1 := by
  intro h
  have := (h 0).1
  simp only [rankOneTable] at this
  norm_num at this
  exact not_isOfFinOrder_half (by simpa using this)

/-- The colours of `(1, 2)ᵀ(1, 2)` as triples: no bit, one index, two twins. -/
def rankOneColour : Fin 2 ≃ (Fin 0 → Fin 2) × Fin 1 × Fin 2 where
  toFun x := (fun i => i.elim0, 0, x)
  invFun p := p.2.2
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨s, a, k⟩ := p
    have hs : (fun i : Fin 0 => i.elim0) = s := funext fun i => i.elim0
    have ha : (0 : Fin 1) = a := Subsingleton.elim _ _
    rw [← hs, ← ha]

/-- The magnitudes `1` and `2`. -/
def rankOneMag (k : Fin 2) : ℂ := if k = 0 then 1 else 2

theorem rankOneMag_reduced : MagnitudesReduced rankOneMag := by
  refine ⟨fun k => by fin_cases k <;> simp [rankOneMag], fun k k' h => ?_⟩
  fin_cases k <;> fin_cases k'
  · rfl
  · exfalso; apply not_isOfFinOrder_half; simpa [rankOneMag] using h
  · exfalso; apply not_isOfFinOrder_two; simpa [rankOneMag] using h
  · rfl

/-- **`(1, 2)ᵀ(1, 2)` is in normal form**: no Ising bit, Hadamard factor of order
one, two twins of magnitudes `1` and `2`, all phases one. -/
def rankOneNormalForm : NormalForm rankOneTable where
  bits := 0
  order := 1
  twins := 2
  order_pos := one_pos
  twins_pos := two_pos
  colour := rankOneColour
  scale := 1
  scale_ne_zero := one_ne_zero
  coupling := fun i => i.elim0
  coupling_ne_zero := fun i => i.elim0
  coupling_pow_four_ne_one := fun i => i.elim0
  hadamard := fun _ _ => 1
  hadamard_isRootHadamard := ⟨fun _ _ => IsOfFinOrder.one, fun a b => by
    simp [Subsingleton.elim a b]⟩
  hadamard_symm := fun _ _ => rfl
  magnitude := rankOneMag
  magnitude_reduced := rankOneMag_reduced
  phase := fun _ _ _ => 1
  phase_root := fun _ _ _ => IsOfFinOrder.one
  entry := fun s a k s' a' k' => by
    change rankOneTable k k' = _
    simp only [rankOneTable, rankOneMag, gridFactor, Finset.univ_eq_empty, Finset.prod_empty]
    ring
  profileLaw := by
    intro d
    refine ⟨phaseProfile (fun (_ : Fin 0 → Fin 2) (_ : Fin 1) (_ : Fin 2) => (1 : ℂ))
      rankOneMag 0 0 d,
      fun a => ⟨1, Or.inl IsOfFinOrder.one, ?_⟩⟩
    rw [one_smul, Subsingleton.elim a 0]
  signLaw := by
    intro d
    refine ⟨fun i => i.elim0, fun s a => ?_⟩
    have hs : s = 0 := funext fun i => i.elim0
    subst hs
    rw [signCharacter_zero, one_smul]

theorem rankOneTable_hasNormalForm : HasNormalForm rankOneTable := ⟨rankOneNormalForm⟩

end SymPlGH.Paper.Procedure
