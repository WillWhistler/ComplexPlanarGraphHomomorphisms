module

public import SymPlGH.Hardness.Sorted.PumpFinal
public import SymPlGH.Hardness.Sorted.CyclesParity
public import SymPlGH.Even.Direct.CodeCoordinates
public import SymPlGH.Problem.ConjugateClosedExtension

/-!
# The exact field of the Theorem 28.6 palette

Theorem 28.6: the palette `{D, T, T⁺}` of one gadget at one block
has entries in a fixed number field. Adjoining the finitely many entries of
the compressed threaded tensor `T` and the parameters `ρ` of the bit edge
`D = a² W(ρ)` to a given exact field, and then closing under complex
conjugation, gives one exact field `F` whose image contains every value of
the palette and is closed under conjugation (`exists_pumpPalette_field`):
the hypotheses `hS` and `hpal` of `PlaneClass.ofFrame`, and the exact table
of the bit edge for `half_of_bitEdge`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open Cycles
open PlanarHom.Boolean (Cube)
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open scoped ComplexConjugate Classical

variable {e : ℕ}

/-- **The palette of Theorem 28.6** at one gadget: the bit edge at arity two and
the threaded tensor at arity four. -/
def pumpPal (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e) : ℕ → Set (Cycles.Tensor e) :=
  fun n => if n = 2 then {Pump.bitEdgeAtom a ρ} else if n = 4 then {T} else ∅

/-- The bit edge atom belongs to the pump palette. -/
theorem bitEdge_mem_pumpPal (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e) :
    Pump.bitEdgeAtom a ρ ∈ pumpPal a ρ T 2 := by
  simp [pumpPal]

/-- The threaded tensor belongs to the pump palette. -/
theorem threaded_mem_pumpPal (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e) :
    T ∈ pumpPal a ρ T 4 := by
  simp [pumpPal]

/-- **The exact field of the palette**: closed under conjugation, containing
every value of the palette, with the exact table of the bit edge. -/
theorem exists_pumpPalette_field (F₀ : ExactFieldPresentation) (a : ℕ) (ρ : Fin e → ℝ)
    (T : Cycles.Tensor e) (hT : ∀ x : Fin 4 → Cube e, IsAlgebraic ℚ (T (List.ofFn x)))
    (hρ : ∀ i, IsAlgebraic ℚ (ρ i : ℂ)) :
    ∃ (F : ExactFieldPresentation) (old : F₀.K →+* F.K),
      (∀ z, F.complexEmbedding (old z) = F₀.complexEmbedding z) ∧
      (∀ z ∈ coeffField F, conj z ∈ coeffField F) ∧
      (∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n → ∀ l : List (Cube e),
        l.length = n → f l ∈ coeffField F) ∧
      ∃ D : Matrix (Cube e) (Cube e) F.K, ∀ x y, F.complexEmbedding (D x y) = Pump.bitEdgeAtom a ρ [x, y] := by
  let vals : (Fin 4 → Cube e) ⊕ Fin e → ℂ := Sum.elim (fun x => T (List.ofFn x)) (fun i => ρ i)
  have halg : ∀ i, IsAlgebraic ℚ (vals i) := by
    rintro (x | i)
    · exact hT x
    · exact hρ i
  obtain ⟨F₁, old₁, w, hold₁, hw⟩ := SymPlGH.Record.Direct.exists_overfieldValues F₀ vals halg
  let F := F₁.conjugateExtension
  let ι : F₁.K →+* F.K := F₁.conjugateExtensionMap.toRingHom
  have hι : ∀ z, F.complexEmbedding (ι z) = F₁.complexEmbedding z := fun _ => rfl
  let σK : F.K →+* F.K := conjugateClosedExactFieldConj F₁.extensionConstants
  have hσK : ∀ z, F.complexEmbedding (σK z) = starRingEnd ℂ (F.complexEmbedding z) :=
    fun z => conjugateClosedExactFieldConj_complex F₁.extensionConstants z
  -- the bit edge
  let D : Matrix (Cube e) (Cube e) F.K := fun x y =>
    (a : F.K) ^ 2 * ∏ i, if x i = y i then 1 else ι (w (Sum.inr i))
  have hD : ∀ x y, F.complexEmbedding (D x y) = Pump.bitEdgeAtom a ρ [x, y] := by
    intro x y
    simp only [D, map_mul, map_pow, map_natCast, map_prod, Pump.bitEdgeAtom, List.getD_cons_zero,
      List.getD_cons_succ, frameTable]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · rw [hι, hw]
      rfl
  refine ⟨F, ι.comp old₁.toRingHom, fun z => (hι _).trans (hold₁ z), ?_, ?_, D, hD⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨σK x, hσK x⟩
  · intro n f hf l hl
    simp only [pumpPal] at hf
    split_ifs at hf with h2 h4
    · subst h2
      rw [Set.mem_singleton_iff] at hf
      subst hf
      match l, hl with
      | [x, y], _ => exact ⟨D x y, hD x y⟩
    · subst h4
      rw [Set.mem_singleton_iff] at hf
      subst hf
      obtain ⟨xs, rfl⟩ := list_eq_ofFn_of_length hl
      refine ⟨ι (w (Sum.inl xs)), ?_⟩
      rw [hι, hw]
      rfl
    · exact absurd hf (Set.notMem_empty f)

end SymPlGH.Hardness.Sorted
