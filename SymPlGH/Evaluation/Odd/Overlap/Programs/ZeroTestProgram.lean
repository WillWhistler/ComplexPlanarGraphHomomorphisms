module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledRawProgram
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Statement
public import SymPlGH.Evaluation.Summation.Common

/-!
# Lemma 15.23 from Theorem 15.22

Theorem 15.22.

The zero-test program translates its input into the doubled pair (`doubledRawProgram`), runs the
overlap program of the doubled data (doubled collection, doubled spinors with actual densities,
`doubled_spinorsActual`), and tests the value for zero. Correctness: the doubled overlap is
`∑_w |G(w)|²` up to the positive count of the tuples on the sites of `b`
(`sum_conj_mul_blockPartialOverlap`), and a sum of squared moduli vanishes exactly when every term
does, read through the complex embedding (`allZero_iff_doubledOverlap_eq_zero`).

* `zeroTestProgram_of_overlap`: the zero-test program from the overlap program of the doubled data.
* `overlapProgramsExist_of_part`: part (a) for all data gives parts (a) and (b) for all data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Doubling

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-! ### The doubled pair is a valid overlap input -/

/-- The positions of a concatenation of block lists are the concatenated positions. -/
theorem positions_append {m : ℕ} (l₁ l₂ : List (Block m)) :
    positions (l₁ ++ l₂) = positions l₁ ++ positions l₂ := by
  simp [positions]

/-- The doubled product pair of a valid zero test is a valid overlap instance. -/
theorem doubledRaw_valid (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (raw : RawProductPair S spinors.size) (valid : ZeroTestValid spinors raw) :
    OverlapValid (doubledSpinors spinors conj) (doubledRaw spinors raw) := by
  obtain ⟨word, ket, bra⟩ := raw
  obtain ⟨cover, fit⟩ := valid
  simp only at cover fit
  have sitesL : ∀ k, (doubledSpinors spinors conj).sites (Fin.castAdd S.types k) = spinors.sites k := by
    intro k; simp [doubledSpinors, doubledSites]
  have sitesR : ∀ t, (doubledSpinors spinors conj).sites (Fin.natAdd spinors.size t) = [t] := by
    intro t; simp [doubledSpinors, doubledSites]
  set pb := positions bra
  have pbLt := blocks_fit_lt spinors fit
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change (positions (ket.map fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types)))).Nodup
    rw [positions_castAdd]
    exact cover.1.1
  · intro block hblock
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hblock
    rw [sitesL]
    exact cover.1.2 γ hγ
  · intro p
    change p ∈ positions (ket.map fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types))) ↔ _
    rw [positions_castAdd]
    exact cover.2 p
  · change (positions (bra.map (fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types))) ++ (uncovered word pb).map (fun i =>
        ((Fin.natAdd spinors.size word[i], [i.val]) : Block (spinors.size + S.types))))).Nodup
    rw [positions_append, positions_castAdd, positions_units, List.nodup_append]
    refine ⟨fit.1, (List.nodup_range).filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (by simpa using (List.mem_filter.mp hb).2 : a ∉ pb) ha
  · intro block hblock
    rcases List.mem_append.mp hblock with h | h
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp h
      rw [sitesL]
      exact fit.2 γ hγ
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      rw [sitesR]
      simp [doubledRaw]
  · intro p
    change p ∈ positions (bra.map (fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types))) ++ (uncovered word pb).map (fun i =>
        ((Fin.natAdd spinors.size word[i], [i.val]) : Block (spinors.size + S.types)))) ↔ _
    rw [positions_append, positions_castAdd, positions_units]
    simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact pbLt p h
      · exact h.1
    · intro h
      by_cases hp : p ∈ pb
      · exact Or.inl hp
      · exact Or.inr ⟨h, hp⟩

/-- **The translation of a zero-test input into the doubled overlap input.** -/
def translateProgram (spinors : SpinorList L S) (conj : L.K →+* L.K) :
    Program (ZeroTestInstance spinors) (OverlapInstance (doubledSpinors spinors conj))
      (zeroTestInstanceBits spinors) (overlapInstanceBits (doubledSpinors spinors conj)) :=
  ((doubledRawProgram S spinors.size).restrictInput (predicate := ZeroTestValid spinors)).certifyOutput
    (predicate := OverlapValid (doubledSpinors spinors conj))
    (fun inst => (doubledRawProgram_run spinors inst.val).symm ▸
      doubledRaw_valid spinors conj inst.val inst.property)

/-- The translation program outputs the doubled raw pair. -/
theorem translateProgram_run (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (inst : ZeroTestInstance spinors) :
    ((translateProgram spinors conj).run inst).val = doubledRaw spinors inst.val := by
  change (doubledRawProgram S spinors.size).run inst.val = _
  exact doubledRawProgram_run spinors inst.val

/-! ### Zero test of a sum of squared moduli -/

/-- A sum of squared moduli in the field of an actual collection vanishes exactly when every term
    does. -/
theorem sum_conj_mul_self_eq_zero_iff (C : ActualCollection L S conj)
    {ι : Type} [Fintype ι] (g : ι → L.K) :
    ∑ i, conj (g i) * g i = 0 ↔ ∀ i, g i = 0 := by
  constructor
  · intro h i
    have hc : ∀ j, L.complexEmbedding (conj (g j) * g j) =
        ((Complex.normSq (L.complexEmbedding (g j)) : ℝ) : ℂ) := by
      intro j
      rw [map_mul, C.conj_embedding, Complex.normSq_eq_conj_mul_self]
    have hsum := congrArg L.complexEmbedding h
    rw [map_sum, map_zero] at hsum
    simp only [hc] at hsum
    have hreal : ∑ j, Complex.normSq (L.complexEmbedding (g j)) = 0 := by
      exact_mod_cast hsum
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hreal i
      (Finset.mem_univ i)
    rw [Complex.normSq_eq_zero] at hi
    exact (map_eq_zero_iff _ L.complexEmbedding.injective).mp hi
  · intro h
    simp [h]

/-- The overlap value vanishes if some letter has spin zero. -/
theorem overlapValue_eq_zero_of_spin {S' : SiteAlphabet} (spinors : SpinorList L S')
    (conj : L.K →+* L.K) (raw : RawProductPair S' spinors.size) (i : Fin raw.1.length)
    (hi : S'.spin raw.1[i] = 0) : overlapValue spinors conj raw = 0 := by
  unfold overlapValue
  have : IsEmpty (Assignment raw.1) := ⟨fun x => by have := (x i).isLt; omega⟩
  simp

/-- **The zero test is one doubled overlap.** -/
theorem allZero_iff_doubledOverlap_eq_zero (C : ActualCollection L S conj)
    (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
    (raw : RawProductPair S spinors.size) (valid : ZeroTestValid spinors raw) :
    (∀ w, blockPartialOverlap spinors conj raw w = 0) ↔
      overlapValue (doubledSpinors spinors conj) conj (doubledRaw spinors raw) = 0 := by
  have key := sum_conj_mul_blockPartialOverlap spinors conj (conj_conj C)
    (homogeneous_of_spinorsActual C spinors hsp) raw valid
  rw [← sum_conj_mul_self_eq_zero_iff C, key]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi⟩ := h0
      have hi' : S.spin raw.1[i] = 0 := by
        have h2 : algebraMap ℚ L.K (S.spin raw.1[i] : ℚ) = 0 := by rw [map_natCast]; exact hi
        have h3 : ((S.spin raw.1[i] : ℕ) : ℚ) = 0 :=
          (map_eq_zero_iff _ (algebraMap ℚ L.K).injective).mp h2
        exact_mod_cast h3
      refine overlapValue_eq_zero_of_spin (doubledSpinors spinors conj) conj
        (doubledRaw spinors raw) i ?_
      change S.spin raw.1[i] * S.spin raw.1[i] = 0
      rw [hi', zero_mul]
    · exact h0
  · intro h
    rw [h, mul_zero]

/-! ### The programs -/

/-- `true` exactly at zero. -/
def zeroFlag (L : ExactFieldPresentation) :
    Program L.K Bool L.toValueCodecPresentation.bitEncoding boolBitEncoding :=
  lessThan.comp ((Summation.CommonEvaluation.nonzeroFlag L).fanout
    (constant L.toValueCodecPresentation.bitEncoding natBitEncoding 1))

/-- The zero flag program accepts exactly zero. -/
theorem zeroFlag_run (v : L.K) : (zeroFlag L).run v = true ↔ v = 0 := by
  change decide ((Summation.CommonEvaluation.nonzeroFlag L).run v < 1) = true ↔ v = 0
  rw [decide_eq_true_iff, Nat.lt_one_iff]
  constructor
  · intro h
    by_contra hv
    have := (Summation.CommonEvaluation.nonzeroFlag_pos L v).mpr hv
    omega
  · intro h
    by_contra hne
    exact ((Summation.CommonEvaluation.nonzeroFlag_pos L v).mp (Nat.pos_of_ne_zero hne)) h

/-- **(Lemma 15.23) from (a)**: the zero-test program from the overlap program of the doubled data. -/
def zeroTestProgram_of_overlap (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) (P : OverlapProgram (doubledSpinors spinors conj) conj) :
    ZeroTestProgram spinors conj where
  program := (zeroFlag L).comp (P.program.comp (translateProgram spinors conj))
  correct inst := by
    change (zeroFlag L).run (P.program.run ((translateProgram spinors conj).run inst)) = true ↔ _
    rw [zeroFlag_run, P.correct, translateProgram_run]
    exact (allZero_iff_doubledOverlap_eq_zero C spinors hsp inst.val inst.property).symm

end Doubling

open Doubling

/-- **Part (b) from part (a).** -/
theorem overlapProgramsExist_of_part (h : OverlapPartExists) : OverlapProgramsExist := by
  intro L S conj C spinors hsp
  refine ⟨h conj C spinors hsp, ?_⟩
  obtain ⟨P⟩ := h conj (doubledCollection C) (doubledSpinors spinors conj)
    (doubled_spinorsActual C spinors hsp)
  exact ⟨zeroTestProgram_of_overlap C spinors hsp P⟩

end SymPlGH.Evaluation.Odd.Overlap
