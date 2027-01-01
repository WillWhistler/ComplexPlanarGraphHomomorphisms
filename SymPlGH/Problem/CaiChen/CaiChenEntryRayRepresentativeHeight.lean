module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayTable

/-!
# Height bounds for discovered ray representatives

Every row printed by the search normalizes an actual marginal
row. The fixed normalizer therefore charges its output to the
encoded marginal coefficients at this split.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d t : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
variable (f : (Fin (t + 1) → Fin d) → P.K) (source : EntryRaySource Context d)

section Discovery

variable (malTsev : IsMalTsev operation)
variable (valid : IsEntryRaySourceAt P contextBits operation writer f source)
variable (capacity : (nonplanarNonzeroRowRaySet P f).card ≤ d)
variable (rays : PreservesRelation operation (NonplanarNonzeroRowRayRelation P f))

include malTsev valid capacity rays in
/-- Each printed table row comes from a real supported prefix. -/
theorem entryRayTableProgram_mem_normalized (vector : List P.K)
    (member : vector ∈ (entryRayTableProgram P contextBits fallback operation writer).run source) :
    ∃ pre : Fin t → Fin d, ∃ pivot : Fin d,
      nonplanarRowVector f pre ≠ 0 ∧
        (normalizedFieldRowPacketProgram P fallback).run
          (List.ofFn (nonplanarRowVector f pre)) = some (pivot, vector) := by
  let final := (entryRayFrontierProgram P contextBits fallback operation writer).run
    ((source, [[]]), source.2.1)
  obtain ⟨same, lengths, _, _⟩ := entryRayFrontierProgram_exact P contextBits fallback operation writer f
    source malTsev valid capacity rays
  have moved : final = (source, final.2) := Prod.ext same rfl
  rw [entryRayTableProgram_run] at member
  change vector ∈ ((entryRaySampledPrefixesProgram P contextBits fallback operation writer).run final).map
    (fun item => item.1.2) at member
  obtain ⟨⟨⟨pivot, stored⟩, word⟩, selected, rfl⟩ := List.mem_map.mp member
  rw [moved] at selected
  obtain ⟨present, key⟩ := (entryRaySampledPrefixesProgram_mem_iff P contextBits fallback operation writer
    source final.2 (pivot, stored) word).mp selected
  have len : word.length ≤ t := (lengths word present).le
  have exact := entryRayProbe_exact_of_sourceAt P contextBits fallback operation writer f
    source malTsev valid word len
  rw [key] at exact
  obtain ⟨pre, live, _, printed⟩ := exact
  exact ⟨pre, pivot, live, printed⟩

end Discovery

/-- The normalized vector has one polynomial bit envelope in the
bound on the unnormalized field coordinates. -/
theorem normalizedFieldRowPacketProgram_vector_size_bound
    {d : ℕ} (field : Presentation d) (default : Fin d) :
    ∃ constant exponent : ℕ, ∀ (height : ℕ) (row : Fin d → field.K)
      (pivot : Fin d) (vector : List field.K),
      (∀ c, field.bitEncoding.size (row c) ≤ height) →
      (normalizedFieldRowPacketProgram field default).run (List.ofFn row) = some (pivot, vector) →
      (listBitEncoding field.bitEncoding).size vector ≤ constant * (height + 1) ^ exponent := by
  obtain ⟨factor, exponent, machine⟩ := (normalizedFieldRowPacketProgram field default).outputSize
  let coefficients := listBitEncoding field.bitEncoding
  let packets := optionBitEncoding (prodBitEncoding (finBitEncoding d) coefficients)
  refine ⟨factor * (2 * d + 3) ^ exponent, exponent, ?_⟩
  intro height row pivot vector heightBound produced
  have inputSize := listBitEncoding_size_le field.bitEncoding (List.ofFn row) height (by
    intro x member
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp member
    exact heightBound c)
  simp only [List.length_ofFn] at inputSize
  have inputBound : coefficients.size (List.ofFn row) + 1 ≤ (2 * d + 3) * (height + 1) := by
    change coefficients.size (List.ofFn row) ≤ 2 * (d * (height + 1) + 1) at inputSize
    nlinarith
  have outputBound := machine (List.ofFn row)
  dsimp only at outputBound
  rw [produced] at outputBound
  have vectorBound : coefficients.size vector ≤ packets.size (some (pivot, vector)) := by
    simp only [packets, optionBitEncoding_size_some, prodBitEncoding_size]
    omega
  calc
    coefficients.size vector ≤ packets.size (some (pivot, vector)) := vectorBound
    _ ≤ factor * (coefficients.size (List.ofFn row) + 1) ^ exponent := outputBound
    _ ≤ factor * ((2 * d + 3) * (height + 1)) ^ exponent :=
      Nat.mul_le_mul_left factor (Nat.pow_le_pow_left inputBound exponent)
    _ = factor * (2 * d + 3) ^ exponent * (height + 1) ^ exponent := by rw [mul_pow, mul_assoc]

end SymPlGH.Problem.CaiChen
