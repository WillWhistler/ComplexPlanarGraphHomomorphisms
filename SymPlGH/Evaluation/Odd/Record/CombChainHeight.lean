module

public import SymPlGH.Evaluation.Odd.Record.CombChainProgram
public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Statement.CoordinateBoundArithmetic
public import SymPlGH.Statement.CoordinateHeight
public import SymPlGH.Encoding.NaturalSizeSum
public import SymPlGH.Util.SharedFacts

/-!
# The heights of the chains of coordinates

See Theorem 15.20.

One level of a chain multiplies the coordinates by the weights of the letter and by the coordinates `Γ` of the level
and sums: with one coordinate bound `(D, B)` for all entries of a vector (`LBd`), the bound of the next level is
`(D_w D D_Γ C², w v dim⁴ B_w B B_Γ S²)` (`wStep_bd`, `batchStep_bd`), so along `r` levels the binary sizes of the bounds
grow additively (`batchFrom_bd`): no height recurrence is iterated multiplicatively. A list of field values of encoded
size `s` has one coordinate bound of binary size linear in its encoded size (`exists_lbd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Statement
open scoped BigOperators

namespace CChain

variable {dP : ℕ} (P : Presentation dP)

local notation "C" => commonDenominator P.structureValues
local notation "S" => commonNumeratorBound P.structureValues

/-- **One coordinate bound for all entries of a list.** -/
def LBd (D B : ℕ) (l : List P.K) : Prop := 0 < D ∧ ∀ x ∈ l, P.CoordinateBound D B x

variable {P}

/-- The entries of a bounded list are bounded. -/
theorem LBd.getD {D B : ℕ} {l : List P.K} (h : LBd P D B l) (i : ℕ) : P.CoordinateBound D B (l.getD i 0) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact P.coordinateBound_zero D B h.1

/-- List bounds persist for larger bounds. -/
theorem LBd.mono {D B B' : ℕ} {l : List P.K} (h : LBd P D B l) (hB : B ≤ B') : LBd P D B' l :=
  ⟨h.1, fun x hx => (h.2 x hx).mono_numerator P hB⟩

/-- The entries of bounded rows are bounded. -/
theorem rowBd_getD {DΓ BΓ : ℕ} {Γ : List (List P.K)} (hΓ : ∀ row ∈ Γ, LBd P DΓ BΓ row) (hpos : 0 < DΓ) (k : ℕ) :
    LBd P DΓ BΓ (Γ.getD k []) := by
  by_cases hk : k < Γ.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hΓ _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨hpos, fun x hx => by simp at hx⟩

/-! ## Along the levels -/

section Levels

variable (P) (d : ℕ) (hist : List (Entry P.K)) (ues : ℕ → List P.K) (p : ℕ) (cs : List (List ℕ))
variable (Dw Bw wl vl D₀ B₀ : ℕ) (DΓ BΓ : ℕ → ℕ)

variable {P}

end Levels

/-! ## Binary sizes -/

/-- The bit size of a product is at most the sum of the bit sizes. -/
alias size_mul_le' := SymPlGH.Shared.size_mul_le'

/-- The size budget of a list of field values. -/
def tsz (l : List P.K) : ℕ := (l.map fun x => 6 + (2 * P.dimension + 2) * P.bitEncoding.size x).sum

/-- **A list of field values has one coordinate bound** of binary size at most its size budget `tsz`. -/
theorem exists_lbd (l : List P.K) :
    ∃ D B : ℕ, LBd P D B l ∧ Nat.size D ≤ tsz l + 1 ∧ Nat.size B ≤ tsz l + 1 := by
  induction l with
  | nil => exact ⟨1, 0, ⟨Nat.one_pos, fun x hx => by simp at hx⟩, by simp [tsz], by simp [tsz]⟩
  | cons x l ih =>
    obtain ⟨Dl, Bl, hl, hDl, hBl⟩ := ih
    have hx := P.coordinateBound_self x
    have hDx := P.coordinateDenominator_size_le x
    have hBx := P.coordinateNumeratorBound_size_le x
    set Dx := commonDenominator (P.coordinateValues x)
    set Bx := commonNumeratorBound (P.coordinateValues x)
    have hDxpos : 0 < Dx := commonDenominator_pos _
    refine ⟨Dx * Dl, Bx * Dl + Bl * Dx, ⟨Nat.mul_pos hDxpos hl.1, fun y hy => ?_⟩, ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (hx.scale_denominator P Dl hl.1).mono_numerator P (Nat.le_add_right _ _)
      · have h := (hl.2 y hy).scale_denominator P Dx hDxpos
        rw [Nat.mul_comm Dl Dx] at h
        exact h.mono_numerator P (Nat.le_add_left _ _)
    · have h1 := size_mul_le' Dx Dl
      simp only [tsz, List.map_cons, List.sum_cons] at hDl ⊢
      nlinarith
    · have h1 := natSize_add_le_max (Bx * Dl) (Bl * Dx)
      have h2 := size_mul_le' Bx Dl
      have h3 := size_mul_le' Bl Dx
      simp only [tsz, List.map_cons, List.sum_cons] at hDl hBl ⊢
      have h4 : max (Nat.size (Bx * Dl)) (Nat.size (Bl * Dx)) ≤
          (3 + (P.dimension + 1) * P.bitEncoding.size x) + (1 + P.dimension * P.bitEncoding.size x) +
            (l.map fun x => 6 + (2 * P.dimension + 2) * P.bitEncoding.size x).sum + 1 := by
        refine max_le ?_ ?_ <;> omega
      nlinarith

/-- The total size of a list is bounded by its encoding size. -/
theorem tsz_le_size (l : List P.K) : tsz l ≤ (2 * P.dimension + 8) * (listBitEncoding P.bitEncoding).size l := by
  rw [listBitEncoding_size]
  induction l with
  | nil => simp [tsz, listEncodingTokenCount]
  | cons x l ih =>
    simp only [tsz, List.map_cons, List.sum_cons, listEncodingTokenCount] at ih ⊢
    nlinarith

/-! ## The sizes of the chains -/

section Sizes

variable (P) (p Dw Bw wl vl D₀ B₀ : ℕ) (DΓ BΓ : ℕ → ℕ)

variable {P}

end Sizes

section Cap

variable (d : ℕ) (hist : List (Entry P.K)) (ues : ℕ → List P.K) (p : ℕ) (cs : List (List ℕ))
variable (Dw Bw wl vl D₀ B₀ : ℕ) (DΓ BΓ : ℕ → ℕ)

end Cap

end CChain

end SymPlGH.Evaluation.Odd.Record
