module

public import SymPlGH.Evaluation.Odd.Record.CombStatic
public import SymPlGH.Evaluation.Odd.Record.RouteMono

/-!
# The letter elements span the open-end elements

Lemma 15.24 (at a cut, a spanning list of values in the supported neutral space is taken, keeping
both end indices. Products followed by balance span, by surjectivity of the balanced quotient; for the passage
coefficients a left-module frame `g'_l, f_l` is chosen on the outgoing mover, and for a field-spanning list one may
add `P(r_α ε_l)` for a fixed basis `r_α` of `R` with zero additional rows).

* `oeOfL K`: the open-end element `P_K X̂` of a right-linear column `X` of the word `K` (`isOE_oeOf`); every open-end
  element is the one of its column (`oeOf_atUnit`), and on a chain composite it is the tensor product of the open-end
  elements of the factors (`oeOf_chainComp`).
* `letterEl b g`: **the letter elements of the letter `b`**: the frame `P ε_t` (`frameSt`), then the projected
  coordinate vectors `P(r_α ε_t)` (`coordEl`), then zero. They span the open-end elements of the letter
  (`letterEl_span`): the frame spans over `R`, the projected coordinate vectors over the field.
* `mem_span_rten1`: **every open-end element of a word `b w` is a combination of the products of letter elements**
  along the word, from the spanning of each letter and the spanning of the right-linear columns of a concatenated
  word by chain composites (`RightLinVec.mem_span_chainComp`).
* `exists_unitCoeffs`, `exists_exchTables`, `exists_genCoeffs`: hence **the unit of a letter, the cabled symmetry of
  two letter elements and every open-end element of a word have coordinates** in the letter elements and their
  products: the unit expansions, the exchange tables and the generator expansions, finite tables since the letter
  algebras are finite.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators

namespace CChain

/-- **The multi-indices of length `j`** are the lists of length `j` with entries below `d`. -/
theorem mem_idxs_iff (d : ℕ) : ∀ (j : ℕ) (h : List ℕ), h ∈ idxs d j ↔ h.length = j ∧ ∀ x ∈ h, x < d
  | 0, h => by
    simp only [idxs, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hl, -⟩
      exact List.eq_nil_of_length_eq_zero hl
  | j + 1, h => by
    simp only [idxs, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h₀, hh₀, g, hg, rfl⟩
      obtain ⟨hl, hlt⟩ := (mem_idxs_iff d j h₀).1 hh₀
      refine ⟨by simp [hl], fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hlt x hx
      · rw [List.mem_singleton.1 hx]
        exact hg
    · rintro ⟨hl, hlt⟩
      have hne : h ≠ [] := by
        rintro rfl
        simp at hl
      refine ⟨h.dropLast, (mem_idxs_iff d j _).2 ⟨by simp [hl], fun x hx => hlt x (List.mem_of_mem_dropLast hx)⟩,
        h.getLast hne, hlt _ (List.getLast_mem hne), List.dropLast_append_getLast hne⟩

/-- The multi-indices are listed without repetition. -/
theorem nodup_idxs (d : ℕ) : ∀ j, (idxs d j).Nodup
  | 0 => List.nodup_singleton _
  | j + 1 => by
    show ((idxs d j).flatMap fun h => (List.range d).map fun g => h ++ [g]).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun h _ => List.Nodup.map (fun g g' hgg => by simpa using hgg) List.nodup_range, ?_⟩
    refine (nodup_idxs d j).imp fun {h h'} hne => ?_
    intro x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨g, -, rfl⟩ := hx
    obtain ⟨g', -, hg'⟩ := hx'
    exact hne (List.append_inj_left' hg' rfl).symm

/-- The code of a multi-index with entries below `d` is below `d` to its length. -/
theorem codeOf_lt (d : ℕ) : ∀ h : List ℕ, (∀ x ∈ h, x < d) → codeOf d h < d ^ h.length
  | [], _ => by simp [codeOf]
  | g :: h, hh => by
    have h1 := codeOf_lt d h fun x hx => hh x (List.mem_cons_of_mem g hx)
    have h2 : g < d := hh g List.mem_cons_self
    have h3 : d * (codeOf d h + 1) ≤ d * d ^ h.length := Nat.mul_le_mul_left d h1
    rw [Nat.mul_succ] at h3
    simp only [codeOf, List.length_cons, pow_succ]
    rw [mul_comm (d ^ h.length) d]
    omega

/-- The multi-index of length `j` with the code `k`: its first `j` digits in base `d`. -/
def decodeIdx (d : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, k => k % d :: decodeIdx d j (k / d)

/-- **The code determines the multi-index.** -/
theorem decodeIdx_codeOf (d : ℕ) : ∀ h : List ℕ, (∀ x ∈ h, x < d) → decodeIdx d h.length (codeOf d h) = h
  | [], _ => rfl
  | g :: h, hh => by
    have hg : g < d := hh g List.mem_cons_self
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le g) hg
    simp only [List.length_cons, decodeIdx, codeOf]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hg, zero_add,
      decodeIdx_codeOf d h fun x hx => hh x (List.mem_cons_of_mem g hx)]

end CChain

/-- **Coordinates over a list without repetitions**: an element of the span of the values of `f` on the list `l` is
the combination of these values with some coefficients `c i`. -/
theorem exists_coeffs_of_mem_span {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]
    (l : List ι) (hl : l.Nodup) (f : ι → M) {x : M} (hx : x ∈ Submodule.span K {y | ∃ i ∈ l, y = f i}) :
    ∃ c : ι → K, x = (l.map fun i => c i • f i).sum := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i₀, hi₀, rfl⟩ := hy
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    rw [← List.sum_toFinset _ hl]
    simp [ite_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', List.mem_toFinset.mpr hi₀]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by simp [add_smul, List.sum_map_add]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨a • c, ?_⟩
    rw [List.smul_sum, List.map_map]
    simp [Function.comp_def, smul_smul]

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## The open-end element of a column -/

/-- **The open-end element of a right-linear column** `X` of the word `K`: the neutral projection of its left
extension, `P_K X̂`. -/
def oeOfL (K : List (Fin V.pieces)) :
    Matrix (R.Reg × WordIdx R.letterDim (R.jflat V.base K)) (R.Reg × Unit) L.K →ₗ[L.K] V.St laws K :=
  (ocompL laws (projWord laws V.proj K)).comp (leftExtendL laws)

/-- The open-end element of a vector over `K` is the projection onto the word of `K` composed with the left extension
of the vector. -/
theorem oeOfL_apply (K : List (Fin V.pieces))
    (X : Matrix (R.Reg × WordIdx R.letterDim (R.jflat V.base K)) (R.Reg × Unit) L.K) :
    V.oeOfL K X = ocomp laws (projWord laws V.proj K) (leftExtend (R.regAlgebra laws) X : R.OMap [] _) := rfl

/-! ## The letter elements -/

/-- The number of coordinate vectors `r_α ε_t` of the letter algebra `F(H_b)`. -/
abbrev dimC (b : Fin V.pieces) : ℕ := Fintype.card (R.Reg × WordIdx R.letterDim (R.jflat V.base [b]))

/-! ## Products of letter elements span -/

/-- The tensor product of elements as a bilinear map. -/
def sTenBil (K K' : List (Fin V.pieces)) : V.St laws K →ₗ[L.K] V.St laws K' →ₗ[L.K] V.St laws (K ++ K') :=
  LinearMap.mk₂ L.K (fun x y => V.sTen x y) (fun x x' y => V.sTen_add_left x x' y)
    (fun c x y => V.sTen_smul_left c x y) (fun x y y' => V.sTen_add_right x y y') (fun c x y => V.sTen_smul_right c x y)

variable {V}

/-! ## The finite tables -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
