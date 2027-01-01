module

public import SymPlGH.Even.Direct.RailCoordsOf

/-!
# A map onto a strand placed on the ranges

Lemma 14.13. A placed gadget from
the physical word of a word `U` of letters to one port of the shore `s`, whose table at the output colour `x` of the
shore is a nonzero multiple of `N x`, is a map placed on the ranges of `U` and of the strand `A_s`: its matrix at the
colour `x` and the assignment `i` of `U` is `N x` contracted with the coordinates of `U` at `i`
(`RangeMap.ofStrandOutput`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'} {T : ReplayTable K'} {fine : ℕ → List Bool}
  {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'} {current : ℕ → List R.PortCurrent} {letters : List ℕ}

/-- **A gadget onto a strand is placed on the ranges** (Lemma 14.13): a placed gadget from the physical
word of `U` to the strand `A_s`, a nonzero multiple of `N x` at the output colour `x` of the shore, is placed on the
ranges with the matrix `N x` contracted with the coordinates of `U`. -/
theorem RangeMap.ofStrandOutput (hc : RailCoords R ι T fine embed current letters) (hq : T.q = q) {U : Word}
    (hU : ∀ a ∈ U, a.1 ∈ letters) (s : Bool)
    (G : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) U).get
      (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).get
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) U))
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)])))
    (c : K') (hc0 : c ≠ 0) (N : Fin q → List (Fin q ⊕ Fin q) → K')
    (hG : ∀ (x : Fin q) yo yi, List.ofFn yo = [strandColour s x] → ι (G.table yo yi) = c * N x (List.ofFn yi)) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      U [(T.L.strand s, false)] (fun o i => ∑ yi : Fin (wordFine (tableRailFine T.L fine) U).length → (Fin q ⊕ Fin q),
        (if h : o.headD 0 < q then N ⟨o.headD 0, h⟩ (List.ofFn yi) else 0) *
          wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) U i (List.ofFn yi)) := by
  have hV : ∀ a ∈ [(T.L.strand s, false)], a.1 ∈ letters := by simpa using hc.strand s
  refine ((RangeMap.ofCompress G (RangeMap.projector hc.empty hc.currentLength hc.projection U hU)
    (RangeMap.projector hc.empty hc.currentLength hc.projection _ hV)).smul (inv_ne_zero hc0)).congr_valid
      fun o i vo vi => ?_
  obtain ⟨x, hx, rfl⟩ : ∃ x, x < q ∧ o = [x] := by
    rcases vo with _ | ⟨h1, _ | _⟩
    exact ⟨_, by rwa [T.dim_strand s, hq] at h1, rfl⟩
  have hfine : tableRailFine T.L fine (T.L.strand s) = [s] := tableRailFine_strand T.L fine hc.strandsApart s
  have hlen : (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).length = 1 := by
    simp [wordFine, orFine, hfine]
  have hone : ∀ yo : Fin (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).length → (Fin q ⊕ Fin q),
      List.ofFn yo = [yo ⟨0, by omega⟩] := fun yo => by
    apply List.ext_get (by simp [hlen])
    intro n h₁ _
    have hn : n = 0 := by simp [hlen] at h₁; omega
    subst hn
    simp
  have hread : ∀ yo : Fin (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).length → (Fin q ⊕ Fin q),
      wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false)] [x] (List.ofFn yo) =
        if List.ofFn yo = [strandColour s ⟨x, hx⟩] then 1 else 0 := fun yo => by
    rw [hone yo]
    simp only [wordEmbed, orEmbed, orFine, hfine, Bool.false_eq_true, ite_false, List.length_singleton,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, mul_one]
    rw [tableRailEmbed_strand_singleton hc.strandsApart, dite_eq_left hx]
    simp
  let yo₀ : Fin (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).length → (Fin q ⊕ Fin q) :=
    fun _ => strandColour s ⟨x, hx⟩
  have h₀ : List.ofFn yo₀ = [strandColour s ⟨x, hx⟩] := by rw [hone yo₀]
  unfold compress
  rw [Finset.sum_eq_single yo₀]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yi _ => ?_
    rw [hread yo₀, ite_eq_left h₀, star_one, one_mul, hG ⟨x, hx⟩ yo₀ yi h₀]
    split_ifs with hx'
    · field_simp
      exact mul_comm _ _
    · exact absurd hx hx'
  · intro yo _ hne
    have hn : List.ofFn yo ≠ [strandColour s ⟨x, hx⟩] := fun h => hne (List.ofFn_injective (h.trans h₀.symm))
    exact Finset.sum_eq_zero fun yi _ => by rw [hread yo, ite_eq_right hn, star_zero, zero_mul, zero_mul]
  · simp

/-- **A placed map onto a strand is placed on the ranges** (Theorem 14.1): the form of `RangeMap.ofStrandOutput` for a
placed map whose value at the output colour `x` of the shore is a nonzero multiple of `N x`. -/
theorem RangeMap.ofStrandPlaced (hc : RailCoords R ι T fine embed current letters) (hq : T.q = q) {U : Word}
    (hU : ∀ a ∈ U, a.1 ∈ letters) (s : Bool) {F : List (Fin q ⊕ Fin q) → List (Fin q ⊕ Fin q) → K'}
    (hP : PlacedMap R ι (wordFine (tableRailFine T.L fine) U) (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)])
      (wordCurrent R (tableRailCurrent R T.L current) U)
      (wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)]) F)
    (c : K') (hc0 : c ≠ 0) (N : Fin q → List (Fin q ⊕ Fin q) → K')
    (hF : ∀ (x : Fin q) (yi : Fin (wordFine (tableRailFine T.L fine) U).length → (Fin q ⊕ Fin q)),
      F [strandColour s x] (List.ofFn yi) = c * N x (List.ofFn yi)) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      U [(T.L.strand s, false)] (fun o i => ∑ yi : Fin (wordFine (tableRailFine T.L fine) U).length → (Fin q ⊕ Fin q),
        (if h : o.headD 0 < q then N ⟨o.headD 0, h⟩ (List.ofFn yi) else 0) *
          wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) U i (List.ofFn yi)) := by
  obtain ⟨G, c', hc', hG⟩ := hP
  exact RangeMap.ofStrandOutput hc hq hU s G (c' * c) (mul_ne_zero hc' hc0) N fun x yo yi h => by
    rw [hG, h, hF, mul_assoc]
