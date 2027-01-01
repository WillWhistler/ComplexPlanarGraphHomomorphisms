module

public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor
public import SymPlGH.Even.Direct.RecipeRunFlow

/-!
# The sides of a recipe at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

At a right lift `ρ` a list of words is read word by word, the last word ending at `ρ` and every word ending at the left
lift of the words after it (`sideDenL`). The carried positions of an untyped selected word agree with a selected word
of the typed datum off the summed letters (`SelAgreeL`) when its letters are the given untyped letters, the typed word
has as many letters, and the two have the same positions at every letter off the summed letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The permutation of a list of ports -/

section Perm

variable {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ)

/-- Lifting by the row permutation of a concatenation lifts by the two parts in order. -/
theorem permLift_rowPermL_append (qs qs' : List (ℕ × Bool)) (ρ : H) :
    permLift (rowPermL outP addr (qs ++ qs')) ρ =
      permLift (rowPermL outP addr qs) (permLift (rowPermL outP addr qs') ρ) := by
  simp only [permLift, rowPermL_append, mul_inv_rev, mul_assoc]

end Perm

/-! ## A list of words read at the lifts -/

section SideL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (P : DecoProgram)
  (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A list of words read word by word at a right lift**: every word in its orientation, its segments under
consecutive members, read from the left lift `pl λ q` of the word whose right end is at `λ`, the last word ending at
the right lift. -/
def sideDenL (ρ : H) : List (ℕ × Bool) → List AccTerm → (AccTerm → mr.M) → SelWord RT
  | [], _, _ => []
  | q :: qs, ms, ev =>
      mr.den P (pl (permLift (rowPermL outP id qs) ρ) q)
          ((segSel (R := R₀) (portSegsAt segs id q) (ms.take (portSegsAt segs id q).length)).map ev) ++
        sideDenL ρ qs (ms.drop (portSegsAt segs id q).length) ev

/-- **Two lists of words read at a right lift**: the first ending at the left lift of the second, under the first
members, the second under the rest. -/
theorem sideDenL_append (ev : AccTerm → mr.M) : ∀ (ρ : H) (qs qs' : List (ℕ × Bool)) (ms : List AccTerm),
    sideDenL mr P outP pl segs ρ (qs ++ qs') ms ev =
      sideDenL mr P outP pl segs (permLift (rowPermL outP id qs') ρ) qs
          (ms.take (qs.flatMap (portSegsAt segs id)).length) ev ++
        sideDenL mr P outP pl segs ρ qs' (ms.drop (qs.flatMap (portSegsAt segs id)).length) ev
  | ρ, [], qs', ms => by simp [sideDenL]
  | ρ, q :: qs, qs', ms => by
      simp only [List.cons_append, sideDenL, List.flatMap_cons, List.length_append, List.append_assoc]
      rw [sideDenL_append ev ρ qs qs' _, permLift_rowPermL_append, List.take_take,
        Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, Nat.add_sub_cancel_left, List.drop_drop]

end SideL

/-! ## Agreement off the summed letters at the lifts -/

section AgreeL

variable {R₀ RT : RecordDatum L} (sm : Fin R₀.letters → Bool)

/-- **An untyped selected word agrees with a typed one off the summed letters**: its letters are `u`, the typed word
has as many letters, and at every letter of `u` off the summed letters the two have the same position. -/
def SelAgreeL (u : List (Fin R₀.letters)) (σ : TSel R₀.readerCount) (τ : SelWord RT) : Prop :=
  TSel.letters σ = u ∧ τ.length = u.length ∧ ∀ i a, u[i]? = some a → sm a = false → σ.pos i = RT.posOf τ i

/-- Agreeing selections have the same length. -/
theorem SelAgreeL.length {u : List (Fin R₀.letters)} {σ : TSel R₀.readerCount} {τ : SelWord RT}
    (h : SelAgreeL sm u σ τ) : σ.length = τ.length := by
  rw [h.2.1, ← h.1]; simp [TSel.letters]

/-- Off the summed letters agreement is equality of positions. -/
theorem SelAgreeL.posOf_eq {u : List (Fin R₀.letters)} {σ : TSel R₀.readerCount} {τ : SelWord RT}
    (h : SelAgreeL sm u σ τ) (hn : ∀ a ∈ u, sm a = false) : TSel.pos σ = RT.posOf τ := by
  funext i
  cases hi : u[i]? with
  | some a => exact h.2.2 i a hi (hn a (List.mem_of_getElem? hi))
  | none =>
      have hu : u.length ≤ i := List.getElem?_eq_none_iff.mp hi
      have h1 : σ.length ≤ i := by rw [h.length]; rw [h.2.1]; exact hu
      have h2 : τ.length ≤ i := by rw [h.2.1]; exact hu
      simp [TSel.pos, RecordDatum.posOf, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- Agreement at the lifts is preserved by concatenation. -/
theorem SelAgreeL.append {u u' : List (Fin R₀.letters)} {σ σ' : TSel R₀.readerCount} {τ τ' : SelWord RT}
    (h : SelAgreeL sm u σ τ) (h' : SelAgreeL sm u' σ' τ') : SelAgreeL sm (u ++ u') (σ ++ σ') (τ ++ τ') := by
  have hσ : σ.length = u.length := by rw [← h.1]; simp [TSel.letters]
  refine ⟨by simp [TSel.letters, ← h.1, ← h'.1], by simp [h.2.1, h'.2.1], fun i a hi hs => ?_⟩
  by_cases hlt : i < u.length
  · rw [List.getElem?_append_left hlt] at hi
    have e1 : TSel.pos (σ ++ σ') i = TSel.pos σ i := by
      simp [TSel.pos, List.getElem?_append_left (by omega : i < σ.length)]
    have e2 : RT.posOf (τ ++ τ') i = RT.posOf τ i := by
      simp [RecordDatum.posOf, List.getElem?_append_left (by rw [h.2.1]; exact hlt : i < τ.length)]
    rw [e1, e2]; exact h.2.2 i a hi hs
  · have hge : u.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    have e1 : TSel.pos (σ ++ σ') i = TSel.pos σ' (i - u.length) := by
      simp [TSel.pos, List.getElem?_append_right (by omega : σ.length ≤ i), hσ]
    have e2 : RT.posOf (τ ++ τ') i = RT.posOf τ' (i - u.length) := by
      simp [RecordDatum.posOf, List.getElem?_append_right (by rw [h.2.1]; exact hge : τ.length ≤ i), h.2.1]
    rw [e1, e2]; exact h'.2.2 _ a hi hs

/-- Agreement on a concatenation splits into agreement on the two parts. -/
theorem SelAgreeL.split {u u' : List (Fin R₀.letters)} {σ : TSel R₀.readerCount} {τ : SelWord RT}
    (h : SelAgreeL sm (u ++ u') σ τ) :
    SelAgreeL sm u (σ.take u.length) (τ.take u.length) ∧ SelAgreeL sm u' (σ.drop u.length) (τ.drop u.length) := by
  obtain ⟨hl, hτ, hp⟩ := h
  have hσ : σ.length = u.length + u'.length := by
    have := congrArg List.length hl; simpa [TSel.letters] using this
  have e1 : TSel.letters (σ.take u.length) = u := by
    change (σ.take u.length).map Sigma.fst = u
    rw [List.map_take]
    change (TSel.letters σ).take u.length = u
    rw [hl, List.take_left' rfl]
  have e2 : TSel.letters (σ.drop u.length) = u' := by
    change (σ.drop u.length).map Sigma.fst = u'
    rw [List.map_drop]
    change (TSel.letters σ).drop u.length = u'
    rw [hl, List.drop_left' rfl]
  refine ⟨⟨e1, by simp [hτ], fun i a hi hs => ?_⟩, ⟨e2, by simp [hτ], fun i a hi hs => ?_⟩⟩
  · have hlt : i < u.length := (List.getElem?_eq_some_iff.mp hi).1
    have := hp i a (by rw [List.getElem?_append_left hlt]; exact hi) hs
    simpa [TSel.pos, RecordDatum.posOf, List.getElem?_take, hlt] using this
  · have := hp (u.length + i) a (by rw [List.getElem?_append_right (by omega)]; simpa using hi) hs
    simpa [TSel.pos, RecordDatum.posOf, List.getElem?_drop] using this

end AgreeL

end SymPlGH.Record.Direct
