module

public import SymPlGH.Even.Direct.Replay.ReplayLiveRot
public import SymPlGH.Even.Direct.Replay.ReplayOracleLift

/-!
# The cap of a live state

Lemmas 14.23 and 14.34. At the cap of the two ends of a ribbon, a compatible
turn tuple reads the two ports diagonally: the letter `k` of the first port carries the position of the mirrored
letter of the second. The decorated words of the paired runs are diagonal too, once the frames of the entering runs
take the members of their partners. The two letters of a pair carry opposite flags and one rank, so the entering
letters of rank `m` follow from the leaving letters of rank `m`, and those from the entering letters of rank below
`m`: by induction on the rank all entering letters of the state agree (`enterLt_of_cap`), and the cap keeps the live
invariant (`liveOK_capNodeW`). Then all letters of the two capped ports agree, so the two runs of every pair give the
letters of their segment one slot: a read entry of the cap holds as the entry it repeats.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Two blocks of tags mirrored with opposite flags make the first `2L` tags of a row mirrored. -/
theorem tags_mirror_append (T₀ T₁ Tr : List (Bool × ℕ)) {Lw : ℕ} (h₀ : T₀.length = Lw) (h₁ : T₁.length = Lw)
    (hm : ∀ k < Lw, T₀.getD k (false, 0) = (!(T₁.getD (Lw - 1 - k) (false, 0)).1, (T₁.getD (Lw - 1 - k) (false, 0)).2))
    (k : ℕ) (hk : k < Lw + Lw) :
    (T₀ ++ (T₁ ++ Tr))[Lw + Lw - 1 - k]'(by simp; omega) =
      (!((T₀ ++ (T₁ ++ Tr))[k]'(by simp; omega)).1, ((T₀ ++ (T₁ ++ Tr))[k]'(by simp; omega)).2) := by
  rw [← List.getD_eq_getElem _ (false, 0), ← List.getD_eq_getElem _ (false, 0)]
  by_cases hk1 : k < Lw
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega), hm k hk1, Bool.not_not, show Lw + Lw - 1 - k - T₀.length = Lw - 1 - k by
        omega]
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega), hm _ (by omega), show Lw - 1 - (Lw + Lw - 1 - k) = k - T₀.length by omega]

/-! ## The letters of a run -/

/-- The block of a position in a concatenation of blocks of the given lengths, and its place in the block. -/
def blockOf : List ℕ → ℕ → ℕ × ℕ
  | [], k => (0, k)
  | l :: ls, k => if k < l then (0, k) else ((blockOf ls (k - l)).1 + 1, (blockOf ls (k - l)).2)

/-- **A position of a concatenation of blocks** is the place of its block in the block. -/
theorem flatten_zipWith_getElem? {α β γ : Type} (f : α → β → List γ) (len : α → ℕ)
    (hlen : ∀ a b, (f a b).length = len a) (dA : α) (dB : β) :
    ∀ (L : List α) (M : List β) (k : ℕ), L.length ≤ M.length → k < (L.map len).sum →
      (blockOf (L.map len) k).1 < L.length ∧
      (List.zipWith f L M).flatten[k]? =
        (f (L.getD (blockOf (L.map len) k).1 dA) (M.getD (blockOf (L.map len) k).1 dB))[(blockOf (L.map len) k).2]?
  | [], _, k, _, hk => by simp at hk
  | _ :: _, [], _, h, _ => by simp at h
  | a :: L, b :: M, k, h, hk => by
      simp only [List.map_cons, List.sum_cons] at hk
      by_cases hka : k < len a
      · simp only [List.map_cons, blockOf, hka, ↓reduceIte, List.length_cons, List.getD_cons_zero,
          List.zipWith_cons_cons, List.flatten_cons]
        exact ⟨by omega, List.getElem?_append_left (by rw [hlen]; exact hka)⟩
      · have ih := flatten_zipWith_getElem? f len hlen dA dB L M (k - len a) (by simpa using h) (by omega)
        simp only [List.map_cons, blockOf, hka, ↓reduceIte, List.length_cons, List.getD_cons_succ,
          List.zipWith_cons_cons, List.flatten_cons]
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        exact ih.2

/-- Flattening a zip of lists of prescribed lengths gives the total of the lengths. -/
theorem length_flatten_zipWith_eq {α β γ : Type} (f : α → β → List γ) (len : α → ℕ)
    (hlen : ∀ a b, (f a b).length = len a) :
    ∀ (L : List α) (M : List β), L.length ≤ M.length → (List.zipWith f L M).flatten.length = (L.map len).sum
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: L, b :: M, h => by
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, hlen, List.map_cons, List.sum_cons,
        length_flatten_zipWith_eq f len hlen L M (by simpa using h)]

section CapStep

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (e0 : ℕ)
  (addr : ℕ → ℕ) {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

end CapStep

end SymPlGH.Record.Direct
