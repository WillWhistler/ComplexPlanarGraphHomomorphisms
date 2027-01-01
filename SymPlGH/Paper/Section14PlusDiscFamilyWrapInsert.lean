module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedBase

/-!
# The turn coordinates inserted by an enclosing pairing (Lemma 14.36)

A letter feeds a turn at a front coordinate when it reaches it with no change of number (`FeedsTurn`); passing an
enclosing pairing to the front of the child inserts exactly the turn coordinates of the pairing, and both pieces of
the front outside it pass unchanged (`WireBands.insert`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))


set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X ws passes ρ c y

/-- A letter reaches the turn at a front coordinate with no change of number.
The endpoint relation records the turn and its carrier. -/
def FeedsTurn (turn : ℕ × ℕ → ℕ → Prop) (a : ℕ × ℕ) (j : ℕ) : Prop :=
  ∃ b, 𝐰 a b 1 ∧ turn b j

variable {T code act inProgram outP X ws passes ρ c y}
  {turn : ℕ × ℕ → ℕ → Prop} {f g : CExpr R₀.signature} {l : H} {o vb : ℕ}
local notation "𝐞" => FeedsTurn T code act inProgram outP X ws passes ρ c y turn

theorem FeedsTurn.before {a b : ℕ × ℕ} {j : ℕ} (hb : 𝐞 b j) (ha : 𝐰 a b 1) : 𝐞 a j := by
  obtain ⟨x, hx, hm⟩ := hb
  exact ⟨x, by simpa only [mul_one] using ha.trans hx, hm⟩

theorem FeedsTurn.along {a b : ℕ × ℕ} {π : Equiv.Perm ℕ} {j : ℕ} (hb : 𝐞 b j) (ha : 𝐰 a b π) :
    ∃ x, 𝐰 a x π ∧ turn x j := by
  obtain ⟨x, hx, hm⟩ := hb
  exact ⟨x, by simpa only [one_mul] using ha.trans hx, hm⟩

private def Accepts (P : ℕ × ℕ → ℕ → Prop) (ls : List (ℕ × ℕ)) (fr : List ℕ) : Prop :=
  ∀ i x, ls[i]? = some x → P x (fr.getD i 0)

private theorem accepts_append {P : ℕ × ℕ → ℕ → Prop} {L R : List (ℕ × ℕ)} {a b : List ℕ}
    (he : L.length = a.length) : Accepts P (L ++ R) (a ++ b) ↔ Accepts P L a ∧ Accepts P R b := by
  constructor
  · intro h
    constructor
    · intro i x hi
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      have t := h i x (by rw [List.getElem?_append_left hlt]; exact hi)
      rwa [List.getD_append _ _ _ _ (he ▸ hlt)] at t
    · intro i x hi
      have t := h (L.length + i) x (by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi)
      rwa [List.getD_append_right _ _ _ _ (by omega), he, Nat.add_sub_cancel_left] at t
  · rintro ⟨h, g⟩ i x hi
    by_cases hi' : i < L.length
    · rw [List.getElem?_append_left hi'] at hi
      rw [List.getD_append _ _ _ _ (by omega)]
      exact h _ x hi
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getD_append_right _ _ _ _ (by omega), ← he]
      exact g _ x hi

private theorem feedInsert {P Q : ℕ × ℕ → ℕ → Prop} (hPQ : ∀ x j, Q x j → P x j)
    {L M R : List (ℕ × ℕ)} {fr cs : List ℕ} (hL : L.length ≤ fr.length) (hM : M.length = cs.length)
    (h : Accepts P (L ++ R) fr) (hc : Accepts Q M cs) :
    Accepts P (L ++ (M ++ R)) (pairFront L.length fr cs) := by
  have he : L.length = (fr.take L.length).length := by rw [List.length_take, min_eq_left hL]
  have h' := (accepts_append (R := R) (b := fr.drop L.length) (P := P) he).mp
    (by rwa [List.take_append_drop])
  exact (accepts_append he).mpr ⟨h'.1, (accepts_append hM).mpr ⟨fun i x hi => hPQ _ _ (hc i x hi), h'.2⟩⟩

/-- Passing an enclosing pairing to the child front inserts precisely the turn
coordinates of the pairing. Both pieces of the old front propagate unchanged. -/
theorem WireBands.insert (h : 𝐛 l (.comp f g) o vb) (hactOne : ∀ t, act t 1 = 1)
    (hfree : OccFree g = true) {L M R : List (ℕ × ℕ)} {fr cs : List ℕ}
    (hs : (runSrc ws g (o + leafCount f)).map Prod.fst = L ++ (M ++ R))
    (ht : (runTgt ws g (o + leafCount f)).map Prod.fst = L ++ R)
    (hlen : (runTgt ws f o).length = (runSrc ws g (o + leafCount f)).length)
    (hL : L.length ≤ fr.length) (hM : M.length = cs.length)
    (hc : ∀ i x, M[i]? = some x → turn x (cs.getD i 0))
    (ha : FrontFeeds ws (𝐞) (.comp f g) o fr) :
    FrontFeeds ws (𝐞) f o (pairFront L.length fr cs) := by
  have hb : Accepts (𝐞) (L ++ R) fr := by rw [← ht]; exact ha.comp_right
  have he := feedInsert (Q := turn) (fun x j hx => ⟨x, WireMove.refl x, hx⟩) hL hM hb hc
  intro i x hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.length_map, hlen, ← List.length_map (f := Prod.fst), hs] at hlt
  exact (he i _ (List.getElem?_eq_getElem hlt)).before (h.free hactOne hfree hi (by
    rw [hs]; exact List.getElem?_eq_getElem hlt))

end SymPlGH.Paper.Section14Record
