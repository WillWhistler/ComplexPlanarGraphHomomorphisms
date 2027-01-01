module

public import SymPlGH.Paper.Section14PlusGateChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigPub

/-!
# The bands of a subexpression and their moves (Lemmas 14.36 and 14.47)

A chain of letters of the text carrying a known move (`WireMove`), and the statement `WireBands` that the bands inside
a subexpression are bands of the root with their moves evaluated at the right lift of the subexpression: it holds at
the root (`WireBands.root`) and passes to both sides of a composite and of a tensor product (`WireBands.comp_left`,
`WireBands.comp_right`, `WireBands.tensor_left`, `WireBands.tensor_right`).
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

/-- A chain in the original text carrying a known move. -/
def WireMove (a b : ℕ × ℕ) (π : Equiv.Perm ℕ) : Prop :=
  ∃ s, LetterChainOK ws passes c a s b ∧ chainTransport T code act inProgram outP X ws ρ c y s = π

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c y
local notation "𝐦" => compMoves T code act inProgram outP X ws
local notation "𝐬" => srcMoves T code act inProgram outP X ws

/-- The bands inside a subexpression are bands of the root, with their lists
of moves evaluated at the right lift of that subexpression. -/
def WireBands (l : H) (u : CExpr R₀.signature) (o vb : ℕ) : Prop :=
  ∀ i A B, (compPairs ws u o)[i]? = some (A, B) → ∀ k a b, A[k]? = some a → B[k]? = some b →
    𝐰 a b (movesPerm (((𝐦 l u vb y).getD i (fun _ => [])) k))

local notation "𝐛" => WireBands T code act inProgram outP X ws passes ρ c y

theorem WireBands.root : 𝐛 ρ c 0 0 := by
  intro i A B hi k a b ha hb
  refine ⟨[(.band i k, true)], ⟨b, ⟨A, B, hi, ha, hb⟩, rfl⟩, ?_⟩
  simp only [chainTransport, stepPerm, ↓reduceIte, stepMoves, bandMoves, one_mul]

variable {T code act inProgram outP X ws passes ρ c y}

theorem WireMove.refl (a : ℕ × ℕ) : 𝐰 a a 1 := ⟨[], rfl, rfl⟩

theorem WireMove.trans {a b e : ℕ × ℕ} {π τ : Equiv.Perm ℕ}
    (h : 𝐰 a b π) (h' : 𝐰 b e τ) : 𝐰 a e (τ * π) := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s ++ t, letterChainOK_cat ws passes c _ _ _ _ _ hs ht,
    chainTransport_cat T code act inProgram outP X ws ρ c y s t⟩

variable {f g : CExpr R₀.signature} {l : H} {o vb : ℕ}

theorem WireBands.here (h : 𝐛 l (.comp f g) o vb) {k : ℕ} {a b : ℕ × ℕ}
    (ha : ((runTgt ws f o).map Prod.fst)[k]? = some a)
    (hb : ((runSrc ws g (o + leafCount f)).map Prod.fst)[k]? = some b) :
    𝐰 a b (movesPerm (𝐬 l g (vb + nVars f) y k)) := by
  have h₁ := h 0 _ _ (by rw [compPairs]; rfl) k a b ha hb
  simpa only [compMoves, List.getD_cons_zero] using h₁

theorem WireBands.free (h : 𝐛 l (.comp f g) o vb) (hactOne : ∀ t, act t 1 = 1)
    (hfree : OccFree g = true) {k : ℕ} {a b : ℕ × ℕ}
    (ha : ((runTgt ws f o).map Prod.fst)[k]? = some a)
    (hb : ((runSrc ws g (o + leafCount f)).map Prod.fst)[k]? = some b) : 𝐰 a b 1 := by
  rw [← movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne g hfree l (vb + nVars f) y k]
  exact h.here ha hb


theorem WireBands.comp_left (h : 𝐛 l (.comp f g) o vb) :
    𝐛 l f o vb := by
  intro i A B hi k a b ha hb
  have ht := (List.getElem?_eq_some_iff.mp hi).choose
  have hi' : (compPairs ws (.comp f g) o)[i + 1]? = some (A, B) := by
    rw [compPairs, List.getElem?_cons_succ, List.getElem?_append_left ht]
    exact hi
  have h₁ := h _ _ _ hi' k a b ha hb
  have hL := length_compMoves T code act inProgram outP X ws l f vb y o
  rw [compMoves, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)] at h₁
  exact h₁

theorem WireBands.comp_right (h : 𝐛 l (.comp f g) o vb) :
    𝐛 l g (o + leafCount f) (vb + nVars f) := by
  intro i A B hi k a b ha hb
  have hi' : (compPairs ws (.comp f g) o)[((compPairs ws f o).length + i) + 1]? = some (A, B) := by
    rw [compPairs, List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hi
  have h₁ := h _ _ _ hi' k a b ha hb
  have hL := length_compMoves T code act inProgram outP X ws l f vb y o
  rw [compMoves, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), hL, Nat.add_sub_cancel_left] at h₁
  exact h₁

theorem WireBands.tensor_left (h : 𝐛 l (.tensor f g) o vb) :
    𝐛 (permLift (outP g) l) f o vb := by
  intro i A B hi k a b ha hb
  have ht := (List.getElem?_eq_some_iff.mp hi).choose
  have hi' : (compPairs ws (.tensor f g) o)[i]? = some (A, B) := by
    rw [compPairs, List.getElem?_append_left ht]
    exact hi
  have h₁ := h _ _ _ hi' k a b ha hb
  have hL := length_compMoves T code act inProgram outP X ws (permLift (outP g) l) f vb y o
  rw [compMoves, List.getD_append _ _ _ _ (by omega)] at h₁
  exact h₁

theorem WireBands.tensor_right (h : 𝐛 l (.tensor f g) o vb) :
    𝐛 l g (o + leafCount f) (vb + nVars f) := by
  intro i A B hi k a b ha hb
  have hi' : (compPairs ws (.tensor f g) o)[((compPairs ws f o).length + i)]? = some (A, B) := by
    rw [compPairs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hi
  have h₁ := h _ _ _ hi' k a b ha hb
  have hL := length_compMoves T code act inProgram outP X ws (permLift (outP g) l) f vb y o
  rw [compMoves, List.getD_append_right _ _ _ _ (by omega), hL, Nat.add_sub_cancel_left] at h₁
  exact h₁

end SymPlGH.Paper.Section14Record
