module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnCupTA
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCapChain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCoord

/-!
# Slices of the turn tuples along a forest (Section 14.10; proof of Lemma 14.23)

The accumulated agreement of a forest, read on a
slice of a turn tuple, passes from one family of agreements to another when the agreement of every tree passes on the
slice of its tree (`accTA_transfer`), the trees lying in the tuple in the order of the accumulated forest. A forest
nested on the left after an equality tensor of three legs without turn slots has the turn slots of its trees
(`nTurns_pubForest`), and the links between its turn slots holding at a tuple, so do those of every tree, on the slice
of that tree (`closedTurns_pubForest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Acc

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ}
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (X' : CompressedExpansion R₀.signature) (ws' : WordProgram)
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])

/-- The turn slots of the trees of a list. -/
def sumTurnsL (Ls : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop))) : ℕ :=
  (Ls.map fun q => nTurns X ws letterCup q.1).sum

theorem sumTurnsL_cons (p : CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop))
    (Ls : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop))) :
    sumTurnsL X ws letterCup (p :: Ls) = nTurns X ws letterCup p.1 + sumTurnsL X ws letterCup Ls := by
  simp [sumTurnsL]

/-- **The accumulated agreement passes from one family of agreements to another** on a slice of a turn tuple, when the
agreement of every tree and of the accumulated tree passes on the slice of that tree; the trees of the list lie in the
tuple in the opposite order, before the accumulated tree. -/
theorem accTA_transfer (dp : CExpr R₀.signature) (tR : List (Fin d)) (o : ℕ) :
    ∀ (Ls Ls₂ : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop)))
      (F e : CExpr R₀.signature) (A A₂ : List (Fin d) → List (Fin d) → Prop),
      (Ls₂.map fun q => (q.1, q.2.1)) = (Ls.map fun q => (q.1, q.2.1)) →
      (∀ u, A₂ ((tR.drop (o + sumTurnsL X ws letterCup Ls)).take (nTurns X ws letterCup F)) u →
        A ((tR.drop (o + sumTurnsL X ws letterCup Ls)).take (nTurns X ws letterCup F)) u) →
      (∀ (i : ℕ) (hi : i < Ls.length) (hi₂ : i < Ls₂.length) (u : List (Fin d)),
        Ls₂[i].2.2 ((tR.drop (o + sumTurnsL X ws letterCup (Ls.drop (i + 1)))).take (nTurns X ws letterCup Ls[i].1)) u →
        Ls[i].2.2 ((tR.drop (o + sumTurnsL X ws letterCup (Ls.drop (i + 1)))).take (nTurns X ws letterCup Ls[i].1)) u) →
      ∀ u, accTA X ws letterCup X' ws' letterCup' (.identity (0, false)) dp Ls₂ F e A₂
          ((tR.drop o).take (sumTurnsL X ws letterCup Ls + nTurns X ws letterCup F)) u →
        accTA X ws letterCup X' ws' letterCup' (.identity (0, false)) dp Ls F e A
          ((tR.drop o).take (sumTurnsL X ws letterCup Ls + nTurns X ws letterCup F)) u
  | [], Ls₂, F, e, A, A₂, hm, hA, _, u, h => by
      have : Ls₂ = [] := by simpa using hm
      subst this
      simp only [accTA, sumTurnsL, List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_add] at h hA ⊢
      exact hA u h
  | p :: rest, Ls₂, F, e, A, A₂, hm, hA, hL, u, h => by
      obtain ⟨p₂, rest₂, rfl⟩ : ∃ p₂ rest₂, Ls₂ = p₂ :: rest₂ := by
        cases Ls₂ with
        | nil => simp at hm
        | cons p₂ rest₂ => exact ⟨p₂, rest₂, rfl⟩
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
      obtain ⟨⟨h1, h2⟩, hm'⟩ := hm
      obtain ⟨F₂, e₂, T₂⟩ := p₂
      obtain ⟨Fp, ep, Tp⟩ := p
      simp only at h1 h2
      subst h1 h2
      simp only [accTA] at h ⊢
      have hnF : nTurns X ws letterCup (.comp (.identity (0, false)) (.tensor F₂ F)) =
          nTurns X ws letterCup F₂ + nTurns X ws letterCup F := by
        simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
          SymPlGH.Evaluation.Odd.Record.nTurns_identity]; omega
      have hlen : sumTurnsL X ws letterCup ((F₂, e₂, Tp) :: rest) + nTurns X ws letterCup F =
          sumTurnsL X ws letterCup rest + nTurns X ws letterCup (.comp (.identity (0, false)) (.tensor F₂ F)) := by
        rw [sumTurnsL_cons, hnF]; simp only; omega
      rw [hlen] at h ⊢
      refine accTA_transfer dp tR o rest rest₂ _ _ _ _ hm' ?_ (fun i hi hi₂ u' hu => hL (i + 1) (by simp; omega)
        (by simp; omega) u' (by simpa using hu)) u h
      intro u' ⟨hp, hA'⟩
      rw [hnF] at hp hA' ⊢
      refine ⟨?_, ?_⟩
      · have e0 := slice_slice tR (o + sumTurnsL X ws letterCup rest) (nTurns X ws letterCup F₂ + nTurns X ws letterCup F) 0
          (nTurns X ws letterCup F₂) (by omega)
        simp only [SymPlGH.Evaluation.Odd.Record.nTurns_identity, Nat.add_zero] at e0 hp ⊢
        rw [e0] at hp ⊢
        have := hL 0 (by simp) (by simp) _ (by simpa using hp)
        simpa using this
      · have e1 := slice_slice tR (o + sumTurnsL X ws letterCup rest) (nTurns X ws letterCup F₂ + nTurns X ws letterCup F)
          (nTurns X ws letterCup F₂) (nTurns X ws letterCup F) (by omega)
        simp only [SymPlGH.Evaluation.Odd.Record.nTurns_identity, Nat.zero_add] at e1 hA' ⊢
        rw [e1] at hA' ⊢
        have e2 : o + sumTurnsL X ws letterCup rest + nTurns X ws letterCup F₂ =
            o + sumTurnsL X ws letterCup ((F₂, e₂, Tp) :: rest) := by
          rw [sumTurnsL_cons]; simp only; omega
        rw [e2] at hA' ⊢
        exact hA _ hA'

end Acc

section Forest

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin R₀.signature.coupons → Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)} {y : List (Fin d)}

/-- **A forest nested on the left has the turn slots of its trees** when its equality tensor has none. -/
theorem nTurns_pubForest (dupC : CExpr R₀.signature) (hD : nTurns X ws letterCup dupC = 0) :
    ∀ (Fs : List (CExpr R₀.signature)) (F : CExpr R₀.signature),
      nTurns X ws letterCup (pubForest dupC F Fs) = (Fs.map (nTurns X ws letterCup)).sum + nTurns X ws letterCup F
  | [], F => by simp [pubForest]
  | G :: rest, F => by
      simp only [pubForest, SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
        hD, nTurns_pubForest dupC hD rest G, List.map_cons, List.sum_cons]
      omega

/-- **The links between the turn slots of the trees of a forest hold** at a tuple where those of the forest nested on
the left hold, every tree on its slice: the trees of the list lie in the opposite order, before the first tree. -/
theorem closedTurns_pubForest (dupC : CExpr R₀.signature) (hD : nTurns X ws letterCup dupC = 0) (t : List (Fin d)) :
    ∀ (Fs : List (CExpr R₀.signature)) (F : CExpr R₀.signature) (ρ : H) (vb tb : ℕ),
      ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ (pubForest dupC F Fs) vb tb y t →
      (∃ (ρ' : H) (vb' : ℕ), ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ' F vb'
        (tb + (Fs.map (nTurns X ws letterCup)).sum) y t) ∧
      ∀ (i : ℕ) (hi : i < Fs.length), ∃ (ρ' : H) (vb' : ℕ),
        ClosedTurns T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ' Fs[i] vb'
          (tb + ((Fs.drop (i + 1)).map (nTurns X ws letterCup)).sum) y t
  | [], F, ρ, vb, tb, h => ⟨⟨ρ, vb, by simpa [pubForest] using h⟩, fun i hi => absurd hi (by simp)⟩
  | G :: rest, F, ρ, vb, tb, h => by
      have h1 := closedTurns_comp_right h
      rw [hD, Nat.add_zero] at h1
      have hl := closedTurns_tensor_left h1
      have hr := closedTurns_tensor_right h1
      obtain ⟨⟨ρ1, vb1, hG⟩, hrest⟩ := closedTurns_pubForest dupC hD t rest G _ _ _ hl
      refine ⟨?_, fun i hi => ?_⟩
      · have e : tb + nTurns X ws letterCup (pubForest dupC G rest) =
            tb + ((G :: rest).map (nTurns X ws letterCup)).sum := by
          rw [nTurns_pubForest dupC hD rest G]; simp only [List.map_cons, List.sum_cons]; omega
        exact ⟨_, _, e ▸ hr⟩
      · cases i with
        | zero => exact ⟨ρ1, vb1, by simpa using hG⟩
        | succ i =>
            obtain ⟨ρ2, vb2, h2⟩ := hrest i (by simp at hi; omega)
            exact ⟨ρ2, vb2, by simpa using h2⟩

end Forest

end SymPlGH.Paper.Section14Record
