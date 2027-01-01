module

public import SymPlGH.Paper.Section14PlusDiscNodeChildExact

/-!
# The inner image of a construction with a local tensor and two discs (Section 14.10, Lemma 14.47)

The disc of an equality tensor of a detached tree is a construction (C1) with its local tensor in its port and the
discs of the further subtrees and of the first (`eqDisc`). After cups placed inside its front, it is the same local
tensor followed by the two discs with their own histories, the places of the front moved by the two maps side by side,
the entries of each disc under its path (`DiscInnerE.twoS`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

theorem front_twoS (q : List W) (l : Term W A) (a b : Disc W A) :
    ((Disc.local q (some l) (.disc a (.disc b .nil))).front K).length =
      (a.front K).length + (b.front K).length := by
  simp [Disc.front, Body.front]

/-- **The inner image of a construction (C1) with a local tensor in its port and two discs**: the same local tensor
and the two discs with their own histories, the places of the front moved by the two maps side by side, the entries of
each disc under its path. -/
theorem DiscInnerE.twoS {q : List W} {l : Term W A} {da db : Disc W A} {E Ea0 Eb0 : 𝓔}
    (hua : ∀ e ∈ Ea0, UnderE [Step.compR, Step.tens_l] e E)
    (hub : ∀ e ∈ Eb0, UnderE [Step.compR, Step.tens_r, Step.tens_l] e E) :
    ∀ {G : Disc W A} {EG : 𝓔} {τ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.local q (some l) (.disc da (.disc db .nil))) E G EG τ →
      ∃ Fa Fb τa τb Ea Eb, G = .local q (some l) (.disc Fa (.disc Fb .nil)) ∧
        DiscInsE K isDisc splitAt cutAt da Ea0 Fa Ea τa ∧ DiscInsE K isDisc splitAt cutAt db Eb0 Fb Eb τb ∧
        (∀ j, τ j = tensorσ (da.front K).length (Fa.front K).length τa τb j) ∧
        (∀ e ∈ Ea, UnderE [Step.compR, Step.tens_l] e EG) ∧
        (∀ e ∈ Eb, UnderE [Step.compR, Step.tens_r, Step.tens_l] e EG)
  | _, _, _, .refl _ _ =>
      ⟨da, db, id, id, Ea0, Eb0, rfl, .refl _ _, .refl _ _, fun j => by simp [tensorσ]; omega, hua, hub⟩
  | _, _, _, .cup n X k hi hp h0 hn hX => by
      obtain ⟨Fa, Fb, τa, τb, Ea, Eb, rfl, hA, hB, hτ, hEa, hEb⟩ := DiscInnerE.twoS hua hub hi
      have h1 : ¬ ((Disc.local q (some l) (.disc Fa (.disc Fb .nil))).front K).length ≤ n := Nat.not_le.mpr hn
      rw [front_twoS] at hn
      have hpb : Body.Placeable K (.disc Fa (.disc Fb .nil)) n := by
        simp only [Disc.Placeable] at hp
        rcases hp with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      simp only [Body.Placeable] at hpb
      by_cases hle : n ≤ (Fa.front K).length
      · have hpa : Fa.Placeable K n := by
          rcases hpb with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · omega
        have hr : InsRoute K (.local q (some l) (.disc Fa (.disc Fb .nil))) n [Step.compR, Step.tens_l] Fa n :=
          .localS h0 h1 (.disc hle .here)
        have hmiss : InsMiss K (.local q (some l) (.disc Fa (.disc Fb .nil))) n X
            [Step.compR, Step.tens_r, Step.tens_l] Fb := by
          rcases (FamDiscAt.bodyL (p := q) (l := l) (.discR (d := Fa) (.disc (r := .nil) (.self (d := Fb))))).route_or_miss
              (K := K) n X with ⟨m, hr'⟩ | hm
          · cases hr' with
            | localS _ _ hb => cases hb with
              | discR hc _ => exact absurd hle hc
          · exact hm
        have hT : Disc.insT K (.local q (some l) (.disc Fa (.disc Fb .nil))) n X
            [Step.compR, Step.tens_r, Step.tens_l] = [Step.compR, Step.tens_r, Step.tens_l] := by
          simp [Disc.insT, Body.insT, h0, h1, hle]
        refine ⟨Fa.insertCup K n X, Fb, insShift n (2 * X.length) ∘ τa, τb,
          insEL K isDisc splitAt cutAt Fa n X k Ea, Eb, ?_, .cup n X k hA hpa hle hX, hB, ?_,
          hr.under X k hEa, ?_⟩
        · simp [Disc.insertCup, Body.insertCup, h0, h1, hle]
        · intro j
          rw [Function.comp_apply, hτ j, len_front_insertCup Fa n X hpa hle]
          unfold tensorσ
          split
          · rfl
          · simp only [insShift]; split_ifs <;> omega
        · have := hmiss.under (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) k hEb
          rwa [hT] at this
      · have hlt : (Fa.front K).length < n := Nat.lt_of_not_le hle
        have hle' : n - (Fa.front K).length ≤ (Fb.front K).length := by omega
        have hpb' : Fb.Placeable K (n - (Fa.front K).length) := by
          rcases hpb with ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · rcases h with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
        have hr : InsRoute K (.local q (some l) (.disc Fa (.disc Fb .nil))) n
            [Step.compR, Step.tens_r, Step.tens_l] Fb (n - (Fa.front K).length) :=
          .localS h0 h1 (.discR hle (.disc hle' .here))
        have hmiss : InsMiss K (.local q (some l) (.disc Fa (.disc Fb .nil))) n X [Step.compR, Step.tens_l] Fa := by
          rcases (FamDiscAt.bodyL (p := q) (l := l) (.disc (r := .disc Fb .nil) (.self (d := Fa)))).route_or_miss
              (K := K) n X with ⟨m, hr'⟩ | hm
          · cases hr' with
            | localS _ _ hb => cases hb with
              | disc hc _ => exact absurd hc hle
          · exact hm
        have hT : Disc.insT K (.local q (some l) (.disc Fa (.disc Fb .nil))) n X [Step.compR, Step.tens_l] =
            [Step.compR, Step.tens_l] := by
          simp [Disc.insT, Body.insT, h0, h1, hle]
        refine ⟨Fa, Fb.insertCup K (n - (Fa.front K).length) X, τa,
          insShift (n - (Fa.front K).length) (2 * X.length) ∘ τb, Ea,
          insEL K isDisc splitAt cutAt Fb (n - (Fa.front K).length) X k Eb, ?_, hA,
          .cup _ X k hB hpb' hle' hX, ?_, ?_, hr.under X k hEb⟩
        · simp [Disc.insertCup, Body.insertCup, h0, h1, hle, hle']
        · intro j
          rw [Function.comp_apply, hτ j]
          unfold tensorσ
          split
          · rename_i hj
            have hs := (hA.toAt.slot hj).1
            simp only [insShift]; split_ifs <;> omega
          · simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        · have := hmiss.under (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) k hEa
          rwa [hT] at this

end SymPlGH.Paper.Section14Composite
