module

public import SymPlGH.Paper.Section14PlusDiscNodeChildExact

/-!
# The disc inside a pairing after the cups placed later (Section 14.10, Lemma 14.47)

A cup placed inside the front `L R` of a pairing of the parts `Y Y^∨` of the front `L Y Y^∨ R` of a disc goes into the
disc: in `L` at its place, in `R` past the paired parts. So the inner image of a pairing is the pairing of the disc with
its own history (`DiscInnerE.pairL`): the places of `L` keep their images, the paired parts move by the letters of the
cups placed in `L`, and the places of `R` keep their images past the paired parts.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

/-- **The inner image of a pairing**: the pairing of the disc with its own history, the parts `L` and `R` of the front
with the cups placed in them; the map `τd` of the places of the disc sends the places of `L` as `τ` does, moves the
paired parts by the letters of the cups placed in `L`, and sends the places of `R` as `τ` does, past the paired parts. -/
theorem DiscInnerE.pairL {d : Disc W A} {L Y R : List W} {pp : A} {E Ea0 : 𝓔}
    (hv : (Disc.pairing d L Y R pp).Valid K) (hu : ∀ e ∈ Ea0, UnderE [Step.compL] e E) :
    ∀ {G : Disc W A} {EG : 𝓔} {τ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.pairing d L Y R pp) E G EG τ →
      ∃ (D : Disc W A) (L' R' : List W) (τd : ℕ → ℕ) (Ea : 𝓔), G = .pairing D L' Y R' pp ∧
        DiscInsE K isDisc splitAt cutAt d Ea0 D Ea τd ∧ L.length ≤ L'.length ∧
        (∀ j < L.length, τ j < L'.length) ∧ (∀ j, L.length ≤ j → L'.length ≤ τ j) ∧
        (∀ j < L.length, τd j = τ j) ∧
        (∀ j, L.length ≤ j → j < L.length + 2 * Y.length → τd j = j + (L'.length - L.length)) ∧
        (∀ j, L.length + 2 * Y.length ≤ j → τd j = τ (j - 2 * Y.length) + 2 * Y.length) ∧
        ∀ e ∈ Ea, UnderE [Step.compL] e EG
  | _, _, _, .refl _ _ => by
      refine ⟨d, L, R, id, Ea0, rfl, .refl _ _, le_rfl, fun j hj => hj, fun j hj => hj, fun _ _ => rfl,
        fun j _ _ => by simp, fun j hj => by simp; omega, hu⟩
  | _, _, _, .cup n X k hi hp h0 hn hX => by
      have hv' := hi.toE.toAt.valid hv
      obtain ⟨D, L', R', τd, Ea, rfl, hD, hLL, hτL, hτR, hdL, hdY, hdR, hE⟩ := DiscInnerE.pairL hv hu hi
      have h1 := Nat.not_le.mpr hn
      have hfr := hv'.2.1
      have hn' : n < L'.length + R'.length := by simpa [Disc.front] using hn
      by_cases h2 : n ≤ L'.length
      · have hr : InsRoute K (.pairing D L' Y R' pp) n [Step.compL] D n := .pairingL h0 h1 h2 .here
        obtain ⟨hpD, hnD, -⟩ := hr.placeable hv' hp hn.le
        refine ⟨D.insertCup K n X, L'.take n ++ (X ++ dualStr K X) ++ L'.drop n, R', insShift n (2 * X.length) ∘ τd,
          insEL K isDisc splitAt cutAt D n X k Ea, ?_, .cup n X k hD hpD hnD hX, ?_, ?_, ?_, ?_, ?_, ?_,
          hr.under X k hE⟩
        · simp [Disc.insertCup, h0, h1, h2]
        · simp [len_dualStr]; omega
        · intro j hj; have := hτL j hj
          simp only [Function.comp_apply, insShift, List.length_append, List.length_take, List.length_drop,
            len_dualStr]; split_ifs <;> omega
        · intro j hj; have := hτR j hj
          simp only [Function.comp_apply, insShift, List.length_append, List.length_take, List.length_drop,
            len_dualStr]; split_ifs <;> omega
        · intro j hj; simp only [Function.comp_apply, hdL j hj]
        · intro j hj1 hj2
          simp only [Function.comp_apply, hdY j hj1 hj2, insShift, List.length_append, List.length_take,
            List.length_drop, len_dualStr]
          split_ifs <;> omega
        · intro j hj
          have := hτR (j - 2 * Y.length) (by omega)
          simp only [Function.comp_apply, hdR j hj, insShift]
          split_ifs <;> omega
      · have hr : InsRoute K (.pairing D L' Y R' pp) n [Step.compL] D (n + 2 * Y.length) := .pairingR h0 h1 h2 .here
        obtain ⟨hpD, hnD, -⟩ := hr.placeable hv' hp hn.le
        refine ⟨D.insertCup K (n + 2 * Y.length) X, L',
          R'.take (n - L'.length) ++ (X ++ dualStr K X) ++ R'.drop (n - L'.length),
          insShift (n + 2 * Y.length) (2 * X.length) ∘ τd,
          insEL K isDisc splitAt cutAt D (n + 2 * Y.length) X k Ea, ?_, .cup _ X k hD hpD hnD hX, hLL, ?_, ?_, ?_, ?_,
          ?_, hr.under X k hE⟩
        · simp [Disc.insertCup, h0, h1, h2]
        · intro j hj; have := hτL j hj
          simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        · intro j hj; have := hτR j hj
          simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        · intro j hj; have := hτL j hj
          simp only [Function.comp_apply, hdL j hj, insShift]; split_ifs <;> omega
        · intro j hj1 hj2
          simp only [Function.comp_apply, hdY j hj1 hj2, insShift]
          split_ifs <;> omega
        · intro j hj
          have := hτR (j - 2 * Y.length) (by omega)
          simp only [Function.comp_apply, hdR j hj, insShift]
          split_ifs <;> omega

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program

/-- **The child of a closing, in the inner image of the disc of the node**: the inner image is the pairing of the disc of
the child with its own history, at its place in the disc of the root; where the disc of the node is valid and the
entries of the child stand in those of the node under the first arm of the pairing. -/
theorem Record.dLink_child_close_exact {i o a n p : ℕ} (he : r.exprs[i]? = some (.close a n p)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hL : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1,
      ([Step.compL] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∃ (da : Disc Letter (Section14Composite.Piece P)) (L Y R : List Letter) (pp : Section14Composite.Piece P)
      (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s τ : ℕ → ℕ)
      (D : Disc Letter (Section14Composite.Piece P)) (L' R' : List Letter) (τd : ℕ → ℕ) (Ea : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).disc = some da ∧
      (Record.partsAt' Cat leg cands K r i).disc = some (.pairing da L Y R pp) ∧
      EndWrap (𝐊) G F Wp s ∧ G = .pairing D L' Y R' pp ∧
      (∀ j < L.length + R.length, σ j = s (τ j)) ∧ (∀ j < L.length + R.length, τ j < (G.front (𝐊)).length) ∧
      L.length ≤ L'.length ∧ (∀ j < L.length, τ j < L'.length) ∧ (∀ j, L.length ≤ j → L'.length ≤ τ j) ∧
      (∀ j < L.length, τd j = τ j) ∧
      (∀ j, L.length ≤ j → j < L.length + 2 * Y.length → τd j = j + (L'.length - L.length)) ∧
      (∀ j, L.length + 2 * Y.length ≤ j → τd j = τ (j - 2 * Y.length) + 2 * Y.length) ∧
      Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
        (Pth ++ Wp ++ [Step.compL]) D τd Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hvi := hv _ hΔi
  have hΔi0 := hΔi
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts] at hΔi
  split at hΔi
  · rename_i da cd hda hcd
    simp only [discParts, Option.some.injEq] at hΔi
    subst hΔi
    obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
    obtain ⟨G, EG, Wp, s, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
    obtain ⟨D, L', R', τd, Ea, rfl, hD, hLL, hτL, hτR, hdL, hdY, hdR, hE⟩ := DiscInnerE.pairL
      (Ea0 := (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1) hvi
      (fun e he => underE_pref (hL e he)) hin
    refine ⟨da, _, _, _, _, _, Wp, s, τ, D, L', R', τd, Ea, hda', hΔi0, hw, rfl,
      fun j hj => hσ j (by simpa [Disc.front] using hj), fun j hj => (hin.toE.toAt.slot (by simpa [Disc.front] using hj)).1,
      hLL, hτL, hτR, hdL, hdY, hdR, da, hda', ?_, hD, fun e he => underE_trans3 (hE e he) hEG hroot⟩
    have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.pairing (.self (d := D)))
    simpa [List.append_assoc] using this
  · simp at hΔi

end SymPlGH.Paper.Section14Record
