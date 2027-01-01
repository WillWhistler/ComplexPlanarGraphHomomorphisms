module

public import SymPlGH.Even.Direct.Core.CoreWordsK
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment

/-!
# The outer words at the visits reached from the enlarged root of an island core

Lemma 14.22 (the island cores and the enlarged recursion), Lemma 14.37 (the outer words of a word
subdivision).

The walk of an island core `cl ∘ U` with its first tokens and definitions (`CoreReachedAt`) starts at the enlarged
root `U`, the second arm of the core. When `U` is in the enlarged form and has the outer words of its word subdivisions
(`ProbeWords`), every visit reached has them (`coreWordsAtK_walkVisits`), so every reached word subdivision has its
source between its outer words (`stripWords_coreReachedAt`). At an island core with independent leg addresses whose
closure is a table node, the enlarged root is in the enlarged form and the closure is a local map, so the outer words
of the core are those of its enlarged root (`stripWords_coreReachedAt_armCR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}

/-- **Every word subdivision reached from an enlarged root has its source between its outer words**
(Lemmas 14.22 and 14.37): along the walk of a core with its first tokens and definitions from a root
in the enlarged form with the outer
words of its word subdivisions, strip labels being neither closure nor local labels. -/
theorem stripWords_coreReachedAt (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) (nC : ℕ)
    (carries : Fin S.coupons → Bool) {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (hpw : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) p₀.1.row.node)
    (hE : EnlargedCK localL stripL leafL p₀.1.row.node) :
    ∀ w, (∃ tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st)) → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool)
      (C : CExpr S), w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) →
      stripL l = true → StripWords Wk.ws w.row.node := by
  rintro w ⟨tv, st, h⟩ l a b w₁ w₂ C hn hs
  have hK := coreWordsAtK_walkVisits hdisj carries (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
    (CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) h (Or.inl ⟨hpw, Or.inl hE⟩)
  have hpw' : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) w.row.node := probeWords_of_coreWordsAtK hK
  rw [hn] at hpw' ⊢
  have hloc : isLocalC closeL localL (.table l a b : CExpr S) = false := by
    simp [isLocalC, (hdisj l hs).1, (hdisj l hs).2]
  have hst : isStripC stripL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
      CExpr S) = true := hs
  rw [ProbeWords] at hpw'
  simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte] at hpw'
  exact hpw'.1

/-- **Every word subdivision reached from the enlarged root of an island core has its source between its outer
words** (Lemmas 14.22 and 14.37), at an island core with independent leg addresses whose closure is a table node and
which has the outer words of its word subdivisions: the walk of the core starting at its second arm. -/
theorem stripWords_coreReachedAt_armCR (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) (nC : ℕ)
    (carries : Fin S.coupons → Bool) (v : CoreVisit.Of Wk) {lc : ℕ} {sc tc : ℕ × Bool} {U : CExpr S} (tq β : ℕ)
    (hcore : IslandCoreCK closeL localL stripL leafL (.comp (.table lc sc tc) U))
    (hpw : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) (.comp (.table lc sc tc) U)) :
    ∀ w, (∃ tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v (.table lc sc tc) U, tq, β)
      (w, tv, st)) → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (C : CExpr S),
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) →
      stripL l = true → StripWords Wk.ws w.row.node := by
  have hl : isLocalC closeL localL (.table lc sc tc : CExpr S) = true := by
    simp [isLocalC, hcore.1]
  have hpU : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U := by
    unfold ProbeWords at hpw
    simpa only [hl, ↓reduceIte] using hpw
  exact stripWords_coreReachedAt hdisj Wk Ev nC carries hpU hcore.2

end SymPlGH.Record.Direct
