module

public import SymPlGH.Even.Direct.Core.CoreWordsReachedAt
public import SymPlGH.Even.Direct.Core.CoreFitsMapSig
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithOf

/-!
# The outer words at the visits of a mapped island core

Lemmas 14.22 and 14.37, read along a map of coupon signatures keeping the words of the coupons.

The walk of an island core `cl ∘ U` with its coupons mapped, from the mapped second arm of the core, reaches the maps
of the visits reached by the walk of the core (`CoreReached.of_mapSig`); those have their outer words when the enlarged
root does (`coreWordsAtK_walkVisits`), and the map keeps the outer words (`stripWords_mapSig`). So every word
subdivision reached in the mapped walk has its source between its outer words (`stripWords_coreReached_mapSig`). The
mapped walk moves the right lift over an outer identity by the letters of its word, as the text does
(`mapSig_outP_identity`). Along the walk at the permutations of the words of the expressions with mirrors the
reached word subdivisions have their outer words likewise (`stripWords_reachedAt_mapSigWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}

/-- **Every word subdivision reached from the mapped second arm of an island core has its source between its outer
words** (Lemmas 14.22 and 14.37): at an island core with independent leg addresses whose closure is a table node and
which has the outer words of its word subdivisions, strip labels being neither closure nor local labels, along an
injective map of coupon signatures keeping the words of the coupons, at permutations `i`, `o` agreeing with those of
the walk on the mapped expressions. -/
theorem stripWords_coreReached_mapSigWith (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (Wk : CoreWalk R S H d mv (Fin N → Fin q)) {f : Fin S.coupons → Fin S'.coupons} (hf : Function.Injective f)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
    {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
    {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)
    (v : CoreVisit.Of Wk) {lc : ℕ} {sc tc : ℕ × Bool} {U : CExpr S}
    (hcore : IslandCoreCK closeL localL stripL leafL (.comp (.table lc sc tc) U))
    (hpw : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) (.comp (.table lc sc tc) U)) :
    ∀ w, CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.armCR (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f
      Wk i o v)
      (CExpr.mapSig f (.table lc sc tc)) (CExpr.mapSig f U)) w →
      ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S'),
        w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) →
        stripL l = true → StripWords (Wk.mapSigWith f i o).ws w.row.node := by
  intro w hw l a b w₁ w₂ Cc hn hs
  rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho] at hw
  obtain ⟨v', rfl, hv'⟩ := CoreReached.of_mapSigWith hf hin hout hc leafL hi ho hw
  have hn' : CExpr.mapSig f v'.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) :=
    hn
  obtain ⟨A₁, B₁, hc₁, hA₁, hB₁⟩ := CExpr.mapSig_eq_comp f hn'
  have hA₁' := CExpr.mapSig_eq_table f hA₁
  obtain ⟨A₂, B₂, hc₂, hA₂, hB₂⟩ := CExpr.mapSig_eq_tensor f hB₁
  have hA₂' := CExpr.mapSig_eq_identity f hA₂
  obtain ⟨C, B₃, hc₃, -, hB₃⟩ := CExpr.mapSig_eq_tensor f hB₂
  have hB₃' := CExpr.mapSig_eq_identity f hB₃
  subst hA₁' hA₂' hB₃' hc₃ hc₂
  have hl : isLocalC closeL localL (.table lc sc tc : CExpr S) = true := by
    simp [isLocalC, hcore.1]
  have hpU : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U := by
    unfold ProbeWords at hpw
    simpa only [hl, ↓reduceIte] using hpw
  have hK := coreWordsAtK_walkVisits hdisj carries (fun v : CoreVisit.Of Wk => v.row.node)
    (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hv' (Or.inl ⟨hpU, Or.inl hcore.2⟩)
  have hpw' : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) v'.row.node :=
    probeWords_of_coreWordsAtK hK
  rw [hc₁] at hpw'
  have hloc : isLocalC closeL localL (.table l a b : CExpr S) = false := by
    simp [isLocalC, (hdisj l hs).1, (hdisj l hs).2]
  have hst : isStripC stripL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
      CExpr S) = true := hs
  rw [ProbeWords] at hpw'
  simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte] at hpw'
  have h₀ : StripWords Wk.ws v'.row.node := by rw [hc₁]; exact hpw'.1
  exact stripWords_mapSig f Wk.ws v'.row.node h₀

section ReachedAt

open SymPlGH.Evaluation.Odd.Record

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}

/-- **The reached word subdivisions of the walk with the coupons mapped at the permutations `i`, `o` have their outer
words** (Lemmas 14.22 and 14.37) when the reached word subdivisions of the walk have theirs. -/
theorem stripWords_reachedAt_mapSigWith {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val)
    {f : Fin S.coupons → Fin S'.coupons} (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool}
    (hc : ∀ k, carries' (f k) = carries k) (leafL : ℕ → Bool) {i o : CExpr S' → H}
    (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c) (stripL : ℕ → Bool)
    (nC : ℕ) {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (hsw : ∀ w, (∃ tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st)) → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool)
      (C : CExpr S), w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) →
      stripL l = true → StripWords Wk.ws w.row.node) :
    ∀ w, (∃ tv st, CoreReachedAt (Wk.mapSigWith f i o) (Ev.mapSigWith i o) leafL nC carries'
      (coreAtMapSigWith f i o p₀) (w, tv, st)) →
      ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S'),
        w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) →
        stripL l = true → StripWords (Wk.mapSigWith f i o).ws w.row.node := by
  rintro w ⟨tv, st, h⟩ l a b w₁ w₂ Cc hn hs
  obtain ⟨p, hp, hR⟩ := CoreReachedAt.of_mapSigWith Ev hf hin hout hc leafL hi ho nC h
  have hw : w = CoreVisit.mapSigWith f Wk i o p.1 := congrArg Prod.fst hp
  subst hw
  have hn' : CExpr.mapSig f p.1.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) :=
    hn
  obtain ⟨A₁, B₁, hc₁, hA₁, hB₁⟩ := CExpr.mapSig_eq_comp f hn'
  have hA₁' := CExpr.mapSig_eq_table f hA₁
  obtain ⟨A₂, B₂, hc₂, hA₂, hB₂⟩ := CExpr.mapSig_eq_tensor f hB₁
  have hA₂' := CExpr.mapSig_eq_identity f hA₂
  obtain ⟨C, B₃, hc₃, -, hB₃⟩ := CExpr.mapSig_eq_tensor f hB₂
  have hB₃' := CExpr.mapSig_eq_identity f hB₃
  subst hA₁' hA₂' hB₃' hc₃ hc₂
  exact stripWords_mapSig f Wk.ws p.1.row.node (hsw p.1 ⟨p.2.1, p.2.2, hR⟩ l a b w₁ w₂ C hc₁ hs)

end ReachedAt

section Outputs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {S' : CouponSignature R₀.letters}

end Outputs

end SymPlGH.Record.Direct
