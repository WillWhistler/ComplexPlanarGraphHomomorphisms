module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFold
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment

/-!
# The identities reached in the walk of an enlarged root are the outer identities of its word subdivisions

Lemma 14.22 (the enlarged recursion form; the enlarged leaf of a decoder
is a leaf) and Lemma 14.36 (the word tables of the outer identities).

The walk of an enlarged root (`EnlargedCK`) whose decoder leaves are leaves of the walk meets, besides nodes of the
enlarged form and tables, only the arms of its word subdivisions `f ∘ (i₁ ⊗ (C ⊗ i₂))`: the tensor product
`i₁ ⊗ (C ⊗ i₂)`, the tensor product `C ⊗ i₂` and the two outer identities `i₁` and `i₂` (`walkVisits_outerShape`). So
every identity reached is an outer identity of a reached word subdivision, at the arm path of that identity
(`walkVisits_identity_outer`). At the walk of a core with the first tokens and the indices of the first definitions
of its visits, a property of the identities holds at every reached identity when it holds at the two outer identities
of every reached word subdivision (`coreReachedAt_ident_of_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

section Walk

variable {n : ℕ} {S : CouponSignature n} (localL stripL leafL : ℕ → Bool) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) {V : Type} (node : V → CExpr S) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The shapes of the visits of the walk of an enlarged root**: a node of the enlarged form, a table, or an arm of
a reached word subdivision: the tensor product after its coupon, the tensor product after its left outer identity, or
one of its two outer identities. -/
def OuterShape (v₀ v : V) : Prop :=
  EnlargedCK localL stripL leafL (node v) ∨ (∃ l s t, node v = .table l s t) ∨
  ∃ (p : V) (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (C : CExpr S),
    WalkVisits carries island node armCL armCR armTL armTR v₀ p ∧
    node p = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) ∧ stripL l = true ∧
    EnlargedCK localL stripL leafL C ∧
    (v = armCR p (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) ∨
     v = armTR (armCR p (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) (.identity w₁)
       (.tensor C (.identity w₂)) ∨
     v = armTL (armCR p (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) (.identity w₁)
       (.tensor C (.identity w₂)) ∨
     v = armTR (armTR (armCR p (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) (.identity w₁)
       (.tensor C (.identity w₂))) C (.identity w₂))

variable {localL stripL leafL carries island node armCL armCR armTL armTR}
  (hCL : ∀ v f g, node (armCL v f g) = f) (hCR : ∀ v f g, node (armCR v f g) = g)
  (hTL : ∀ v f g, node (armTL v f g) = f) (hTR : ∀ v f g, node (armTR v f g) = g)
  (hdec : ∀ (k : Fin S.coupons) (r l : ℕ) (w₀ w₁ ds ds' i e s t : ℕ × Bool), leafL l = true →
    island (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
      (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t)) = true)

include hCL hCR hTL hTR hdec in
/-- **Every visit of the walk of an enlarged root has an outer shape**, when the decoder leaves are leaves of the
walk. -/
theorem walkVisits_outerShape {v₀ v : V} (h₀ : EnlargedCK localL stripL leafL (node v₀))
    (h : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    OuterShape localL stripL leafL carries island node armCL armCR armTL armTR v₀ v := by
  induction h with
  | root => exact Or.inl h₀
  | @compL v f g hv hn hi ih =>
      rcases ih with hE | ⟨l, s, t, ht⟩ | ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, hv'⟩
      · rw [hn] at hE
        cases hE with
        | node _ _ => exact Or.inr (Or.inl ⟨_, _, _, hCL _ _ _⟩)
        | strip _ _ => exact Or.inr (Or.inl ⟨_, _, _, hCL _ _ _⟩)
        | decLeaf hl => simp [hdec _ _ _ _ _ _ _ _ _ _ _ hl] at hi
      · rw [hn] at ht
        cases ht
      · exfalso
        rcases hv' with rfl | rfl | rfl | rfl
        · rw [hCR] at hn
          cases hn
        · rw [hTR] at hn
          cases hn
        · rw [hTL] at hn
          cases hn
        · rw [hTR] at hn
          cases hn
  | @compR v f g hv hn hi ih =>
      rcases ih with hE | ⟨l, s, t, ht⟩ | ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, hv'⟩
      · rw [hn] at hE
        cases hE with
        | node _ hg => exact Or.inl (by rw [hCR]; exact hg)
        | @strip l s t w₁ w₂ C hs hC =>
            exact Or.inr (Or.inr ⟨v, l, s, t, w₁, w₂, C, hv, hn, hs, hC, Or.inl rfl⟩)
        | decLeaf hl => simp [hdec _ _ _ _ _ _ _ _ _ _ _ hl] at hi
      · rw [hn] at ht
        cases ht
      · exfalso
        rcases hv' with rfl | rfl | rfl | rfl
        · rw [hCR] at hn
          cases hn
        · rw [hTR] at hn
          cases hn
        · rw [hTL] at hn
          cases hn
        · rw [hTR] at hn
          cases hn
  | @tensorL v f g hv hn ih =>
      rcases ih with hE | ⟨l, s, t, ht⟩ | ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, hv'⟩
      · rw [hn] at hE
        cases hE with
        | tensor hf _ => exact Or.inl (by rw [hTL]; exact hf)
      · rw [hn] at ht
        cases ht
      · rcases hv' with rfl | rfl | rfl | rfl
        · rw [hCR] at hn
          injection hn with h1 h2
          subst h1 h2
          exact Or.inr (Or.inr ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, Or.inr (Or.inr (Or.inl rfl))⟩)
        · rw [hTR] at hn
          injection hn with h1 h2
          subst h1 h2
          exact Or.inl (by rw [hTL]; exact hC)
        · rw [hTL] at hn
          cases hn
        · rw [hTR] at hn
          cases hn
  | @tensorR v f g hv hn ih =>
      rcases ih with hE | ⟨l, s, t, ht⟩ | ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, hv'⟩
      · rw [hn] at hE
        cases hE with
        | tensor _ hg => exact Or.inl (by rw [hTR]; exact hg)
      · rw [hn] at ht
        cases ht
      · rcases hv' with rfl | rfl | rfl | rfl
        · rw [hCR] at hn
          injection hn with h1 h2
          subst h1 h2
          exact Or.inr (Or.inr ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, Or.inr (Or.inl rfl)⟩)
        · rw [hTR] at hn
          injection hn with h1 h2
          subst h1 h2
          exact Or.inr (Or.inr ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, hC, Or.inr (Or.inr (Or.inr rfl))⟩)
        · rw [hTL] at hn
          cases hn
        · rw [hTR] at hn
          cases hn

include hCL hCR hTL hTR hdec in
/-- **Every identity reached in the walk of an enlarged root is an outer identity of a reached word subdivision**
(Lemmas 14.22 and 14.36), at the arm path of the left or the right outer identity, when the decoder leaves are leaves of
the walk. -/
theorem walkVisits_identity_outer {v₀ v : V} (h₀ : EnlargedCK localL stripL leafL (node v₀))
    (h : WalkVisits carries island node armCL armCR armTL armTR v₀ v) {jb : ℕ × Bool} (hn : node v = .identity jb) :
    ∃ (p : V) (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (C : CExpr S),
      WalkVisits carries island node armCL armCR armTL armTR v₀ p ∧
      node p = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) ∧ stripL l = true ∧
      ((jb = w₁ ∧ v = armTL (armCR p (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
          (.identity w₁) (.tensor C (.identity w₂))) ∨
       (jb = w₂ ∧ v = armTR (armTR (armCR p (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))))
          (.identity w₁) (.tensor C (.identity w₂))) C (.identity w₂))) := by
  rcases walkVisits_outerShape hCL hCR hTL hTR hdec h₀ h with hE | ⟨l, s, t, ht⟩ |
    ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, -, hv'⟩
  · rw [hn] at hE
    cases hE
  · rw [hn] at ht
    cases ht
  · refine ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, ?_⟩
    rcases hv' with rfl | rfl | rfl | rfl
    · rw [hCR] at hn
      cases hn
    · rw [hTR] at hn
      cases hn
    · rw [hTL] at hn
      cases hn
      exact Or.inl ⟨rfl, rfl⟩
    · rw [hTR] at hn
      cases hn
      exact Or.inr ⟨rfl, rfl⟩

end Walk

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {localL stripL leafL : ℕ → Bool}
  {nC : ℕ} {carries : Fin S.coupons → Bool}

/-- **A property of the identities holds at every reached identity of a core when it holds at the outer identities of
its reached word subdivisions** (Lemmas 14.22 and 14.36): the walk starts at an enlarged root and its decoder leaves
are leaves (`hdec`); the property is asked at the left outer identity `w₁` and at the right outer identity `w₂` of
every reached word subdivision, at their visits. -/
theorem coreReachedAt_ident_of_outer {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (h₀ : EnlargedCK localL stripL leafL p₀.1.row.node)
    (hdec : ∀ (k : Fin S.coupons) (r l : ℕ) (w₀ w₁ ds ds' i e s t : ℕ × Bool), leafL l = true →
      isLeafC leafL (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
        (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t)) = true)
    (Q : CoreVisit.Of Wk → ℕ × Bool → Prop)
    (hQ : ∀ (p : CoreVisit.Of Wk × ℕ × ℕ) (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (C : CExpr S),
      CoreReachedAt Wk Ev leafL nC carries p₀ p →
      p.1.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) → stripL l = true →
      Q (CoreVisit.armTL Wk (CoreVisit.armCR Wk p.1 (.table l a b) (.tensor (.identity w₁) (.tensor C
          (.identity w₂)))) (.identity w₁) (.tensor C (.identity w₂))) w₁ ∧
        Q (CoreVisit.armTR Wk (CoreVisit.armTR Wk (CoreVisit.armCR Wk p.1 (.table l a b) (.tensor (.identity w₁)
          (.tensor C (.identity w₂)))) (.identity w₁) (.tensor C (.identity w₂))) C (.identity w₂)) w₂) :
    ∀ w tv st jb, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .identity jb → Q w jb := by
  intro w tv st jb hR hn
  obtain ⟨p, l, a, b, w₁, w₂, C, hp, hpn, hs, h⟩ := walkVisits_identity_outer
    (node := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (armCL := CoreVisit.atCL Wk)
    (armCR := CoreVisit.atCR Wk Ev leafL nC carries) (armTL := CoreVisit.atTL Wk)
    (armTR := CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) hdec h₀ hR hn
  have hQp := hQ p l a b w₁ w₂ C hp hpn hs
  rcases h with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · have hw := congrArg Prod.fst he
    rw [show w = (w, tv, st).1 from rfl, hw]
    exact hQp.1
  · have hw := congrArg Prod.fst he
    rw [show w = (w, tv, st).1 from rfl, hw]
    exact hQp.2

end Reached

end SymPlGH.Record.Direct
