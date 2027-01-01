module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeForcedTable
public import SymPlGH.Paper.Section14RecordPlusEntryUnitCalculus

/-!
# The root of an island core against the inclusion of a detached tree (Lemma 14.37)

The evaluation of a detached tree is its island core after the legs of the bank wire, beside the identity of the
empty word. Its comparison with the expansion of the detached tree, `.comp (.comp r₁ (.comp (.occ k) r₂)) rest` (the
legs of the bank wire, the inclusion with its colour legs, the rest of the tree), is assembled from three matches:

* the identity of the empty word on the left changes no partial sum read at the unit (`uEq_tensor_id_nil`), so a
  match of an expression of the unit form passes to the private expression beside it (`MatchAt.tensor_emptyLeft`);
* a composite on the public side may be regrouped, the variables kept in order (`liftSum_comp_assoc`,
  `MatchAt.assoc_left`);
* the inclusion with identity colour legs, its coupon forced, matches the closure table of the same value
  (`matchAt_forcedOcc`).

An expression ending in a tensor product along the second arms of its composites has the unit form
(`unitForm_of_endsInTensor`). The match at the root of the island is `matchAt_islandRoot`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram portWordAt)
open scoped BigOperators Kronecker

section Root

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)

/-- **The identity of the empty word on the left changes no partial sum read at the unit.** -/
theorem uEq_tensor_id_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {u v : List (Fin n)} (g : Expr S u v) (pg : List ℕ) (y : List (Fin d)) :
    UEq A dim σ P mat Pi readers Θ code hr g pg y (Expr.tensor (Expr.id (S := S) []) g)
      (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity (Expr.id (S := S) [])))) y := by
  intro ρ
  ext p q
  rw [liftU_tensor_id_left (A := A) (dim := dim) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (readers := readers)
    (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ [] g pg y p q]
  simp only [wordPassageAt, RefPassage.trivial, Matrix.of_apply, appendEquiv_nil_apply, Fintype.sum_unique,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single q.1 (fun s _ hs => by simp [hs]) (by simp)]
  rw [Finset.sum_eq_single p.1 (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp only [if_true]
  rfl

/-- **A match passes to the private expression beside the identity of the empty word on its left**, when the
public expression has the unit form. -/
theorem MatchAt.tensor_emptyLeft (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {c c' : CExpr S} {e : ℕ × Bool} (he : portWordAt ws' e = []) {src : List (Option ℕ)}
    {forced : List (Option (Fin d))}
    (hU : ∀ {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, E⟩, ps) →
      ∀ y : List (Fin d), y.length = ps.length → UnitForm A dim σ P mat Pi readers Θ code hr E ps y)
    (h : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' src forced) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c (.tensor (.identity e) c') src forced := by
  intro u v E ps hE
  obtain ⟨E', ps', hE', hl, hlf, hb, H⟩ := h E ps hE
  have hI : CExpr.expandVars Xe ws' (.identity e) = some (⟨[], [], Expr.id []⟩, []) := by
    simp only [CExpr.expandVars]
    generalize portWordAt ws' e = W at he ⊢
    subst he
    rfl
  refine ⟨Expr.tensor (Expr.id (S := S) []) E', ([] : List ℕ).map (· + 1) ++ ps'.map (· + (1 + Expr.arity
    (Expr.id (S := S) []))), expandVars_tensor_eq hI hE', by simp [hl], hlf, hb, fun y hy => ⟨(H y hy).1, fun hok => ?_⟩⟩
  have h1 := (H y hy).2 hok
  have hk : keptPos src (([] : List ℕ).map (· + 1) ++ ps'.map (· + (1 + Expr.arity (Expr.id (S := S) [])))) =
      ([] : List ℕ).map (· + 1) ++ (keptPos src ps').map (· + (1 + Expr.arity (Expr.id (S := S) []))) := by
    simp only [List.map_nil, List.nil_append]
    exact keptPos_map _ src ps'
  rw [hk]
  refine liftEq_of_uEq (hU E ps hE y hy)
    (unitForm_tensor complete (Expr.id (S := S) []) E' (pf := []) _ (by simp)) ?_
  exact (LiftEq.uEq h1).trans (uEq_tensor_id_nil A dim σ P mat Pi readers Θ code hr complete readers_complete E' _ _)

/-- **A composite regrouped on its first arm has the same partial sums**, its variables kept in order. -/
theorem liftSum_comp_assoc (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v w x : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) (h : Expr S w x) {pf pg ph : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f)
    (bg : ∀ p ∈ pg, p < Expr.arity g) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.comp (Expr.comp f g) h)
        ((pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))).map (· + 1) ++
          ph.map (· + (1 + Expr.arity (Expr.comp f g)))) y =
      liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f (Expr.comp g h))
        (pf.map (· + 1) ++ (pg.map (· + 1) ++ ph.map (· + (1 + Expr.arity g))).map (· + (1 + Expr.arity f))) y := by
  have bfg : ∀ p ∈ pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)), p < Expr.arity (Expr.comp f g) := by
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    simp only [Expr.arity]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := bf q hq; omega
    · have := bg q hq; omega
  rw [liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ (Expr.comp f g) h _ bfg,
    liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf,
    liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f (Expr.comp g h) _ bf,
    liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ g h _ bg, compNode_assoc]
  simp only [List.length_append, List.length_map, List.take_take, List.drop_take, List.drop_drop,
    Nat.min_def, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]

/-- **A match passes to the public composite regrouped on its first arm.** -/
theorem MatchAt.assoc_left (complete : ∀ t, ∑ g, Pi t g = 1) {a b c Y : CExpr S} {src : List (Option ℕ)}
    {forced : List (Option (Fin d))}
    (h : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp a (.comp b c)) Y src forced) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp (.comp a b) c) Y src forced := by
  intro u w E ps hE
  obtain ⟨u₀, v₀, w₀, eab, ec, pab, pc, hab, hc, hEq, rfl⟩ := expandVars_comp_inv hE
  obtain ⟨u₁, v₁, w₁, ea, eb, pa, pb, ha, hb, hEq', rfl⟩ := expandVars_comp_inv hab
  cases hEq'
  cases hEq
  have bfa := (CExpr.expandVars_spec X ws a ha).2
  have bfb := (CExpr.expandVars_spec X ws b hb).2
  have hR := expandVars_comp_eq ha (expandVars_comp_eq hb hc)
  obtain ⟨E', ps', hE', hl, hlf, hbd, H⟩ := h _ _ hR
  have hlen : ((pa.map (· + 1) ++ pb.map (· + (1 + Expr.arity ea))).map (· + 1) ++
      pc.map (· + (1 + Expr.arity (Expr.comp ea eb)))).length =
      (pa.map (· + 1) ++ (pb.map (· + 1) ++ pc.map (· + (1 + Expr.arity eb))).map (· + (1 + Expr.arity ea))).length := by
    simp only [List.length_append, List.length_map]
    omega
  refine ⟨E', ps', hE', hl, hlf.trans hlen.symm, fun s hs i hi => hlen ▸ hbd s hs i hi, fun y hy => ?_⟩
  have hs := liftSum_comp_assoc A dim σ P mat Pi readers Θ code hr complete (pf := pa) (pg := pb) (ph := pc)
    (h := ec) (y := y) (bf := bfa) (bg := bfb)
  obtain ⟨h₁, h₂⟩ := H y (hy.trans hlen)
  exact ⟨fun hno ρ => (hs ρ).trans (h₁ hno ρ), fun hok ρ => (hs ρ).trans (h₂ hok ρ)⟩

/-- **An occurrence with identity legs on its target, its coupon forced, matches a table of the same value**, on the
sites with no private source and the forced label `code g₀`. -/
theorem matchAt_forcedOcc (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {r₂ : CExpr S} (h₂ : isIdChain r₂ = true) (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ ρ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0)
    (l : ℕ) (a b : ℕ × Bool)
    (htab : ∀ {u w : List (Fin n)} (E : OExpr S u w) (ps : List ℕ),
      CExpr.expandVars X ws (.comp (.occ k) r₂) = some (⟨u, w, E⟩, ps) →
      ∃ E' : OExpr S u w, CExpr.expandVars Xe ws' (.table l a b) = some (⟨u, w, E'⟩, []) ∧
        Expr.value dim mat E' = Expr.value dim mat E) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp (.occ k) r₂) (.table l a b) []
      [some (code g₀)] := by
  intro u w E ps hE
  obtain ⟨E', hE', hval⟩ := htab E ps hE
  obtain ⟨v₁, v₂, w₁, eo, e₂, po, p₂, heo, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  obtain ⟨rfl, rfl, -⟩ := idChain_expand dim mat X ws r₂ h₂ e₂ p₂ he₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at heo
  obtain ⟨hh, rfl⟩ := heo
  cases hh
  cases hEq
  have har : Expr.arity (Expr.coupon (S := S) k) = 1 := rfl
  refine ⟨E', [], hE', rfl, by simp, by simp, fun y hy => ?_⟩
  simp only [List.map_nil, List.map_cons, List.nil_append, List.append_nil, List.length_cons,
    List.length_nil] at hy
  match y, hy with
  | [t], _ =>
    have bf0 : ∀ p ∈ ([0] : List ℕ), p < Expr.arity (Expr.coupon (S := S) k) := by simp [har]
    have bfn : ∀ {m : ℕ}, ∀ p ∈ ([] : List ℕ), p < m := by simp
    constructor
    · intro hno
      have ht : t ≠ code g₀ := by
        rintro rfl
        exact hno fun i c hi => by
          cases i with
          | zero => simpa using hi
          | succ i => simp at hi
      have hz := LiftZero.comp_left (hr := hr) complete e₂ [] [] bf0 rfl
        (liftZero_forced (hr := hr) k g₀ hzero t ht)
      simpa using hz
    · intro hok
      have ht : t = code g₀ := by simpa using hok 0 (code g₀) rfl
      subst ht
      have hin := LiftEq.comp (hr := hr) complete (pf := [0]) (pf' := []) (pg := [])
        (pg' := []) (yf := [code g₀]) (yf' := []) (yg := []) (yg' := []) bf0 bfn rfl rfl
        (liftEq_forced (hr := hr) complete readers_complete k g₀ hzero (Expr.coupon k) rfl)
        (LiftEq.refl (hr := hr) e₂ [] [])
      simp only [List.map_nil, List.map_cons, List.nil_append, List.append_nil] at hin
      exact hin.trans (liftEq_nil (hr := hr) complete readers_complete _ _ hval.symm)

/-- An expression ending in a tensor product along the second arms of its composites. -/
def endsInTensor : CExpr S → Bool
  | .tensor _ _ => true
  | .comp _ g => endsInTensor g
  | _ => false

/-- **An expression ending in a tensor product has the unit form** at every tuple of its variables. -/
theorem unitForm_of_endsInTensor (complete : ∀ t, ∑ g, Pi t g = 1) :
    ∀ (c : CExpr S), endsInTensor c = true → ∀ {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ),
      CExpr.expandVars X ws c = some (⟨u, v, E⟩, ps) → ∀ y : List (Fin d), y.length = ps.length →
        UnitForm A dim σ P mat Pi readers Θ code hr E ps y
  | .tensor f g, _, u, v, E, ps, hE, y, _ => by
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hEq, rfl⟩ := expandVars_tensor_inv hE
      cases hEq
      exact unitForm_tensor complete e₁ e₂ y (CExpr.expandVars_spec X ws f h₁).2
  | .comp f g, hc, u, w, E, ps, hE, y, hy => by
      obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, h₁, h₂, hEq, rfl⟩ := expandVars_comp_inv hE
      cases hEq
      have hl : y.length = p₁.length + p₂.length := by simpa using hy
      have hg := unitForm_of_endsInTensor complete g hc e₂ p₂ h₂ (y.drop p₁.length) (by simp [hl])
      have := unitForm_comp complete e₁ e₂ (yf := y.take p₁.length) (CExpr.expandVars_spec X ws f h₁).2
        (by simp [hl]) hg
      rwa [List.take_append_drop] at this
  | .occ _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc
  | .read _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc
  | .table _ _ _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc
  | .identity _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc
  | .cup _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc
  | .cap _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc
  | .select _, hc, _, _, _, _, _, _, _ => by simp [endsInTensor] at hc

/-- **The match at the root of an island**: the expansion `.comp (.comp r₁ (.comp (.occ k) r₂)) rest` of a detached
tree (the legs `r₁` of the bank wire, the inclusion `k` with identity colour legs `r₂`, the rest ending in a tensor
product) against its evaluation `.tensor (.identity e) (.comp r₁ (.comp (.table l a b) core))`, given the legs
expanding alike, the coupon of the inclusion forced at `g₀`, the closure table of the value of the inclusion, and a
match of the rest against the rest of the island core. -/
theorem matchAt_islandRoot (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {r₁ r₂ rest core : CExpr S} {e : ℕ × Bool} (he : portWordAt ws' e = [])
    (hr₁ : CExpr.expandVars Xe ws' r₁ = CExpr.expandVars X ws r₁) (h₂ : isIdChain r₂ = true)
    (hrest : endsInTensor rest = true) (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ ρ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0)
    (l : ℕ) (a b : ℕ × Bool)
    (htab : ∀ {u w : List (Fin n)} (E : OExpr S u w) (ps : List ℕ),
      CExpr.expandVars X ws (.comp (.occ k) r₂) = some (⟨u, w, E⟩, ps) →
      ∃ E' : OExpr S u w, CExpr.expandVars Xe ws' (.table l a b) = some (⟨u, w, E'⟩, []) ∧
        Expr.value dim mat E' = Expr.value dim mat E)
    {sR : List (Option ℕ)} {fR : List (Option (Fin d))}
    (hR : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' rest core sR fR) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp (.comp r₁ (.comp (.occ k) r₂)) rest)
      (.tensor (.identity e) (.comp r₁ (.comp (.table l a b) core)))
      (reflSrc X ws r₁ ++ shiftSrc (reflForced (d := d) X ws r₁).length ([] ++ shiftSrc 1 sR))
      (reflForced X ws r₁ ++ ([some (code g₀)] ++ fR)) := by
  refine MatchAt.tensor_emptyLeft A dim σ P mat Pi readers Θ code hr X Xe ws ws' complete readers_complete he
    (unitForm_of_endsInTensor A dim σ P mat Pi readers Θ code hr X ws complete _ (by simp [endsInTensor, hrest])) ?_
  refine MatchAt.assoc_left A dim σ P mat Pi readers Θ code hr X Xe ws ws' complete ?_
  refine MatchAt.comp A dim σ P mat Pi readers Θ code hr complete (MatchAt.refl A dim σ P mat Pi readers Θ code hr hr₁)
    ?_
  exact MatchAt.comp A dim σ P mat Pi readers Θ code hr complete
    (matchAt_forcedOcc A dim σ P mat Pi readers Θ code hr X Xe ws ws' complete readers_complete h₂ k g₀ hzero l a b
      htab) hR

end Root

end SymPlGH.Paper.Section14Record
