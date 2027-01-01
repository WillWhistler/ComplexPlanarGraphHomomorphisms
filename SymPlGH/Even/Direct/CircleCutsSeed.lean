module

public import SymPlGH.Even.Direct.CircleCutsCount
public import SymPlGH.Even.Direct.CompletedRecipe
public import SymPlGH.Even.Direct.Seed.SeedOwnerReplay

/-!
# The completed owners have no circle cut

Lemma 14.20 (the owner of a completed coupon `J_T (ω_B ⊗ ω_A)`), Lemmas 14.20 and 14.34 (a strand
ends at a leg of a bounded coupon that is not a continuation).

The only cap of a completed owner closes the vacuum word against the coupon: the dual half of every cap letter is
joined to a letter of the target of the coupon, whose end inside the coupon has no partner when the coupon is no table
of list `1` (`Expr.not_innerLetter_completedShape`). So no letter of the cap lies on a circle, and a completed owner
has no circle cut (`Expr.cutCount_completedOwner`). Every owner of the owner seed is a completed owner whose coupons
are no tables of list `1`, so the owner seed has no circle cut (`SeedPlan.ownerState_nodeCutSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- An end at a letter of an address a recipe does not read is no end of its source or target. -/
theorem not_mem_ends_of_addr {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (h : e.1.1 ∉ r.addresses) :
    e ∉ srcEnds ws r ∧ e ∉ tgtEnds ws r := by
  have hp : e.1 ∉ positions ws r := fun hm => h (addr_of_mem_positions ws hm)
  exact ⟨fun hm => hp (mem_positions_of_srcEnds ws hm), fun hm => hp (mem_positions_of_tgtEnds ws hm)⟩

/-- **The dual half of the cap of a completed shape leaves through the coupon** (Section 14): in a recipe
`F` followed by `(c ⊗ 1_u) ∘ (1_v ⊗ cap_w)`, the coupon `c` no table of list `1` with its target as long as `v w^v`,
no letter of the cap lies on a circle inside the recipe: its dual half is joined to a letter of the target of `c`,
whose end inside `c` has no partner. -/
theorem not_innerLetter_completedShape (F : SymPlGH.Record.Direct.Expr) (lc s₃ t₃ u v w : ℕ)
    (ht₃F : t₃ ∉ F.addresses) (hs₃ : t₃ ≠ s₃) (hu : t₃ ≠ u) (hv : t₃ ≠ v) (hw : t₃ ≠ w) (hl : listOne lc = false)
    (hlen : (ws.word t₃).length = (ws.word v).length + (ws.word w).length) {j : ℕ} (hj : j < (ws.word w).length) :
    ¬ InnerLetter ws listOne tsrc
      (.comp F (.comp (.tensor (.coupon lc s₃ t₃) (.identity u)) (.tensor (.identity v) (.cap w)))) (w, j) := by
  intro h
  set k := (ws.word v).length + ((ws.word w).length - 1 - j) with hk
  have hkt : k < (ws.word t₃).length := by omega
  have htgt : (tgtPos ws (.tensor (.coupon lc s₃ t₃) (.identity u)))[k]? = some ((t₃, k), false) := by
    simp only [tgtPos]
    rw [List.getElem?_append_left (by simp [posWord]; omega)]
    simp [posWord, hkt]
  have hsrc : (srcPos ws (.tensor (.identity v) (.cap w)))[k]? = some ((w, j), true) := by
    simp only [srcPos]
    rw [List.getElem?_append_right (by simp [posWord]; omega)]
    simp only [List.length_map, length_posWord]
    rw [show k - (ws.word v).length = (ws.word w).length - 1 - j by omega,
      List.getElem?_append_left (by simp [posWord]; omega), List.getElem?_reverse (by simp [posWord]; omega)]
    simp only [List.length_map, length_posWord]
    rw [show (ws.word w).length - 1 - ((ws.word w).length - 1 - j) = j by omega]
    simp [posWord, hj]
  have hlink : Linked ws listOne tsrc
      (.comp F (.comp (.tensor (.coupon lc s₃ t₃) (.identity u)) (.tensor (.identity v) (.cap w)))) (w, j) (t₃, k) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨true, Or.inr (Or.inl (Or.inr (Or.inr ⟨k, false, true,
      htgt, hsrc, rfl⟩)))⟩)
  refine h (t₃, k) hlink false ?_
  have hc : joinPartner ws listOne tsrc (.tensor (.coupon lc s₃ t₃) (.identity u)) ((t₃, k), false) = none := by
    simp [joinPartner, hl]
  have hg' : joinPartner ws listOne tsrc (.tensor (.identity v) (.cap w)) ((t₃, k), false) = none := by
    simp [joinPartner]
  have hF : joinPartner ws listOne tsrc F ((t₃, k), false) = none :=
    joinPartner_eq_none_of_not_mem ws listOne tsrc fun hm => ht₃F (addr_of_mem_positions ws hm)
  have ht₁ : ((t₃, k), false) ∉ tgtEnds ws (.tensor (.coupon lc s₃ t₃) (.identity u)) := by
    intro hm
    obtain ⟨xb, hxb, e⟩ := List.mem_map.mp hm
    simp only [tgtPos, List.mem_append, List.mem_map] at hxb
    rcases hxb with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ <;> simp at e
  have hs₁ := (not_mem_ends_of_addr ws (r := .tensor (.identity v) (.cap w)) (e := ((t₃, k), false))
    (by simp [addresses, hv, hw])).1
  have ht₂ := (not_mem_ends_of_addr ws (r := F) (e := ((t₃, k), false)) ht₃F).2
  have hs₂ : ((t₃, k), false) ∉ srcEnds ws (.comp (.tensor (.coupon lc s₃ t₃) (.identity u))
      (.tensor (.identity v) (.cap w))) := by
    simp only [srcEnds, srcPos, List.mem_append, List.mem_map, not_or]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨hy1, -⟩ := (mem_posWord ws).mp hy
      simp only [Prod.mk.injEq] at e
      rw [e.1] at hy1
      exact hs₃ hy1
    · rintro ⟨y, hy, e⟩
      obtain ⟨hy1, -⟩ := (mem_posWord ws).mp hy
      simp only [Prod.mk.injEq] at e
      rw [e.1] at hy1
      exact hu hy1
  rw [joinPartner_comp, joinPartner_comp, hF, hc, hg']
  simp only [Option.orElse_none, ht₁, hs₁, ht₂, hs₂, ↓reduceIte]

/-- **A completed owner has no circle cut** (Section 14): the coupon of a completed owner is no table of list
`1` and reads the open word followed by the dual of the vacuum word. -/
theorem cutCount_completedOwner (lb la lc e₀ xB xA xc xV w : ℕ) (hl : listOne lc = false)
    (hW : (completedOwner lb la lc e₀ xB xA xc w xV w).Within ws.length)
    (hlen : (ws.word xc).length = (ws.word xV).length + (ws.word w).length) :
    cutCount ws listOne tsrc rail (completedOwner lb la lc e₀ xB xA xc w xV w) = 0 := by
  have h₀ : e₀ < ws.length := hW.1.1.1
  have h₁ : xB < ws.length := hW.1.1.2
  have h₂ : xA < ws.length := hW.1.2.2
  have h₃ : xc < ws.length := hW.2.1.1.2
  have h₄ : w < ws.length := hW.2.1.2
  have h₅ : xV < ws.length := hW.2.2.1
  have hc5 := (copyRel_respellWords ws 9 5 (by norm_num) xc h₃).word
  have hc7 := (copyRel_respellWords ws 9 7 (by norm_num) xV h₅).word
  have hc8 := (copyRel_respellWords ws 9 8 (by norm_num) w h₄).word
  unfold cutCount
  simp only [completedOwner, completedMap, respellFrom, addresses, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil]
  rw [List.length_eq_zero_iff]
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨hcap, hinner, -⟩ := (mem_circleCutsOf _ listOne tsrc rail).mp hx
  obtain ⟨hca, hlt, -⟩ := (mem_capLetters _ rail).mp hcap
  simp only [capAddrs, List.nil_append, List.mem_singleton] at hca
  obtain ⟨a, j⟩ := x
  simp only at hca hlt
  subst hca
  refine not_innerLetter_completedShape (respellWords ws 9) listOne tsrc _ lc _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ hl ?_ hlt hinner
  · simp only [addresses, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · omega
  · omega
  · omega
  · omega
  · rw [show (0 + 2 + 2 + 2) * ws.length + xc = (5 + 1) * ws.length + xc by ring, hc5,
      show (0 + 2 + 2 + 2 + 1 + 1) * ws.length + xV = (7 + 1) * ws.length + xV by ring, hc7,
      show (0 + 2 + 2 + 2 + 1 + 1 + 1) * ws.length + w = (8 + 1) * ws.length + w by ring, hc8, hlen]

end Expr

/-! ## The owner seed -/

section Seed

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)

/-- **The owner seed has no circle cut** (Section 14): its owners are completed owners, whose coupons are no
tables of list `1` when the coupons of the fixed recipes of the entrance are not. -/
theorem SeedPlan.ownerState_nodeCutSum (inj : NamesInj seedName) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) (nx : ℕ → ℕ) (cyc : S.Cycles seedName nx)
    (pairing : S.Pairing) (layout : E.FixedLayout) (ty : EntranceTyped T E)
    (good : S.Good T E seedName (macroWord (S.macro T E seedName)))
    (hl : ∀ r, E.FixedRecipe r → ∀ c ∈ recipeTriples r, listOne c.1 = false) :
    nodeCutSum listOne tsrc rail (S.ownerState T E seedName).1.1 (S.ownerState T E seedName).1.2.2 = 0 := by
  have wf := S.ownerState_wellFormed T E inj darts nx cyc pairing states
  unfold nodeCutSum
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  rcases hv1 : v.1 with l | r'
  · simp [nodeCutCount, hv1]
  · have hfix : ∀ c ∈ recipeTriples r', listOne c.1 = false := by
      obtain ⟨k, hk, r, hn, rfl, -⟩ := S.ownerState_owner T E seedName hv hv1
      intro c hc
      rw [recipeTriples_shiftWords] at hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact hl r (S.nodes_fixedRecipe states _ (List.getElem_mem hk) r hn) c' hc'
    have hW := wf.recipes v hv r' hv1
    obtain ⟨lb, la, lc, e₀, xB, xA, xc, w, xV, rfl, -, -, -, h2, -⟩ :=
      S.ownerState_completed T E seedName states layout ty good pairing hv hv1
    have hlc : listOne lc = false := hfix (lc, e₀, xc) (by simp [completedOwner, completedMap, recipeTriples])
    simp only [nodeCutCount, hv1]
    refine Expr.cutCount_completedOwner _ listOne tsrc rail lb la lc e₀ xB xA xc xV w hlc hW ?_
    rw [h2, List.length_append]
    simp [WordNode.dualWord]

end Seed

end SymPlGH.Record.Direct
