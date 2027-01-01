module

public import SymPlGH.Paper.Section14PlusRotDenCalc

/-!
# Laws of agreement at the unit (proof of Lemma 14.36, with Lemma 14.43)

The laws of the summed term at the unit, read on compressed expressions with keys (`DEq`):

* `deq_comp_assoc`, `deq_tensor_assoc`: associativity, the keys kept in their order;
* `deq_free`: expressions with no keys, equal words and equal values agree;
* `deq_comp_unit_right`, `deq_comp_unit_left`: composing with an expression of value one with no keys;
* `deq_whisker`: a tensor product is its second arm beside a unit, then its first arm beside a unit, the keys of the
  first arm moving behind those of the second (law (W));
* `deq_tensor_comm_bimod`: the first arm moves before the second, when it is right-linear and the second commutes with
  the left action and keeps the permutation of its words (law (6b) for bimodule parts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

theorem length_armCoords (a : ℕ) (p q : List ℕ) : (armCoords a p q).length = p.length + q.length := by
  simp [armCoords]

/-- Keys fit a composite when they fit its arms. -/
theorem KOk.comp {c₁ c₂ : CExpr S} {k₁ k₂ : List PlusVarKey} (h₁ : KOk X ws c₁ k₁) (h₂ : KOk X ws c₂ k₂) :
    KOk X ws (.comp c₁ c₂) (k₁ ++ k₂) := by
  intro E ps h
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, x₁⟩, p₁⟩
  · rw [expandVars_comp_none_left e1] at h; cases h
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨v₂, w, x₂⟩, p₂⟩
  · rw [expandVars_comp_none_right e2] at h; cases h
  by_cases hv : v₂ = v
  · subst hv
    rw [expandVars_comp_eqSome e1 e2, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, length_armCoords, List.length_append, h₁ _ _ e1, h₂ _ _ e2]
  · rw [expandVars_comp_ne e1 e2 hv] at h; cases h

/-- Keys fit a tensor product when they fit its arms. -/
theorem KOk.tensor {c₁ c₂ : CExpr S} {k₁ k₂ : List PlusVarKey} (h₁ : KOk X ws c₁ k₁) (h₂ : KOk X ws c₂ k₂) :
    KOk X ws (.tensor c₁ c₂) (k₁ ++ k₂) := by
  intro E ps h
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, x₁⟩, p₁⟩
  · rw [expandVars_tensor_none_left e1] at h; cases h
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨u₂, v₂, x₂⟩, p₂⟩
  · rw [expandVars_tensor_none_right e2] at h; cases h
  rw [expandVars_tensor_eqSome e1 e2, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2, length_armCoords, List.length_append, h₁ _ _ e1, h₂ _ _ e2]

/-- No keys fit an expression with no variables. -/
theorem kOk_nil_of {c : CExpr S} (h : ∀ E ps, CExpr.expandVars X ws c = some (E, ps) → ps = []) : KOk X ws c [] :=
  fun E ps he => by rw [h E ps he]; rfl

/-! ## Free parts -/

/-- **Expressions with no keys, equal words and equal values agree.** -/
theorem deq_free {c c' : CExpr S} {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {p p' : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, p)) (h' : CExpr.expandVars X ws c' = some (⟨u', v', e'⟩, p'))
    (hu : u = u') (hv : v = v') (hval : HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')) :
    DEq Dt X ws c [] c' [] := by
  subst hu hv
  intro ρ α
  exact denC_free_congr Dt X ws ρ α α h h' (eq_of_heq hval)

variable (Dt) in
/-- A part of value one with no code is the identity at the unit. -/
theorem den_unit {w : List (Fin n)} {e : Expr S w w} (he : Expr.value Dt.dim Dt.mat e = 1) (ρ : Dt.H) :
    Dt.den ρ e noCodes = 1 :=
  Dt.den_free_one ρ he

/-! ## Associativity -/

/-- **Associativity of composites**, the keys kept in their order. -/
theorem deq_comp_assoc (a b c : CExpr S) (ka kb kc : List PlusVarKey) (hka : KOk X ws a ka) (hkb : KOk X ws b kb) :
    DEq Dt X ws (.comp (.comp a b) c) (ka ++ kb ++ kc) (.comp a (.comp b c)) (ka ++ (kb ++ kc)) := by
  intro ρ α
  rcases ea : CExpr.expandVars X ws a with _ | ⟨⟨u, v, xa⟩, pa⟩
  · rw [denC_of_expand_none (expandVars_comp_none_left (expandVars_comp_none_left ea)),
      denC_of_expand_none (expandVars_comp_none_left ea)]
  rcases eb : CExpr.expandVars X ws b with _ | ⟨⟨vb, w, xb⟩, pb⟩
  · rw [denC_of_expand_none (expandVars_comp_none_left (expandVars_comp_none_right eb)),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_comp_none_left eb))]
  rcases ec : CExpr.expandVars X ws c with _ | ⟨⟨wc, x, xc⟩, pc⟩
  · rw [denC_of_expand_none (expandVars_comp_none_right ec),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_comp_none_right ec))]
  by_cases h1 : vb = v
  · subst h1
    have eab := expandVars_comp_eqSome ea eb
    by_cases h2 : wc = w
    · subst h2
      have ebc := expandVars_comp_eqSome eb ec
      have hab : (ka ++ kb).length = (armCoords (Expr.arity xa) pa pb).length := by
        rw [length_armCoords, List.length_append, hka _ _ ea, hkb _ _ eb]
      rw [denC_comp_eq Dt eab ec ρ α hab, denC_comp_eq Dt ea ebc ρ α (hka _ _ ea), Option.some.injEq]
      obtain ⟨na, ba⟩ := expandVars_nodup_lt ea
      obtain ⟨nb, bb⟩ := expandVars_nodup_lt eb
      obtain ⟨nc, -⟩ := expandVars_nodup_lt ec
      rw [keyCodesL_comp_nodeCodes Dt ρ xa xb α (hka _ _ ea) na nb ba,
        keyCodesL_comp_nodeCodes Dt ρ xb xc α (hkb _ _ eb) nb nc bb, denS_eq_iff]
      exact den_comp_assoc Dt ρ xa xb xc _ _ _
    · rw [denC_of_expand_none (expandVars_comp_ne eab ec h2)]
      rw [denC_of_expand_none (expandVars_comp_none_right (expandVars_comp_ne eb ec h2))]
  · rw [denC_of_expand_none (expandVars_comp_none_left (expandVars_comp_ne ea eb h1))]
    by_cases h2 : wc = w
    · subst h2
      rw [denC_of_expand_none (expandVars_comp_ne ea (expandVars_comp_eqSome eb ec) h1)]
    · rw [denC_of_expand_none (expandVars_comp_none_right (expandVars_comp_ne eb ec h2))]

/-- The codes of a node cut off at its arity, for a tensor product. -/
theorem cutCodes_arity_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (c₁ c₂ : ℕ → Option (Fin d)) :
    cutCodes (Expr.arity (Expr.tensor f g)) (nodeCodes (Expr.arity f) c₁ c₂) =
      nodeCodes (Expr.arity f) (cutCodes (Expr.arity f) c₁) (cutCodes (Expr.arity g) c₂) := by
  funext j
  rcases j with _ | j
  · simp [cutCodes]
  · show (if j + 1 < 1 + Expr.arity f + Expr.arity g then (if j < Expr.arity f then c₁ j else c₂ (j - Expr.arity f))
      else none) = if j < Expr.arity f then cutCodes (Expr.arity f) c₁ j else cutCodes (Expr.arity g) c₂ (j - Expr.arity f)
    unfold cutCodes
    split_ifs <;> first | rfl | omega

/-- The codes of a node cut off at its arity, for a composite. -/
theorem cutCodes_arity_comp {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (c₁ c₂ : ℕ → Option (Fin d)) :
    cutCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) c₁ c₂) =
      nodeCodes (Expr.arity f) (cutCodes (Expr.arity f) c₁) (cutCodes (Expr.arity g) c₂) := by
  funext j
  rcases j with _ | j
  · simp [cutCodes]
  · show (if j + 1 < 1 + Expr.arity f + Expr.arity g then (if j < Expr.arity f then c₁ j else c₂ (j - Expr.arity f))
      else none) = if j < Expr.arity f then cutCodes (Expr.arity f) c₁ j else cutCodes (Expr.arity g) c₂ (j - Expr.arity f)
    unfold cutCodes
    split_ifs <;> first | rfl | omega

/-! ## Laws of the summed term at the unit with parts of value one -/

section ExprLaws

variable (Dt)

/-- Composites depend on their arms through their summed terms at the unit. -/
theorem den_comp_congr (ρ : Dt.H) {u v w : List (Fin n)} (f f' : Expr S u v) (g g' : Expr S v w)
    (cf cg cf' cg' : ℕ → Option (Fin d))
    (hf : Dt.den ρ f (cutCodes (Expr.arity f) cf) = Dt.den ρ f' (cutCodes (Expr.arity f') cf'))
    (hg : Dt.den ρ g cg = Dt.den ρ g' cg') :
    Dt.den ρ (Expr.comp f g) (nodeCodes (Expr.arity f) cf cg) =
      Dt.den ρ (Expr.comp f' g') (nodeCodes (Expr.arity f') cf' cg') :=
  (denS_eq_iff Dt ρ ρ _ _ _ _).mp (denS_comp_congr Dt ρ f g f' g' cf cg cf' cg'
    ((denS_eq_iff Dt ρ ρ _ _ _ _).mpr hf) ((denS_eq_iff Dt ρ ρ _ _ _ _).mpr hg))

/-- Tensor products depend on their arms through their summed terms at the unit. -/
theorem den_tensor_congr (ρ : Dt.H) {u v u' v' : List (Fin n)} (f f' : Expr S u v) (g g' : Expr S u' v')
    (cf cg cf' cg' : ℕ → Option (Fin d))
    (hf : Dt.den (leftLift Dt.σ v' ρ) f (cutCodes (Expr.arity f) cf) =
      Dt.den (leftLift Dt.σ v' ρ) f' (cutCodes (Expr.arity f') cf'))
    (hg : Dt.den ρ g cg = Dt.den ρ g' cg') :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      Dt.den ρ (Expr.tensor f' g') (nodeCodes (Expr.arity f') cf' cg') :=
  (denS_eq_iff Dt ρ ρ _ _ _ _).mp (denS_tensor_congr Dt ρ f g f' g' cf cg cf' cg'
    ((denS_eq_iff Dt _ _ _ _ _ _).mpr hf) ((denS_eq_iff Dt ρ ρ _ _ _ _).mpr hg))

/-- **A part of value one on the left of a tensor product is the identity.** -/
theorem den_tensor_unit_left (ρ : Dt.H) {w u' v' : List (Fin n)} (e : Expr S w w)
    (he : Expr.value Dt.dim Dt.mat e = 1) (g : Expr S u' v') (cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.tensor e g) (nodeCodes (Expr.arity e) noCodes cg) =
      Dt.den ρ (Expr.tensor (Expr.id w) g) (nodeCodes 1 noCodes cg) :=
  den_tensor_congr Dt ρ e (Expr.id w) g g noCodes cg noCodes cg
    (by rw [cutCodes_noCodes, cutCodes_noCodes, den_unit Dt he, Dt.den_id]) rfl

/-- **A part of value one on the right of a tensor product is the identity.** -/
theorem den_tensor_unit_right (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (e : Expr S w w)
    (he : Expr.value Dt.dim Dt.mat e = 1) (cf : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.tensor f e) (nodeCodes (Expr.arity f) cf noCodes) =
      Dt.den ρ (Expr.tensor f (Expr.id w)) (nodeCodes (Expr.arity f) cf noCodes) :=
  den_tensor_congr Dt ρ f f e (Expr.id w) cf noCodes cf noCodes rfl (by rw [den_unit Dt he, Dt.den_id])

/-- **(W) with parts of value one**: a tensor product is its second arm beside a unit, then its first arm beside a
unit. -/
theorem den_whisker_unit (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (e₁ : Expr S u u) (e₂ : Expr S v' v') (h₁ : Expr.value Dt.dim Dt.mat e₁ = 1)
    (h₂ : Expr.value Dt.dim Dt.mat e₂ = 1) (cf cg : ℕ → Option (Fin d)) (hcg : cutCodes (Expr.arity g) cg = cg) :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      Dt.den ρ (Expr.comp (Expr.tensor e₁ g) (Expr.tensor f e₂))
        (nodeCodes (Expr.arity (Expr.tensor e₁ g)) (nodeCodes (Expr.arity e₁) noCodes cg)
          (nodeCodes (Expr.arity f) cf noCodes)) := by
  have hW := partDen_tensor_eq_whisker Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g cf cg
  rw [hcg] at hW
  refine hW.trans (den_comp_congr Dt ρ _ _ _ _ _ _ _ _ ?_ (den_tensor_unit_right Dt ρ f e₂ h₂ cf).symm)
  have hid := cutCodes_arity_tensor (Expr.id (S := S) u) g noCodes cg
  simp only [show Expr.arity (Expr.id (S := S) u) = 1 from rfl] at hid
  rw [hid, cutCodes_arity_tensor, cutCodes_noCodes, cutCodes_noCodes, hcg]
  exact (den_tensor_unit_left Dt ρ e₁ h₁ g cg).symm

/-- **(6b) with parts of value one for bimodule parts.** -/
theorem den_tensor_comm_unit (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (e₁ : Expr S v v) (e₂ : Expr S u' u') (h₁ : Expr.value Dt.dim Dt.mat e₁ = 1)
    (h₂ : Expr.value Dt.dim Dt.mat e₂ = 1) (cf cg : ℕ → Option (Fin d)) (hcf : cutCodes (Expr.arity f) cf = cf)
    (hperm : wordPerm Dt.σ u' = wordPerm Dt.σ v')
    (hf : DenRightLin Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr (leftLift Dt.σ u' ρ) f cf)
    (hg : DenLeftComm Dt.laws (Dt.den ρ g cg)) :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      Dt.den ρ (Expr.comp (Expr.tensor f e₂) (Expr.tensor e₁ g))
        (nodeCodes (Expr.arity (Expr.tensor f e₂)) (nodeCodes (Expr.arity f) cf noCodes)
          (nodeCodes (Expr.arity e₁) noCodes cg)) := by
  have h6 := partDen_tensor_comm_left_bimod Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
    Dt.complete Dt.readers_complete ρ f g cf cg hperm (by rw [hcf]; exact hf) hg
  refine h6.trans (den_comp_congr Dt ρ _ _ _ _ _ _ _ _ ?_ (den_tensor_unit_left Dt ρ e₁ h₁ g cg).symm)
  rw [cutCodes_arity_tensor, cutCodes_arity_tensor]
  simp only [cutCodes_noCodes]
  exact (den_tensor_unit_right Dt ρ f e₂ h₂ _).symm

/-- **(6a) with parts of value one**: a first arm with no prescribed code moves before the second. -/
theorem den_tensor_free_unit (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (e₁ : Expr S v v) (e₂ : Expr S u' u') (h₁ : Expr.value Dt.dim Dt.mat e₁ = 1)
    (h₂ : Expr.value Dt.dim Dt.mat e₂ = 1) (cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) noCodes cg) =
      Dt.den ρ (Expr.comp (Expr.tensor f e₂) (Expr.tensor e₁ g))
        (nodeCodes (Expr.arity (Expr.tensor f e₂)) noCodes (nodeCodes (Expr.arity e₁) noCodes cg)) := by
  have h6 := partDen_tensor_free_left Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
    Dt.complete Dt.readers_complete ρ f g cg
  refine h6.trans (den_comp_congr Dt ρ _ _ _ _ _ _ _ _ ?_ (den_tensor_unit_left Dt ρ e₁ h₁ g cg).symm)
  rw [cutCodes_noCodes, cutCodes_noCodes]
  have := den_tensor_unit_right Dt ρ f e₂ h₂ noCodes
  rw [show nodeCodes (Expr.arity f) (noCodes : ℕ → Option (Fin d)) noCodes = noCodes by
    funext j; rcases j with _ | j <;> simp [nodeCodes, noCodes]] at this
  exact this.symm

/-- **(1) with a part of value one**: a unit beside a composite is the composite of the unit beside its arms. -/
theorem den_unit_tensor_comp (ρ : Dt.H) {w u' v x : List (Fin n)} (e : Expr S w w)
    (he : Expr.value Dt.dim Dt.mat e = 1) (f : Expr S u' v) (g : Expr S v x) (cf cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.tensor e (Expr.comp f g)) (nodeCodes (Expr.arity e) noCodes (nodeCodes (Expr.arity f) cf cg)) =
      Dt.den ρ (Expr.comp (Expr.tensor e f) (Expr.tensor e g))
        (nodeCodes (Expr.arity (Expr.tensor e f)) (nodeCodes (Expr.arity e) noCodes cf)
          (nodeCodes (Expr.arity e) noCodes cg)) := by
  rw [den_tensor_unit_left Dt ρ e he]
  have h1 := partDen_tensor_id_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
    Dt.complete Dt.readers_complete ρ (u := w) f g cf cg
  refine h1.trans (den_comp_congr Dt ρ _ _ _ _ _ _ _ _ ?_ (den_tensor_unit_left Dt ρ e he g cg).symm)
  have hid := cutCodes_arity_tensor (Expr.id (S := S) w) f noCodes cf
  simp only [show Expr.arity (Expr.id (S := S) w) = 1 from rfl] at hid
  rw [hid, cutCodes_arity_tensor, cutCodes_noCodes, cutCodes_noCodes]
  exact (den_tensor_unit_left Dt ρ e he f _).symm

/-- **(2) with a part of value one**: a composite beside a unit is the composite of its arms beside the unit. -/
theorem den_comp_tensor_unit (ρ : Dt.H) {w u' v x : List (Fin n)} (e : Expr S w w)
    (he : Expr.value Dt.dim Dt.mat e = 1) (f : Expr S u' v) (g : Expr S v x) (cf cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.tensor (Expr.comp f g) e) (nodeCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) cf cg)
        noCodes) =
      Dt.den ρ (Expr.comp (Expr.tensor f e) (Expr.tensor g e))
        (nodeCodes (Expr.arity (Expr.tensor f e)) (nodeCodes (Expr.arity f) cf noCodes)
          (nodeCodes (Expr.arity g) cg noCodes)) := by
  rw [den_tensor_unit_right Dt ρ (Expr.comp f g) e he]
  have h2 := partDen_tensor_comp_id Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
    Dt.complete Dt.readers_complete ρ (u := w) f g cf cg
  refine h2.trans (den_comp_congr Dt ρ _ _ _ _ _ _ _ _ ?_ (den_tensor_unit_right Dt ρ g e he cg).symm)
  rw [cutCodes_arity_tensor, cutCodes_arity_tensor]
  simp only [cutCodes_noCodes]
  exact (den_tensor_unit_right Dt ρ f e he _).symm

end ExprLaws

/-! ## Laws on compressed expressions with keys -/

variable (Dt X ws) in
/-- **An expression of value one with no keys** on the word `w`. -/
def UnitOn (c : CExpr S) (w : List (Fin n)) : Prop :=
  ∃ e : Expr S w w, CExpr.expandVars X ws c = some (⟨w, w, e⟩, []) ∧ Expr.value Dt.dim Dt.mat e = 1

variable (Dt X ws) in
/-- **Right-linear** at every lift and valuation. -/
def RLc (c : CExpr S) (k : List PlusVarKey) : Prop :=
  ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) (u v : List (Fin n)) (x : Expr S u v) (p : List ℕ),
    CExpr.expandVars X ws c = some (⟨u, v, x⟩, p) →
      DenRightLin Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ x (Dt.keyCodesL ρ x α k p)

variable (Dt X ws) in
/-- **Commuting with the left action** at every lift and valuation. -/
def LCc (c : CExpr S) (k : List PlusVarKey) : Prop :=
  ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) (u v : List (Fin n)) (x : Expr S u v) (p : List ℕ),
    CExpr.expandVars X ws c = some (⟨u, v, x⟩, p) → DenLeftComm Dt.laws (Dt.den ρ x (Dt.keyCodesL ρ x α k p))

variable (Dt X ws) in
/-- **Keeping the permutation of its words.** -/
def UTc (c : CExpr S) : Prop :=
  ∀ (u v : List (Fin n)) (x : Expr S u v) (p : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, x⟩, p) →
    wordPerm Dt.σ u = wordPerm Dt.σ v

/-- **(W) on compressed expressions**: a tensor product agrees with its second arm beside a unit, then its first arm
beside a unit, the keys of the first arm moving behind those of the second. -/
theorem deq_whisker (a b ia ib : CExpr S) (ka kb : List PlusVarKey) (hka : KOk X ws a ka) (hkb : KOk X ws b kb)
    (hia : ∀ u v x p, CExpr.expandVars X ws a = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ia u)
    (hib : ∀ u v x p, CExpr.expandVars X ws b = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ib v) :
    DEq Dt X ws (.tensor a b) (ka ++ kb) (.comp (.tensor ia b) (.tensor a ib)) (([] ++ kb) ++ (ka ++ [])) := by
  intro ρ α
  rcases ea : CExpr.expandVars X ws a with _ | ⟨⟨u, v, xa⟩, pa⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left ea),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_tensor_none_left ea))]
  rcases eb : CExpr.expandVars X ws b with _ | ⟨⟨u', v', xb⟩, pb⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right eb),
      denC_of_expand_none (expandVars_comp_none_left (expandVars_tensor_none_right eb))]
  obtain ⟨e₁, he₁, hv₁⟩ := hia _ _ _ _ ea
  obtain ⟨e₂, he₂, hv₂⟩ := hib _ _ _ _ eb
  have t1 := expandVars_tensor_eqSome he₁ eb
  have t2 := expandVars_tensor_eqSome ea he₂
  rw [denC_tensor_eq Dt ea eb ρ α (hka _ _ ea), denC_comp_eq Dt t1 t2 ρ α (by simp [length_armCoords, hkb _ _ eb]),
    Option.some.injEq]
  obtain ⟨na, ba⟩ := expandVars_nodup_lt ea
  obtain ⟨nb, bb⟩ := expandVars_nodup_lt eb
  rw [keyCodesL_tensor_nodeCodes Dt ρ e₁ xb α rfl List.nodup_nil nb (by simp),
    keyCodesL_tensor_nodeCodes Dt ρ xa e₂ α (hka _ _ ea) na List.nodup_nil ba, keyCodesL_nil, keyCodesL_nil,
    denS_eq_iff]
  exact den_whisker_unit Dt ρ xa xb e₁ e₂ hv₁ hv₂ _ _ (keyCodesL_cut Dt ρ xb α kb bb)

/-- **(6b) on compressed expressions for bimodule parts**: the first arm moves before the second, when it is
right-linear and the second commutes with the left action and keeps the permutation of its words. -/
theorem deq_tensor_comm (a b ia ib : CExpr S) (ka kb : List PlusVarKey) (hka : KOk X ws a ka)
    (hia : ∀ u v x p, CExpr.expandVars X ws a = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ia v)
    (hib : ∀ u v x p, CExpr.expandVars X ws b = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ib u)
    (hra : RLc Dt X ws a ka) (hlb : LCc Dt X ws b kb) (hub : UTc Dt X ws b) :
    DEq Dt X ws (.tensor a b) (ka ++ kb) (.comp (.tensor a ib) (.tensor ia b)) ((ka ++ []) ++ ([] ++ kb)) := by
  intro ρ α
  rcases ea : CExpr.expandVars X ws a with _ | ⟨⟨u, v, xa⟩, pa⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left ea),
      denC_of_expand_none (expandVars_comp_none_left (expandVars_tensor_none_left ea))]
  rcases eb : CExpr.expandVars X ws b with _ | ⟨⟨u', v', xb⟩, pb⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right eb),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_tensor_none_right eb))]
  obtain ⟨e₁, he₁, hv₁⟩ := hia _ _ _ _ ea
  obtain ⟨e₂, he₂, hv₂⟩ := hib _ _ _ _ eb
  have hperm := hub _ _ _ _ eb
  have hl : leftLift Dt.σ u' ρ = leftLift Dt.σ v' ρ := by simp [leftLift, hperm]
  have t1 := expandVars_tensor_eqSome ea he₂
  have t2 := expandVars_tensor_eqSome he₁ eb
  rw [denC_tensor_eq Dt ea eb ρ α (hka _ _ ea),
    denC_comp_eq Dt t1 t2 ρ α (by simp [length_armCoords, hka _ _ ea]), Option.some.injEq]
  obtain ⟨na, ba⟩ := expandVars_nodup_lt ea
  obtain ⟨nb, bb⟩ := expandVars_nodup_lt eb
  rw [keyCodesL_tensor_nodeCodes Dt ρ xa e₂ α (hka _ _ ea) na List.nodup_nil ba,
    keyCodesL_tensor_nodeCodes Dt ρ e₁ xb α rfl List.nodup_nil nb (by simp), keyCodesL_nil, keyCodesL_nil,
    denS_eq_iff, ← hl]
  exact den_tensor_comm_unit Dt ρ xa xb e₁ e₂ hv₁ hv₂ _ _ (keyCodesL_cut Dt _ xa α ka ba) hperm
    (hra _ α _ _ _ _ ea) (hlb ρ α _ _ _ _ eb)

/-- **(6a) on compressed expressions**: a first arm with no keys moves before the second. -/
theorem deq_tensor_free (a b ia ib : CExpr S) (kb : List PlusVarKey) (hka : KOk X ws a [])
    (hia : ∀ u v x p, CExpr.expandVars X ws a = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ia v)
    (hib : ∀ u v x p, CExpr.expandVars X ws b = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ib u) :
    DEq Dt X ws (.tensor a b) ([] ++ kb) (.comp (.tensor a ib) (.tensor ia b)) (([] ++ []) ++ ([] ++ kb)) := by
  intro ρ α
  rcases ea : CExpr.expandVars X ws a with _ | ⟨⟨u, v, xa⟩, pa⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left ea),
      denC_of_expand_none (expandVars_comp_none_left (expandVars_tensor_none_left ea))]
  rcases eb : CExpr.expandVars X ws b with _ | ⟨⟨u', v', xb⟩, pb⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right eb),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_tensor_none_right eb))]
  obtain ⟨e₁, he₁, hv₁⟩ := hia _ _ _ _ ea
  obtain ⟨e₂, he₂, hv₂⟩ := hib _ _ _ _ eb
  have t1 := expandVars_tensor_eqSome ea he₂
  have t2 := expandVars_tensor_eqSome he₁ eb
  rw [denC_tensor_eq Dt ea eb ρ α (hka _ _ ea),
    denC_comp_eq Dt t1 t2 ρ α (by simp [length_armCoords, hka _ _ ea]), Option.some.injEq]
  obtain ⟨na, ba⟩ := expandVars_nodup_lt ea
  obtain ⟨nb, bb⟩ := expandVars_nodup_lt eb
  rw [keyCodesL_tensor_nodeCodes Dt ρ xa e₂ α (hka _ _ ea) na List.nodup_nil ba,
    keyCodesL_tensor_nodeCodes Dt ρ e₁ xb α rfl List.nodup_nil nb (by simp), keyCodesL_nil, keyCodesL_nil,
    keyCodesL_nil, keyCodesL_nil, denS_eq_iff]
  have hnn : nodeCodes (Expr.arity xa) (noCodes : ℕ → Option (Fin d)) noCodes = noCodes := by
    funext j; rcases j with _ | j <;> simp [nodeCodes, noCodes]
  rw [hnn]
  exact den_tensor_free_unit Dt ρ xa xb e₁ e₂ hv₁ hv₂ _

/-- **(1) on compressed expressions**: a unit beside a composite agrees with the composite of the unit beside its
arms. -/
theorem deq_unit_comp (ia f g : CExpr S) (kf kg : List PlusVarKey) {w : List (Fin n)} (hia : UnitOn Dt X ws ia w)
    (hkf : KOk X ws f kf) :
    DEq Dt X ws (.tensor ia (.comp f g)) ([] ++ (kf ++ kg)) (.comp (.tensor ia f) (.tensor ia g))
      (([] ++ kf) ++ ([] ++ kg)) := by
  intro ρ α
  obtain ⟨e, he, hv⟩ := hia
  rcases ef : CExpr.expandVars X ws f with _ | ⟨⟨u', v, xf⟩, pf⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right (expandVars_comp_none_left ef)),
      denC_of_expand_none (expandVars_comp_none_left (expandVars_tensor_none_right ef))]
  rcases eg : CExpr.expandVars X ws g with _ | ⟨⟨vg, x, xg⟩, pg⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right (expandVars_comp_none_right eg)),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_tensor_none_right eg))]
  by_cases hvg : vg = v
  · subst hvg
    have c1 := expandVars_comp_eqSome ef eg
    have t1 := expandVars_tensor_eqSome he ef
    have t2 := expandVars_tensor_eqSome he eg
    obtain ⟨nf, bf⟩ := expandVars_nodup_lt ef
    obtain ⟨ng, bg⟩ := expandVars_nodup_lt eg
    rw [denC_tensor_eq Dt he c1 ρ α rfl, denC_comp_eq Dt t1 t2 ρ α (by simp [length_armCoords, hkf _ _ ef]),
      Option.some.injEq, keyCodesL_comp_nodeCodes Dt ρ xf xg α (hkf _ _ ef) nf ng bf,
      keyCodesL_tensor_nodeCodes Dt ρ e xf α rfl List.nodup_nil nf (by simp),
      keyCodesL_tensor_nodeCodes Dt ρ e xg α rfl List.nodup_nil ng (by simp), keyCodesL_nil, keyCodesL_nil,
      denS_eq_iff]
    exact den_unit_tensor_comp Dt ρ e hv xf xg _ _
  · rw [denC_of_expand_none (expandVars_tensor_none_right (expandVars_comp_ne ef eg hvg)),
      denC_of_expand_none (expandVars_comp_ne (expandVars_tensor_eqSome he ef) (expandVars_tensor_eqSome he eg)
        (fun h => hvg (List.append_cancel_left h)))]

/-- **(2) on compressed expressions**: a composite beside a unit agrees with the composite of its arms beside the
unit. -/
theorem deq_comp_unit (f g ib : CExpr S) (kf kg : List PlusVarKey) {w : List (Fin n)} (hib : UnitOn Dt X ws ib w)
    (hkf : KOk X ws f kf) (hkg : KOk X ws g kg) :
    DEq Dt X ws (.tensor (.comp f g) ib) ((kf ++ kg) ++ []) (.comp (.tensor f ib) (.tensor g ib))
      ((kf ++ []) ++ (kg ++ [])) := by
  intro ρ α
  obtain ⟨e, he, hv⟩ := hib
  rcases ef : CExpr.expandVars X ws f with _ | ⟨⟨u', v, xf⟩, pf⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left (expandVars_comp_none_left ef)),
      denC_of_expand_none (expandVars_comp_none_left (expandVars_tensor_none_left ef))]
  rcases eg : CExpr.expandVars X ws g with _ | ⟨⟨vg, x, xg⟩, pg⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left (expandVars_comp_none_right eg)),
      denC_of_expand_none (expandVars_comp_none_right (expandVars_tensor_none_left eg))]
  by_cases hvg : vg = v
  · subst hvg
    have c1 := expandVars_comp_eqSome ef eg
    have t1 := expandVars_tensor_eqSome ef he
    have t2 := expandVars_tensor_eqSome eg he
    obtain ⟨nf, bf⟩ := expandVars_nodup_lt ef
    obtain ⟨ng, bg⟩ := expandVars_nodup_lt eg
    rw [denC_tensor_eq Dt c1 he ρ α (by simp [length_armCoords, hkf _ _ ef, hkg _ _ eg]),
      denC_comp_eq Dt t1 t2 ρ α (by simp [length_armCoords, hkf _ _ ef]),
      Option.some.injEq, keyCodesL_comp_nodeCodes Dt _ xf xg α (hkf _ _ ef) nf ng bf,
      keyCodesL_tensor_nodeCodes Dt ρ xf e α (hkf _ _ ef) nf List.nodup_nil bf,
      keyCodesL_tensor_nodeCodes Dt ρ xg e α (hkg _ _ eg) ng List.nodup_nil bg, keyCodesL_nil, denS_eq_iff]
    exact den_comp_tensor_unit Dt ρ e hv xf xg _ _
  · rw [denC_of_expand_none (expandVars_tensor_none_left (expandVars_comp_ne ef eg hvg)),
      denC_of_expand_none (expandVars_comp_ne (expandVars_tensor_eqSome ef he) (expandVars_tensor_eqSome eg he)
        (fun h => hvg (List.append_cancel_right h)))]

/-- **Associativity of tensor products** on compressed expressions, the keys kept in their order. -/
theorem deq_tensor_assoc (a b c : CExpr S) (ka kb kc : List PlusVarKey) (hka : KOk X ws a ka)
    (hkb : KOk X ws b kb) :
    DEq Dt X ws (.tensor (.tensor a b) c) ((ka ++ kb) ++ kc) (.tensor a (.tensor b c)) (ka ++ (kb ++ kc)) := by
  intro ρ α
  rcases ea : CExpr.expandVars X ws a with _ | ⟨⟨u, v, xa⟩, pa⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left (expandVars_tensor_none_left ea)),
      denC_of_expand_none (expandVars_tensor_none_left ea)]
  rcases eb : CExpr.expandVars X ws b with _ | ⟨⟨u', v', xb⟩, pb⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left (expandVars_tensor_none_right eb)),
      denC_of_expand_none (expandVars_tensor_none_right (expandVars_tensor_none_left eb))]
  rcases ec : CExpr.expandVars X ws c with _ | ⟨⟨u'', v'', xc⟩, pc⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right ec),
      denC_of_expand_none (expandVars_tensor_none_right (expandVars_tensor_none_right ec))]
  have tab := expandVars_tensor_eqSome ea eb
  have tbc := expandVars_tensor_eqSome eb ec
  obtain ⟨na, ba⟩ := expandVars_nodup_lt ea
  obtain ⟨nb, bb⟩ := expandVars_nodup_lt eb
  obtain ⟨nc, -⟩ := expandVars_nodup_lt ec
  rw [denC_tensor_eq Dt tab ec ρ α (by simp [length_armCoords, hka _ _ ea, hkb _ _ eb]),
    denC_tensor_eq Dt ea tbc ρ α (hka _ _ ea), Option.some.injEq,
    keyCodesL_tensor_nodeCodes Dt _ xa xb α (hka _ _ ea) na nb ba,
    keyCodesL_tensor_nodeCodes Dt ρ xb xc α (hkb _ _ eb) nb nc bb, leftLift_append]
  exact denS_tensor_assoc Dt ρ xa xb xc _ _ _

variable (Dt) in
/-- Composing after a part of value one. -/
theorem den_comp_unit_right (ρ : Dt.H) {u v : List (Fin n)} (f : Expr S u v) (e : Expr S v v)
    (he : Expr.value Dt.dim Dt.mat e = 1) (cf : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.comp f e) (nodeCodes (Expr.arity f) cf noCodes) = Dt.den ρ f (cutCodes (Expr.arity f) cf) := by
  rw [Dt.den_comp ρ f e _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, den_unit Dt he, Matrix.one_mul]

variable (Dt) in
/-- Composing before a part of value one. -/
theorem den_comp_unit_left (ρ : Dt.H) {u w : List (Fin n)} (e : Expr S u u) (g : Expr S u w)
    (he : Expr.value Dt.dim Dt.mat e = 1) (cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.comp e g) (nodeCodes (Expr.arity e) noCodes cg) = Dt.den ρ g cg := by
  rw [Dt.den_comp ρ e g _ rfl, cArmL_nodeCodes e rfl, cArmR_nodeCodes e rfl, cutCodes_noCodes, den_unit Dt he,
    Matrix.mul_one]

/-- **Composing after a unit** on compressed expressions. -/
theorem deq_comp_unit_right (c₁ c₂ : CExpr S) (k₁ : List PlusVarKey) (hk : KOk X ws c₁ k₁)
    (hu : ∀ u v x p, CExpr.expandVars X ws c₁ = some (⟨u, v, x⟩, p) → UnitOn Dt X ws c₂ v) :
    DEq Dt X ws (.comp c₁ c₂) (k₁ ++ []) c₁ k₁ := by
  intro ρ α
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, x⟩, p⟩
  · rw [denC_of_expand_none (expandVars_comp_none_left e1), denC_of_expand_none e1]
  obtain ⟨e, he, hv⟩ := hu _ _ _ _ e1
  obtain ⟨-, b⟩ := expandVars_nodup_lt e1
  rw [denC_comp_eq Dt e1 he ρ α (hk _ _ e1), denC_some e1, keyCodesL_nil, Option.some.injEq, denS_eq_iff,
    den_comp_unit_right Dt ρ x e hv, keyCodesL_cut Dt ρ x α k₁ b]

/-- **Composing before a unit** on compressed expressions. -/
theorem deq_comp_unit_left (c₁ c₂ : CExpr S) (k₂ : List PlusVarKey)
    (hu : ∀ u v x p, CExpr.expandVars X ws c₂ = some (⟨u, v, x⟩, p) → UnitOn Dt X ws c₁ u) :
    DEq Dt X ws (.comp c₁ c₂) ([] ++ k₂) c₂ k₂ := by
  intro ρ α
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨u, v, x⟩, p⟩
  · rw [denC_of_expand_none (expandVars_comp_none_right e2), denC_of_expand_none e2]
  obtain ⟨e, he, hv⟩ := hu _ _ _ _ e2
  rw [denC_comp_eq Dt he e2 ρ α rfl, denC_some e2, keyCodesL_nil, Option.some.injEq, denS_eq_iff,
    den_comp_unit_left Dt ρ e x hv]

/-- **A unit on the empty word on the right of a tensor product** on compressed expressions. -/
theorem deq_tensor_nil_right (c₁ c₂ : CExpr S) (k₁ : List PlusVarKey) (hk : KOk X ws c₁ k₁)
    (hu : UnitOn Dt X ws c₂ []) : DEq Dt X ws (.tensor c₁ c₂) (k₁ ++ []) c₁ k₁ := by
  intro ρ α
  obtain ⟨e, he, hv⟩ := hu
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, x⟩, p⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left e1), denC_of_expand_none e1]
  obtain ⟨-, b⟩ := expandVars_nodup_lt e1
  rw [denC_tensor_eq Dt e1 he ρ α (hk _ _ e1), denC_some e1, keyCodesL_nil, Option.some.injEq, leftLift_nil,
    denS_tensor_nil_right Dt ρ x e hv, keyCodesL_cut Dt ρ x α k₁ b]

/-- **A unit on the empty word on the left of a tensor product** on compressed expressions. -/
theorem deq_tensor_nil_left (c₁ c₂ : CExpr S) (k₂ : List PlusVarKey) (hu : UnitOn Dt X ws c₁ []) :
    DEq Dt X ws (.tensor c₁ c₂) ([] ++ k₂) c₂ k₂ := by
  intro ρ α
  obtain ⟨e, he, hv⟩ := hu
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨u, v, x⟩, p⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right e2), denC_of_expand_none e2]
  rw [denC_tensor_eq Dt he e2 ρ α rfl, denC_some e2, keyCodesL_nil, Option.some.injEq,
    denS_tensor_nil_left Dt ρ e x hv]

end SymPlGH.Paper.Section14Record
