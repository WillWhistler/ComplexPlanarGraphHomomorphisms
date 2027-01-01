module

public import SymPlGH.Paper.Section14PlusDenAlgebra
public import SymPlGH.Paper.Section14PlusDetachedExpand

/-!
# The expansion of a compressed expression with keys, as an expression with codes at every lift (proof of Lemma 14.36, with Lemma 14.43)

An expansion with the coordinates of its variables and a list of keys, read through a valuation in absolute names at
the lifts of its nodes, is an expression with codes at every lift (`keyedE`). At a composite or a tensor product one of
whose arms has no variables, all keys go to the other arm, whatever their number (`keyedE_comp_right`,
`keyedE_comp_left`, `keyedE_tensor_right`, `keyedE_tensor_left`); an expansion without variables carries no code
(`keyedE_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-! ## Keys at shifted coordinates -/

theorem coordKey_map_add (K : List PlusVarKey) {ps : List ℕ} (hnd : ps.Nodup) (c j : ℕ) :
    coordKey K (ps.map (· + c)) (j + c) = coordKey K ps j := by
  by_cases h : ∃ m : ℕ, ps[m]? = some j
  · obtain ⟨m, hm⟩ := h
    rw [coordKey_of_get hnd hm, coordKey_of_get (hnd.map (fun x y h => by simpa using h)) (m := m)
      (by simp [List.getElem?_map, hm])]
  · push_neg at h
    rw [coordKey_of_not h]
    apply coordKey_of_not
    intro m hm
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hm
    obtain ⟨x, hx, e⟩ := hm
    exact h m (by rw [hx]; congr 1; omega)

theorem coordKey_map_lt (K : List PlusVarKey) (ps : List ℕ) {c j : ℕ} (hj : j < c) :
    coordKey K (ps.map (· + c)) j = none := by
  apply coordKey_of_not
  intro m hm
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hm
  obtain ⟨x, -, e⟩ := hm
  omega

theorem armCoords_nil_right (a : ℕ) (pf : List ℕ) : armCoords a pf [] = pf.map (· + 1) := by
  simp [armCoords]

theorem armCoords_nil_left (a : ℕ) (pg : List ℕ) : armCoords a [] pg = pg.map (· + (1 + a)) := by
  simp [armCoords]

variable (Dt : PTData S d) (α : PlusVarKey → Option (Fin d))

/-- **An expansion with keys, read through a valuation at the lifts of its nodes.** -/
def keyedE {u v : List (Fin n)} (e : Expr S u v) (K : List PlusVarKey) (ps : List ℕ)
    (hps : ∀ p ∈ ps, p < Expr.arity e) : CodedE Dt u v :=
  ⟨e, fun ρ => Dt.keyCodesL ρ e α K ps, fun ρ j hj => by
    rw [keyCodesL_eq, coordKey_of_ge hps hj]; rfl⟩

theorem keyedE_den {u v : List (Fin n)} (e : Expr S u v) (K : List PlusVarKey) (ps : List ℕ)
    (hps : ∀ p ∈ ps, p < Expr.arity e) (ρ : Dt.H) :
    (keyedE Dt α e K ps hps).den ρ = Dt.den ρ e (Dt.keyCodesL ρ e α K ps) := rfl

theorem CodedE.ext' {u v : List (Fin n)} {x y : CodedE Dt u v} (he : x.e = y.e) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases he; cases hc; rfl

/-- An expansion without variables carries no code. -/
theorem keyedE_nil {u v : List (Fin n)} (e : Expr S u v) (K : List PlusVarKey) (hps : ∀ p ∈ ([] : List ℕ), p < Expr.arity e) :
    keyedE Dt α e K [] hps = CodedE.free e := by
  refine CodedE.ext' Dt rfl (funext fun ρ => funext fun j => ?_)
  show Dt.keyCodesL ρ e α K [] j = none
  rw [keyCodesL_eq, coordKey_of_not (fun m hm => by simp at hm)]
  rfl

theorem keyedE_comp_right {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (K : List PlusVarKey)
    (pf : List ℕ) (hnd : pf.Nodup) (hf : ∀ p ∈ pf, p < Expr.arity f)
    (h : ∀ p ∈ armCoords (Expr.arity f) pf [], p < Expr.arity (Expr.comp f g)) :
    keyedE Dt α (Expr.comp f g) K (armCoords (Expr.arity f) pf []) h = (keyedE Dt α f K pf hf).comp (CodedE.free g) := by
  refine CodedE.ext' Dt rfl (funext fun ρ => funext fun J => ?_)
  show Dt.keyCodesL ρ (Expr.comp f g) α K (armCoords (Expr.arity f) pf []) J =
    nodeCodes (Expr.arity f) (Dt.keyCodesL ρ f α K pf) noCodes J
  rw [armCoords_nil_right, keyCodesL_eq]
  cases J with
  | zero => rw [coordKey_map_lt K pf (by omega : 0 < 1)]; rfl
  | succ j =>
    rw [coordKey_map_add K hnd 1 j]
    simp only [nodeCodes]
    by_cases hj : j < Expr.arity f
    · rw [if_pos hj, keyCodesL_eq, show j + 1 = 1 + j by omega, coordCoupon_comp_left f g hj,
        coordLift_comp_left Dt.σ ρ f g hj]
    · rw [if_neg hj, coordKey_of_ge hf (not_lt.mp hj)]; rfl

theorem keyedE_comp_left {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (K : List PlusVarKey)
    (pg : List ℕ) (hnd : pg.Nodup) (hg : ∀ p ∈ pg, p < Expr.arity g)
    (h : ∀ p ∈ armCoords (Expr.arity f) [] pg, p < Expr.arity (Expr.comp f g)) :
    keyedE Dt α (Expr.comp f g) K (armCoords (Expr.arity f) [] pg) h = (CodedE.free f).comp (keyedE Dt α g K pg hg) := by
  refine CodedE.ext' Dt rfl (funext fun ρ => funext fun J => ?_)
  show Dt.keyCodesL ρ (Expr.comp f g) α K (armCoords (Expr.arity f) [] pg) J =
    nodeCodes (Expr.arity f) noCodes (Dt.keyCodesL ρ g α K pg) J
  rw [armCoords_nil_left, keyCodesL_eq]
  cases J with
  | zero => rw [coordKey_map_lt K pg (by omega : 0 < 1 + Expr.arity f)]; rfl
  | succ j =>
    simp only [nodeCodes]
    by_cases hj : j < Expr.arity f
    · rw [if_pos hj, coordKey_map_lt K pg (by omega : j + 1 < 1 + Expr.arity f)]; rfl
    · rw [if_neg hj]
      have e : j + 1 = (j - Expr.arity f) + (1 + Expr.arity f) := by omega
      rw [e, coordKey_map_add K hnd, keyCodesL_eq, ← e,
        show j + 1 = 1 + Expr.arity f + (j - Expr.arity f) by omega, coordCoupon_comp_right f g,
        coordLift_comp_right Dt.σ ρ f g]

theorem keyedE_tensor_right {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (K : List PlusVarKey)
    (pf : List ℕ) (hnd : pf.Nodup) (hf : ∀ p ∈ pf, p < Expr.arity f)
    (h : ∀ p ∈ armCoords (Expr.arity f) pf [], p < Expr.arity (Expr.tensor f g)) :
    keyedE Dt α (Expr.tensor f g) K (armCoords (Expr.arity f) pf []) h =
      (keyedE Dt α f K pf hf).tensor (CodedE.free g) := by
  refine CodedE.ext' Dt rfl (funext fun ρ => funext fun J => ?_)
  show Dt.keyCodesL ρ (Expr.tensor f g) α K (armCoords (Expr.arity f) pf []) J =
    nodeCodes (Expr.arity f) (Dt.keyCodesL (leftLift Dt.σ v' ρ) f α K pf) noCodes J
  rw [armCoords_nil_right, keyCodesL_eq]
  cases J with
  | zero => rw [coordKey_map_lt K pf (by omega : 0 < 1)]; rfl
  | succ j =>
    rw [coordKey_map_add K hnd 1 j]
    simp only [nodeCodes]
    by_cases hj : j < Expr.arity f
    · rw [if_pos hj, keyCodesL_eq, show j + 1 = 1 + j by omega, coordCoupon_tensor_left f g hj,
        coordLift_tensor_left Dt.σ ρ f g hj]
    · rw [if_neg hj, coordKey_of_ge hf (not_lt.mp hj)]; rfl

theorem keyedE_tensor_left {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (K : List PlusVarKey)
    (pg : List ℕ) (hnd : pg.Nodup) (hg : ∀ p ∈ pg, p < Expr.arity g)
    (h : ∀ p ∈ armCoords (Expr.arity f) [] pg, p < Expr.arity (Expr.tensor f g)) :
    keyedE Dt α (Expr.tensor f g) K (armCoords (Expr.arity f) [] pg) h =
      (CodedE.free f).tensor (keyedE Dt α g K pg hg) := by
  refine CodedE.ext' Dt rfl (funext fun ρ => funext fun J => ?_)
  show Dt.keyCodesL ρ (Expr.tensor f g) α K (armCoords (Expr.arity f) [] pg) J =
    nodeCodes (Expr.arity f) noCodes (Dt.keyCodesL ρ g α K pg) J
  rw [armCoords_nil_left, keyCodesL_eq]
  cases J with
  | zero => rw [coordKey_map_lt K pg (by omega : 0 < 1 + Expr.arity f)]; rfl
  | succ j =>
    simp only [nodeCodes]
    by_cases hj : j < Expr.arity f
    · rw [if_pos hj, coordKey_map_lt K pg (by omega : j + 1 < 1 + Expr.arity f)]; rfl
    · rw [if_neg hj]
      have e : j + 1 = (j - Expr.arity f) + (1 + Expr.arity f) := by omega
      rw [e, coordKey_map_add K hnd, keyCodesL_eq, ← e,
        show j + 1 = 1 + Expr.arity f + (j - Expr.arity f) by omega, coordCoupon_tensor_right f g,
        coordLift_tensor_right Dt.σ ρ f g]

end SymPlGH.Paper.Section14Record
