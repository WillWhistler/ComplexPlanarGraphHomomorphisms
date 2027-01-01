module

public import SymPlGH.Paper.Section14PlusDenAlgebra
public import SymPlGH.Paper.Section14PlusRotDenC

/-!
# Compressed expressions with keys as expressions with codes at every lift (proof of Lemma 14.36, with Lemma 14.43)

A compressed expression `c` with a list of keys `ks` and a valuation `α` in absolute names **codes** an expression with
codes at every lift `x` (`CodesC`) when `c` expands to the expression of `x` and the codes of `x` at the lift `ρ` are
those that `α` prescribes through the keys, read at the lifts of the nodes (`PTData.keyCodesL`), with as many keys as
variables. Composites and tensor products of compressed expressions code the composites and tensor products
(`codesC_comp`, `codesC_tensor`), so the summed terms at the unit of two compressed expressions with keys agree where
the expressions they code are alike (`denC_eq_of_alike`). An expansion of a composite or of a tensor product is the
composite or the tensor product of expansions of its arms (`expandVars_comp_inv`, `expandVars_tensor_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

/-- **A compressed expression with keys codes an expression with codes at every lift**: it expands to its expression,
with as many keys as variables, and the codes at every lift are those of the valuation through the keys. -/
def CodesC (c : CExpr S) (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) {u v : List (Fin n)}
    (x : CodedE Dt u v) : Prop :=
  ∃ ps : List ℕ, CExpr.expandVars X ws c = some (⟨u, v, x.e⟩, ps) ∧ ks.length = ps.length ∧
    ∀ ρ, x.c ρ = Dt.keyCodesL ρ x.e α ks ps

variable {Dt X ws}

/-- **The expression coded by an expansion**, with the codes of the valuation through the keys. -/
def CodedE.ofKeys {u v : List (Fin n)} (e : Expr S u v) (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey)
    (ps : List ℕ) (hb : ∀ p ∈ ps, p < Expr.arity e) : CodedE Dt u v :=
  ⟨e, fun ρ => Dt.keyCodesL ρ e α ks ps, fun ρ j hj => by
    rw [keyCodesL_eq, coordKey_of_ge hb hj]
    rfl⟩

/-- **An expansion codes its expression** with the codes of the valuation through the keys. -/
theorem codesC_ofKeys {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey} {u v : List (Fin n)}
    {e : Expr S u v} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) (hl : ks.length = ps.length) :
    CodesC Dt X ws c α ks (CodedE.ofKeys (Dt := Dt) e α ks ps (expandVars_nodup_bound X ws h).2) :=
  ⟨ps, h, hl, fun _ => rfl⟩

/-- **The summed term at the unit of a coding expression** is that of the coded expression. -/
theorem denC_of_codesC {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey} {u v : List (Fin n)}
    {x : CodedE Dt u v} (h : CodesC Dt X ws c α ks x) (ρ : Dt.H) : Dt.denC X ws ρ c α ks = some ⟨u, v, x.den ρ⟩ := by
  obtain ⟨ps, he, -, hc⟩ := h
  rw [denC_of_expand Dt X ws he]
  unfold CodedE.den
  rw [hc ρ]

/-- **Two compressed expressions with keys coding alike expressions have the same summed terms at the unit.** -/
theorem denC_eq_of_alike {c c' : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks ks' : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'} (hx : CodesC Dt X ws c α ks x)
    (hy : CodesC Dt X ws c' α ks' y) (h : x.Alike y) (ρ : Dt.H) :
    Dt.denC X ws ρ c α ks = Dt.denC X ws ρ c' α ks' := by
  obtain ⟨rfl, rfl, hd⟩ := h
  rw [denC_of_codesC hx, denC_of_codesC hy, eq_of_heq (hd ρ)]

/-- **A composite codes the composite** of the expressions its arms code. -/
theorem codesC_comp {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w} (hx : CodesC Dt X ws f α kf x)
    (hy : CodesC Dt X ws g α kg y) : CodesC Dt X ws (.comp f g) α (kf ++ kg) (x.comp y) := by
  obtain ⟨pf, hf, lf, cf⟩ := hx
  obtain ⟨pg, hg, lg, cg⟩ := hy
  obtain ⟨nf, bf⟩ := expandVars_nodup_bound X ws hf
  obtain ⟨ng, -⟩ := expandVars_nodup_bound X ws hg
  refine ⟨armCoords (Expr.arity x.e) pf pg, ?_, ?_, fun ρ => ?_⟩
  · simp only [CExpr.expandVars, hf, hg, dite_true]
    rfl
  · simp [armCoords, lf, lg]
  · show nodeCodes _ (x.c ρ) (y.c ρ) = _
    rw [cf ρ, cg ρ]
    exact (keyCodesL_comp_nodeCodes Dt ρ x.e y.e α lf nf ng bf).symm

/-- **A tensor product codes the tensor product** of the expressions its arms code. -/
theorem codesC_tensor {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'} (hx : CodesC Dt X ws f α kf x)
    (hy : CodesC Dt X ws g α kg y) : CodesC Dt X ws (.tensor f g) α (kf ++ kg) (x.tensor y) := by
  obtain ⟨pf, hf, lf, cf⟩ := hx
  obtain ⟨pg, hg, lg, cg⟩ := hy
  obtain ⟨nf, bf⟩ := expandVars_nodup_bound X ws hf
  obtain ⟨ng, -⟩ := expandVars_nodup_bound X ws hg
  refine ⟨armCoords (Expr.arity x.e) pf pg, ?_, ?_, fun ρ => ?_⟩
  · simp only [CExpr.expandVars, hf, hg]
    rfl
  · simp [armCoords, lf, lg]
  · show nodeCodes _ (x.c (leftLift Dt.σ v' ρ)) (y.c ρ) = _
    rw [cf, cg ρ]
    exact (keyCodesL_tensor_nodeCodes Dt ρ x.e y.e α lf nf ng bf).symm

/-- **An expansion of a composite** is the composite of expansions of its arms. -/
theorem expandVars_comp_inv {f g : CExpr S} {E : Σ u v, Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    ∃ (u v w : List (Fin n)) (ef : Expr S u v) (eg : Expr S v w) (pf pg : List ℕ),
      CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg) ∧
        E = ⟨u, w, Expr.comp ef eg⟩ ∧ ps = armCoords (Expr.arity ef) pf pg := by
  simp only [CExpr.expandVars] at h
  rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
  · simp [hf] at h
  rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨v', w, eg⟩, pg⟩
  · simp [hf, hg] at h
  simp only [hf, hg] at h
  split_ifs at h with hv
  subst hv
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨u, v', w, ef, eg, pf, pg, rfl, rfl, rfl, rfl⟩

/-- **An expansion of a tensor product** is the tensor product of expansions of its arms. -/
theorem expandVars_tensor_inv {f g : CExpr S} {E : Σ u v, Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    ∃ (u v u' v' : List (Fin n)) (ef : Expr S u v) (eg : Expr S u' v') (pf pg : List ℕ),
      CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨u', v', eg⟩, pg) ∧
        E = ⟨u ++ u', v ++ v', Expr.tensor ef eg⟩ ∧ ps = armCoords (Expr.arity ef) pf pg := by
  simp only [CExpr.expandVars] at h
  rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
  · simp [hf] at h
  rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨u', v', eg⟩, pg⟩
  · simp [hf, hg] at h
  simp only [hf, hg] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨u, v, u', v', ef, eg, pf, pg, rfl, rfl, rfl, rfl⟩


/-! ## Coding up to alikeness -/

/-- **A compressed expression with keys codes an expression up to alikeness**: it codes an expression alike to it. -/
def CodesA (c : CExpr S) (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) {u v : List (Fin n)}
    (x : CodedE Dt u v) : Prop :=
  ∃ (u₀ v₀ : List (Fin n)) (z : CodedE Dt u₀ v₀), CodesC Dt X ws c α ks z ∧ z.Alike x

theorem CodesA.of_codesC {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin n)} {x : CodedE Dt u v} (h : CodesC Dt X ws c α ks x) : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x :=
  ⟨u, v, x, h, CodedE.Alike.refl x⟩

theorem CodesA.alike {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {x' : CodedE Dt u' v'} (h : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x)
    (hx : x.Alike x') : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x' := by
  obtain ⟨u₀, v₀, z, hz, ha⟩ := h
  exact ⟨u₀, v₀, z, hz, ha.trans hx⟩

/-- **The summed term at the unit of an expression coding up to alikeness.** -/
theorem denC_of_codesA {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin n)} {x : CodedE Dt u v} (h : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x) (ρ : Dt.H) :
    Dt.denC X ws ρ c α ks = some ⟨u, v, x.den ρ⟩ := by
  obtain ⟨u₀, v₀, z, hz, rfl, rfl, hd⟩ := h
  rw [denC_of_codesC hz, eq_of_heq (hd ρ)]

/-- **Two expressions coding alike expressions have the same summed terms at the unit.** -/
theorem denC_eq_of_codesA {c c' : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks ks' : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'} (hx : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x)
    (hy : CodesA (Dt := Dt) (X := X) (ws := ws) c' α ks' y) (h : x.Alike y) (ρ : Dt.H) :
    Dt.denC X ws ρ c α ks = Dt.denC X ws ρ c' α ks' := by
  obtain ⟨rfl, rfl, hd⟩ := h
  rw [denC_of_codesA hx, denC_of_codesA hy, eq_of_heq (hd ρ)]

/-- **A composite codes the composite** of expressions alike to those its arms code. -/
theorem CodesA.comp {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w} (hx : CodesA (Dt := Dt) (X := X) (ws := ws) f α kf x)
    (hy : CodesA (Dt := Dt) (X := X) (ws := ws) g α kg y) :
    CodesA (Dt := Dt) (X := X) (ws := ws) (.comp f g) α (kf ++ kg) (x.comp y) := by
  obtain ⟨u₀, v₀, z, hz, hzu, hzv, hzd⟩ := hx
  obtain ⟨v₁, w₁, t, ht, htv, htw, htd⟩ := hy
  subst hzu hzv htv htw
  exact ⟨_, _, z.comp t, codesC_comp hz ht, CodedE.Alike.comp ⟨rfl, rfl, hzd⟩ ⟨rfl, rfl, htd⟩⟩

/-- **A tensor product codes the tensor product** of expressions alike to those its arms code. -/
theorem CodesA.tensor {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    (hx : CodesA (Dt := Dt) (X := X) (ws := ws) f α kf x) (hy : CodesA (Dt := Dt) (X := X) (ws := ws) g α kg y) :
    CodesA (Dt := Dt) (X := X) (ws := ws) (.tensor f g) α (kf ++ kg) (x.tensor y) := by
  obtain ⟨u₀, v₀, z, hz, hzu, hzv, hzd⟩ := hx
  obtain ⟨u₁, v₁, t, ht, htu, htv, htd⟩ := hy
  subst hzu hzv htu htv
  exact ⟨_, _, z.tensor t, codesC_tensor hz ht, CodedE.Alike.tensor ⟨rfl, rfl, hzd⟩ ⟨rfl, rfl, htd⟩⟩

/-! ## The leaves -/

/-- **A reader with a prescribed code** (or none) at its slot. -/
def CodedE.rdC (a : Fin n) (o : Option (Fin d)) : CodedE Dt [a] [a] :=
  ⟨Expr.read a, fun _ j => if j = 1 then o else none, fun _ j hj => by
    have : Expr.arity (Expr.read (S := S) a) = 2 := rfl
    rw [if_neg (by omega)]⟩

/-- **A local tensor with a prescribed list** (or none), moved to the lift of its node. -/
def CodedE.occC (k : Fin S.coupons) (o : Option (Fin d)) : CodedE Dt (S.input k) (S.output k) :=
  ⟨Expr.coupon k, fun ρ j => if j = 0 then o.map (Dt.occMove ρ) else none, fun _ j hj => by
    have : Expr.arity (Expr.coupon (S := S) k) = 1 := rfl
    rw [if_neg (by omega)]⟩

theorem codesA_identity (p : ℕ × Bool) (α : PlusVarKey → Option (Fin d)) {W : List (Fin n)}
    (hW : (portWordAt ws p).map X.letterOf = W) :
    CodesA (Dt := Dt) (X := X) (ws := ws) (.identity p) α [] (CodedE.idW W) := by
  subst hW
  refine CodesA.of_codesC ⟨[], rfl, rfl, fun ρ => ?_⟩
  exact (keyCodesL_nil Dt ρ _ α []).symm

theorem codesA_read (a : Fin n) (α : PlusVarKey → Option (Fin d)) (κ : PlusVarKey) :
    CodesA (Dt := Dt) (X := X) (ws := ws) (.read a) α [κ] (CodedE.rdC a (α κ)) := by
  refine CodesA.of_codesC ⟨[1], rfl, rfl, fun ρ => ?_⟩
  funext j
  rw [keyCodesL_eq]
  show (if j = 1 then α κ else none) = _
  by_cases hj : j = 1
  · subst hj
    rw [if_pos rfl, coordKey_of_get (by simp) (show [1][0]? = some 1 from rfl)]
    have e : ([κ][0]?).bind α = α κ := rfl
    rw [e]
    cases α κ <;> rfl
  · rw [if_neg hj, coordKey_of_not (fun m hm => by
      rcases m with _ | m
      · exact hj (by simpa using hm.symm)
      · simp at hm)]
    rfl

theorem codesA_occ (k : Fin S.coupons) (α : PlusVarKey → Option (Fin d)) (κ : PlusVarKey) :
    CodesA (Dt := Dt) (X := X) (ws := ws) (.occ k) α [κ] (CodedE.occC k (α κ)) := by
  refine CodesA.of_codesC ⟨[0], rfl, rfl, fun ρ => ?_⟩
  funext j
  rw [keyCodesL_eq]
  show (if j = 0 then (α κ).map (Dt.occMove ρ) else none) = _
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, coordKey_of_get (by simp) (show [0][0]? = some 0 from rfl)]
    have e : ([κ][0]?).bind α = α κ := rfl
    rw [e]
    rfl
  · rw [if_neg hj, coordKey_of_not (fun m hm => by
      rcases m with _ | m
      · exact hj (by simpa using hm.symm)
      · simp at hm)]
    rfl

/-- **An expression with no variables codes its free expansion.** -/
theorem codesA_free {c : CExpr S} (α : PlusVarKey → Option (Fin d)) {u v : List (Fin n)} {e : Expr S u v}
    (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, [])) :
    CodesA (Dt := Dt) (X := X) (ws := ws) c α [] (CodedE.free e) :=
  CodesA.of_codesC ⟨[], h, rfl, fun ρ => (keyCodesL_nil Dt ρ e α []).symm⟩

end SymPlGH.Paper.Section14Record
