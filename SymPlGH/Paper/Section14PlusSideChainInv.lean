module

public import SymPlGH.Paper.Section14PlusSideChainMoves
public import SymPlGH.Paper.Section14PlusRotateNodeSim

/-!
# Inverting the coding of compressed expressions (proof of Lemma 14.36, with Lemma 14.43)

The number of variables of a compressed expression (`CExpr.varCount`) is the length of the coordinates of the
variables of its expansion (`expandVars_length`). The expression coded by a compressed expression with keys is unique up
to alikeness (`SymPlGH.Paper.Section14Record.CodesA.alike_of`); the coding of a composite or of a tensor product is the composite or the tensor
product of codings of its arms, the keys split after the variables of the first arm (`CodesA.comp_inv`,
`CodesA.tensor_inv`); a compressed expression with no variable codes its expansion with no prescribed code
(`CodesA.free_inv`), a reader codes a reader (`CodesA.read_inv`), a local tensor codes a local tensor
(`CodesA.occ_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The number of variables** of a compressed expression: one at each local tensor and each reader. -/
def CExpr.varCount : CExpr S → ℕ
  | .occ _ => 1
  | .read _ => 1
  | .table _ _ _ => 0
  | .identity _ => 0
  | .cup _ => 0
  | .cap _ => 0
  | .select ls => ls.length
  | .comp f g => CExpr.varCount f + CExpr.varCount g
  | .tensor f g => CExpr.varCount f + CExpr.varCount g

/-- **The coordinates of the variables of an expansion are as many as its variables.** -/
theorem expandVars_length : ∀ (c : CExpr S) {E : Σ u v, Expr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ps.length = CExpr.varCount c
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact length_readsSlots ls
  | .comp f g, E, ps, h => by
      obtain ⟨u, v, w, ef, eg, pf, pg, hf, hg, -, rfl⟩ := expandVars_comp_inv h
      simp [armCoords, expandVars_length f hf, expandVars_length g hg, CExpr.varCount]
  | .tensor f g, E, ps, h => by
      obtain ⟨u, v, u', v', ef, eg, pf, pg, hf, hg, -, rfl⟩ := expandVars_tensor_inv h
      simp [armCoords, expandVars_length f hf, expandVars_length g hg, CExpr.varCount]

/-- **The coding of a composite** is the composite of codings of its arms. -/
theorem CodesA.comp_inv {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.comp f g) α (kf ++ kg) x)
    (hl : kf.length = CExpr.varCount f) :
    ∃ (u v w : List (Fin n)) (xf : CodedE Dt u v) (xg : CodedE Dt v w),
      CodesA (Dt := Dt) (X := X) (ws := ws) f α kf xf ∧ CodesA (Dt := Dt) (X := X) (ws := ws) g α kg xg ∧
        x.Alike (xf.comp xg) := by
  obtain ⟨u₁, w₁, z, hzc, hz⟩ := h
  have ⟨ps, he, hlen, _⟩ := hzc
  obtain ⟨u, v, w, ef, eg, pf, pg, hf, hg, -, rfl⟩ := expandVars_comp_inv he
  have lf := expandVars_length f hf
  have lg : kg.length = pg.length := by
    simp [armCoords] at hlen
    omega
  have hxf := codesC_ofKeys (Dt := Dt) (α := α) hf (hl.trans lf.symm)
  have hxg := codesC_ofKeys (Dt := Dt) (α := α) hg lg
  refine ⟨u, v, w, _, _, CodesA.of_codesC hxf, CodesA.of_codesC hxg, ?_⟩
  exact hz.symm.trans (SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.of_codesC hzc) (CodesA.of_codesC (codesC_comp hxf hxg)))

/-- **The coding of a tensor product** is the tensor product of codings of its arms. -/
theorem CodesA.tensor_inv {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.tensor f g) α (kf ++ kg) x)
    (hl : kf.length = CExpr.varCount f) :
    ∃ (u v u' v' : List (Fin n)) (xf : CodedE Dt u v) (xg : CodedE Dt u' v'),
      CodesA (Dt := Dt) (X := X) (ws := ws) f α kf xf ∧ CodesA (Dt := Dt) (X := X) (ws := ws) g α kg xg ∧
        x.Alike (xf.tensor xg) := by
  obtain ⟨u₁, w₁, z, hzc, hz⟩ := h
  have ⟨ps, he, hlen, _⟩ := hzc
  obtain ⟨u, v, u', v', ef, eg, pf, pg, hf, hg, -, rfl⟩ := expandVars_tensor_inv he
  have lf := expandVars_length f hf
  have lg : kg.length = pg.length := by
    simp [armCoords] at hlen
    omega
  have hxf := codesC_ofKeys (Dt := Dt) (α := α) hf (hl.trans lf.symm)
  have hxg := codesC_ofKeys (Dt := Dt) (α := α) hg lg
  refine ⟨u, v, u', v', _, _, CodesA.of_codesC hxf, CodesA.of_codesC hxg, ?_⟩
  exact hz.symm.trans (SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.of_codesC hzc) (CodesA.of_codesC (codesC_tensor hxf hxg)))

/-- **A compressed expression with no variable codes its expansion with no prescribed code.** -/
theorem CodesA.free_inv {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x)
    (h0 : CExpr.varCount c = 0) :
    ks = [] ∧ ∃ e : Expr S u₀ w₀, CExpr.expandVars X ws c = some (⟨u₀, w₀, e⟩, []) ∧ x.Alike (CodedE.free e) := by
  obtain ⟨u₁, w₁, z, hzc, hz⟩ := h
  have ⟨ps, he, hlen, hc⟩ := hzc
  have lp := expandVars_length c he
  rw [h0, List.length_eq_zero_iff] at lp
  subst lp
  have ⟨hu, hv, _⟩ := hz
  subst hu hv
  have hk : ks = [] := List.length_eq_zero_iff.mp hlen
  subst hk
  refine ⟨rfl, z.e, he, hz.symm.trans ?_⟩
  refine CodedE.alike_of_den fun ρ => ?_
  unfold CodedE.den CodedE.free
  rw [hc ρ, keyCodesL_nil]

/-- **A reader codes a reader** with the code of its key. -/
theorem CodesA.read_inv {a : Fin n} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.read a) α ks x) :
    ∃ κ, ks = [κ] ∧ x.Alike (CodedE.rdC (Dt := Dt) a (α κ)) := by
  obtain ⟨u₁, w₁, z, hzc, hz⟩ := h
  have ⟨ps, he, hlen, _⟩ := hzc
  have lp := expandVars_length (.read a) he
  obtain ⟨κ, rfl⟩ : ∃ κ, ks = [κ] := by
    rcases ks with _ | ⟨κ, _ | _⟩ <;> simp_all [CExpr.varCount]
  exact ⟨κ, rfl, hz.symm.trans (SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.of_codesC hzc) (codesA_read a α κ))⟩

/-- **A local tensor codes a local tensor** with the list of its key. -/
theorem CodesA.occ_inv {k : Fin S.coupons} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.occ k) α ks x) :
    ∃ κ, ks = [κ] ∧ x.Alike (CodedE.occC (Dt := Dt) k (α κ)) := by
  obtain ⟨u₁, w₁, z, hzc, hz⟩ := h
  have ⟨ps, he, hlen, _⟩ := hzc
  have lp := expandVars_length (.occ k) he
  obtain ⟨κ, rfl⟩ : ∃ κ, ks = [κ] := by
    rcases ks with _ | ⟨κ, _ | _⟩ <;> simp_all [CExpr.varCount]
  exact ⟨κ, rfl, hz.symm.trans (SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.of_codesC hzc) (codesA_occ k α κ))⟩

/-- **An identity codes the identity of its word.** -/
theorem CodesA.identity_inv {p : ℕ × Bool} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.identity p) α ks x) :
    ks = [] ∧ x.Alike (CodedE.idW (Dt := Dt) ((portWordAt ws p).map X.letterOf)) := by
  obtain ⟨hk, e, he, hx⟩ := h.free_inv rfl
  subst hk
  exact ⟨rfl, hx.trans (SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.of_codesC ⟨[], he, rfl, fun ρ => (keyCodesL_nil Dt ρ _ α []).symm⟩) (codesA_identity p α rfl))⟩

/-- **A composite along an equality of the middle words codes the composite.** -/
theorem CodesA.compC {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v v' w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v' w} (hx : CodesA (Dt := Dt) (X := X) (ws := ws) f α kf x)
    (hy : CodesA (Dt := Dt) (X := X) (ws := ws) g α kg y) (h : v' = v) :
    CodesA (Dt := Dt) (X := X) (ws := ws) (.comp f g) α (kf ++ kg) (x.compC y h) :=
  hx.comp (hy.alike (CodedE.alike_cast h rfl y).symm)


/-- **The keys of a coding are as many as the variables.** -/
theorem CodesA.length {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u₀ w₀ : List (Fin n)} {x : CodedE Dt u₀ w₀} (h : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x) :
    ks.length = CExpr.varCount c := by
  obtain ⟨_, _, _, ⟨ps, he, hl, _⟩, _⟩ := h
  rw [hl, expandVars_length c he]


/-- With no key the coding does not depend on the valuation. -/
theorem CodesA.nil_indep' {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {u v : List (Fin n)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := ws) c α [] x) (α' : PlusVarKey → Option (Fin d)) :
    CodesA (Dt := Dt) (X := X) (ws := ws) c α' [] x := by
  obtain ⟨u₀, v₀, z, ⟨ps, he, hl, hc⟩, hz⟩ := h
  exact ⟨u₀, v₀, z, ⟨ps, he, hl, fun ρ => by rw [hc ρ, keyCodesL_nil, keyCodesL_nil]⟩, hz⟩

/-- Alikeness of composites with possibly different middle words. -/
theorem Alike.comp' {u v w u' v' w' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w}
    {x' : CodedE Dt u' v'} {y' : CodedE Dt v' w'} (hx : x.Alike x') (hy : y.Alike y') : (x.comp y).Alike (x'.comp y') :=
  CodedE.Alike.comp hx hy

/-- **Two valuations agree on a compressed expression with keys**: at each reader the same code, at each local tensor
alike codes. -/
def CodesAgree (α α' : PlusVarKey → Option (Fin d)) : CExpr S → List PlusVarKey → Prop
  | .occ k, ks => ∃ ι, ks = [ι] ∧ (CodedE.occC (Dt := Dt) k (α ι)).Alike (CodedE.occC (Dt := Dt) k (α' ι))
  | .read _, ks => ∃ κ, ks = [κ] ∧ α κ = α' κ
  | .select _, ks => ks = []
  | .comp f g, ks => CodesAgree α α' f (ks.take (CExpr.varCount f)) ∧ CodesAgree α α' g (ks.drop (CExpr.varCount f))
  | .tensor f g, ks => CodesAgree α α' f (ks.take (CExpr.varCount f)) ∧
      CodesAgree α α' g (ks.drop (CExpr.varCount f))
  | _, _ => True

/-- **Codings at agreeing valuations are alike.** -/
theorem codesA_congr {α α' : PlusVarKey → Option (Fin d)} :
    ∀ (c : CExpr S) (ks : List PlusVarKey) {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {x' : CodedE Dt u' v'},
      CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x → CodesA (Dt := Dt) (X := X) (ws := ws) c α' ks x' →
        CodesAgree (Dt := Dt) α α' c ks → x.Alike x'
  | .occ k, ks, _, _, _, _, x, x', hx, hx', hg => by
      obtain ⟨ι, rfl, hι⟩ := hg
      obtain ⟨ι₁, h₁, e₁⟩ := hx.occ_inv
      obtain ⟨ι₂, h₂, e₂⟩ := hx'.occ_inv
      cases h₁; cases h₂
      exact e₁.trans (hι.trans e₂.symm)
  | .read a, ks, _, _, _, _, x, x', hx, hx', hg => by
      obtain ⟨κ, rfl, hκ⟩ := hg
      obtain ⟨κ₁, h₁, e₁⟩ := hx.read_inv
      obtain ⟨κ₂, h₂, e₂⟩ := hx'.read_inv
      cases h₁; cases h₂
      rw [hκ] at e₁
      exact e₁.trans e₂.symm
  | .select ls, ks, _, _, _, _, x, x', hx, hx', hg => by
      subst hg
      have hl := hx.length
      obtain ⟨-, _⟩ := hx.free_inv hl.symm
      exact SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.nil_indep' hx α') hx'
  | .table l s t, ks, _, _, _, _, x, x', hx, hx', _ => by
      obtain ⟨hk, _⟩ := hx.free_inv rfl
      subst hk
      exact SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.nil_indep' hx α') hx'
  | .identity p, ks, _, _, _, _, x, x', hx, hx', _ => by
      obtain ⟨hk, _⟩ := hx.free_inv rfl
      subst hk
      exact SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.nil_indep' hx α') hx'
  | .cup p, ks, _, _, _, _, x, x', hx, hx', _ => by
      obtain ⟨hk, _⟩ := hx.free_inv rfl
      subst hk
      exact SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.nil_indep' hx α') hx'
  | .cap p, ks, _, _, _, _, x, x', hx, hx', _ => by
      obtain ⟨hk, _⟩ := hx.free_inv rfl
      subst hk
      exact SymPlGH.Paper.Section14Record.CodesA.alike_of (CodesA.nil_indep' hx α') hx'
  | .comp f g, ks, _, _, _, _, x, x', hx, hx', hg => by
      have hl := hx.length
      have hs : ks = ks.take (CExpr.varCount f) ++ ks.drop (CExpr.varCount f) := (List.take_append_drop _ _).symm
      rw [hs] at hx hx'
      have ht : (ks.take (CExpr.varCount f)).length = CExpr.varCount f := by
        simp [CExpr.varCount] at hl
        simp; omega
      obtain ⟨_, _, _, xf, xg, hf, hgg, e⟩ := hx.comp_inv ht
      obtain ⟨_, _, _, xf', xg', hf', hgg', e'⟩ := hx'.comp_inv ht
      exact e.trans ((Alike.comp' (codesA_congr f _ hf hf' hg.1) (codesA_congr g _ hgg hgg' hg.2)).trans e'.symm)
  | .tensor f g, ks, _, _, _, _, x, x', hx, hx', hg => by
      have hl := hx.length
      have hs : ks = ks.take (CExpr.varCount f) ++ ks.drop (CExpr.varCount f) := (List.take_append_drop _ _).symm
      rw [hs] at hx hx'
      have ht : (ks.take (CExpr.varCount f)).length = CExpr.varCount f := by
        simp [CExpr.varCount] at hl
        simp; omega
      obtain ⟨_, _, _, _, xf, xg, hf, hgg, e⟩ := hx.tensor_inv ht
      obtain ⟨_, _, _, _, xf', xg', hf', hgg', e'⟩ := hx'.tensor_inv ht
      exact e.trans ((CodedE.Alike.tensor (codesA_congr f _ hf hf' hg.1) (codesA_congr g _ hgg hgg' hg.2)).trans
        e'.symm)


/-- **With no variable the valuations agree.** -/
theorem codesAgree_of_varCount {α α' : PlusVarKey → Option (Fin d)} :
    ∀ c : CExpr S, CExpr.varCount c = 0 → CodesAgree (Dt := Dt) α α' c []
  | .occ _, h => by simp [CExpr.varCount] at h
  | .read _, h => by simp [CExpr.varCount] at h
  | .select _, _ => rfl
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => by
      simp only [CExpr.varCount, Nat.add_eq_zero_iff] at h
      exact ⟨by simpa using codesAgree_of_varCount f h.1, by simpa using codesAgree_of_varCount g h.2⟩
  | .tensor f g, h => by
      simp only [CExpr.varCount, Nat.add_eq_zero_iff] at h
      exact ⟨by simpa using codesAgree_of_varCount f h.1, by simpa using codesAgree_of_varCount g h.2⟩

end SymPlGH.Paper.Section14Record
