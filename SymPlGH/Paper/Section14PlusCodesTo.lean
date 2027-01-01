module

public import SymPlGH.Paper.Section14PlusSideChainCoded
public import SymPlGH.Paper.Section14PlusLightNodeSimMaps

/-!
# Rewriting a compressed expression with keys through the expressions it codes (proof of Lemma 14.36, with Lemma 14.43)

A compressed expression `c₃` with keys **codes into** `c₂` with keys (`CodesTo`) when, at every valuation, every
expression with codes at every lift that `c₃` codes up to alikeness is coded by `c₂` up to alikeness. Then wherever
`c₃` expands, so does `c₂`, with the same words and summed terms at every lift and valuation (`denTo_of_codesTo`).
The relation is reflexive and transitive and a congruence for composites and tensor products
(`CodesTo.comp`, `CodesTo.tensor`), the keys of the first arms counting their variables; the expressions coded by a
composite, a tensor product and an expression without variables are read off (`CodesA.comp_split`,
`CodesA.tensor_split`, `CodesA.free_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-! ## The expressions coded by a compressed expression -/

/-- **Two codings of one compressed expression with the same keys are alike.** -/
theorem CodesC.alike {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {x' : CodedE Dt u' v'} (h : CodesC Dt X ws c α ks x)
    (h' : CodesC Dt X ws c α ks x') : x.Alike x' := by
  obtain ⟨ps, he, -, hc⟩ := h
  obtain ⟨ps', he', -, hc'⟩ := h'
  rw [he, Option.some.injEq, Prod.mk.injEq] at he'
  obtain ⟨hE, rfl⟩ := he'
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
  have he : x.e = x'.e := eq_of_heq hE
  have : x = x' := by
    obtain ⟨xe, xc, xcut⟩ := x
    obtain ⟨xe', xc', xcut'⟩ := x'
    simp only at he hc hc'
    subst he
    have : xc = xc' := funext fun ρ => (hc ρ).trans (hc' ρ).symm
    subst this
    rfl
  subst this
  exact CodedE.Alike.refl _

/-- **The expressions coded by a composite** are alike to composites of expressions coded by its arms. -/
theorem CodesA.comp_split {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v : List (Fin n)} {x : CodedE Dt u v} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.comp f g) α (kf ++ kg) x)
    (cf : plusVarCount f = kf.length) :
    ∃ (u₁ v₁ w₁ : List (Fin n)) (y : CodedE Dt u₁ v₁) (z : CodedE Dt v₁ w₁),
      CodesA (Dt := Dt) (X := X) (ws := ws) f α kf y ∧ CodesA (Dt := Dt) (X := X) (ws := ws) g α kg z ∧
        (y.comp z).Alike x := by
  obtain ⟨u₀, v₀, x₀, hx₀, ha⟩ := h
  obtain ⟨ps, he, hl, -⟩ := id hx₀
  obtain ⟨u₁, v₁, w₁, ef, eg, pf, pg, hf, hg, -, hps⟩ := expandVars_comp_inv he
  have lf : kf.length = pf.length := by rw [← cf, plusVarCount_expandVars X ws f hf]
  have lg : kg.length = pg.length := by
    have : (kf ++ kg).length = (armCoords (Expr.arity ef) pf pg).length := by rw [hl, hps]
    simp [armCoords, lf] at this
    exact this
  have cy := codesC_ofKeys (Dt := Dt) (α := α) hf lf
  have cz := codesC_ofKeys (Dt := Dt) (α := α) hg lg
  exact ⟨_, _, _, _, _, CodesA.of_codesC cy, CodesA.of_codesC cz, (CodesC.alike (codesC_comp cy cz) hx₀).trans ha⟩

/-- **The expressions coded by a tensor product** are alike to tensor products of expressions coded by its arms. -/
theorem CodesA.tensor_split {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v : List (Fin n)} {x : CodedE Dt u v} (h : CodesA (Dt := Dt) (X := X) (ws := ws) (.tensor f g) α (kf ++ kg) x)
    (cf : plusVarCount f = kf.length) :
    ∃ (u₁ v₁ u₂ v₂ : List (Fin n)) (y : CodedE Dt u₁ v₁) (z : CodedE Dt u₂ v₂),
      CodesA (Dt := Dt) (X := X) (ws := ws) f α kf y ∧ CodesA (Dt := Dt) (X := X) (ws := ws) g α kg z ∧
        (y.tensor z).Alike x := by
  obtain ⟨u₀, v₀, x₀, hx₀, ha⟩ := h
  obtain ⟨ps, he, hl, -⟩ := id hx₀
  obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, hf, hg, -, hps⟩ := expandVars_tensor_inv he
  have lf : kf.length = pf.length := by rw [← cf, plusVarCount_expandVars X ws f hf]
  have lg : kg.length = pg.length := by
    have : (kf ++ kg).length = (armCoords (Expr.arity ef) pf pg).length := by rw [hl, hps]
    simp [armCoords, lf] at this
    exact this
  have cy := codesC_ofKeys (Dt := Dt) (α := α) hf lf
  have cz := codesC_ofKeys (Dt := Dt) (α := α) hg lg
  exact ⟨_, _, _, _, _, _, CodesA.of_codesC cy, CodesA.of_codesC cz,
    (CodesC.alike (codesC_tensor cy cz) hx₀).trans ha⟩

/-- **The expressions coded by an expression without variables** are alike to its free expansion. -/
theorem CodesA.free_split {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {u v : List (Fin n)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := ws) c α [] x) :
    ∃ (u₁ v₁ : List (Fin n)) (e : Expr S u₁ v₁), CExpr.expandVars X ws c = some (⟨u₁, v₁, e⟩, []) ∧
      (CodedE.free (Dt := Dt) e).Alike x := by
  obtain ⟨u₀, v₀, x₀, hx₀, ha⟩ := h
  obtain ⟨ps, he, hl, -⟩ := id hx₀
  have hps : ps = [] := List.eq_nil_of_length_eq_zero (by rw [← hl]; rfl)
  subst hps
  have cc : CodesC Dt X ws c α [] (CodedE.free (Dt := Dt) x₀.e) :=
    ⟨[], he, rfl, fun ρ => (keyCodesL_nil Dt ρ x₀.e α []).symm⟩
  exact ⟨_, _, _, he, (CodesC.alike cc hx₀).trans ha⟩

/-! ## Coding into -/

variable (Dt X ws)

/-- **`c₃` with the keys `k₃` codes into `c₂` with the keys `k₂`**: at every valuation, every expression coded by `c₃`
up to alikeness is coded by `c₂` up to alikeness. -/
def CodesTo (c₃ : CExpr S) (k₃ : List PlusVarKey) (c₂ : CExpr S) (k₂ : List PlusVarKey) : Prop :=
  ∀ (α : PlusVarKey → Option (Fin d)) (u v : List (Fin n)) (x : CodedE Dt u v),
    CodesA (Dt := Dt) (X := X) (ws := ws) c₃ α k₃ x → CodesA (Dt := Dt) (X := X) (ws := ws) c₂ α k₂ x

variable {Dt X ws}

theorem CodesTo.refl (c : CExpr S) (k : List PlusVarKey) : CodesTo Dt X ws c k c k := fun _ _ _ _ h => h

theorem CodesTo.trans {c₁ c₂ c₃ : CExpr S} {k₁ k₂ k₃ : List PlusVarKey} (h₃ : CodesTo Dt X ws c₃ k₃ c₂ k₂)
    (h₂ : CodesTo Dt X ws c₂ k₂ c₁ k₁) : CodesTo Dt X ws c₃ k₃ c₁ k₁ :=
  fun α u v x h => h₂ α u v x (h₃ α u v x h)

theorem CodesTo.of_keys {c₃ c₂ : CExpr S} {k₃ k₂ k₃' k₂' : List PlusVarKey} (h : CodesTo Dt X ws c₃ k₃ c₂ k₂)
    (e₃ : k₃' = k₃) (e₂ : k₂ = k₂') : CodesTo Dt X ws c₃ k₃' c₂ k₂' := by
  subst e₃ e₂; exact h

/-- **Coding into is a congruence for composites.** -/
theorem CodesTo.comp {f g f' g' : CExpr S} {kf kg kf' kg' : List PlusVarKey} (hf : CodesTo Dt X ws f kf f' kf')
    (hg : CodesTo Dt X ws g kg g' kg') (cf : plusVarCount f = kf.length) :
    CodesTo Dt X ws (.comp f g) (kf ++ kg) (.comp f' g') (kf' ++ kg') := by
  intro α u v x h
  obtain ⟨u₁, v₁, w₁, y, z, hy, hz, ha⟩ := h.comp_split cf
  exact (CodesA.comp (hf α _ _ y hy) (hg α _ _ z hz)).alike ha

/-- **Coding into is a congruence for tensor products.** -/
theorem CodesTo.tensor {f g f' g' : CExpr S} {kf kg kf' kg' : List PlusVarKey} (hf : CodesTo Dt X ws f kf f' kf')
    (hg : CodesTo Dt X ws g kg g' kg') (cf : plusVarCount f = kf.length) :
    CodesTo Dt X ws (.tensor f g) (kf ++ kg) (.tensor f' g') (kf' ++ kg') := by
  intro α u v x h
  obtain ⟨u₁, v₁, u₂, v₂, y, z, hy, hz, ha⟩ := h.tensor_split cf
  exact (CodesA.tensor (hf α _ _ y hy) (hg α _ _ z hz)).alike ha

/-- **An expression coding into another has, wherever it expands, the summed terms of the other.** -/
theorem denTo_of_codesTo {c₃ c₂ : CExpr S} {k₃ k₂ : List PlusVarKey} (hc : plusVarCount c₃ = k₃.length)
    (h : CodesTo Dt X ws c₃ k₃ c₂ k₂) : DenTo Dt X ws c₃ k₃ c₂ k₂ := by
  intro u v e ps he
  have hl : k₃.length = ps.length := by rw [← hc, plusVarCount_expandVars X ws c₃ he]
  have hb := (expandVars_nodup_bound X ws he).2
  have cod : ∀ α, CodesA (Dt := Dt) (X := X) (ws := ws) c₂ α k₂ (CodedE.ofKeys (Dt := Dt) e α k₃ ps hb) :=
    fun α => h α u v _ (CodesA.of_codesC (codesC_ofKeys he hl))
  obtain ⟨u₀, v₀, z, ⟨ps', he', -, -⟩, hzu, hzv, -⟩ := cod (fun _ => none)
  subst hzu hzv
  refine ⟨_, _, z.e, ps', he', rfl, rfl, fun ρ α => ?_⟩
  have e1 := denC_of_codesA (cod α) ρ
  rw [denC_of_expand Dt X ws he', Option.some.injEq] at e1
  exact (denMat_eq Dt e1).2.2.symm

/-- **An expression coding into another simulates what the other simulates.** -/
theorem PTSim.trans_codesTo {A : Set (PlusVarKey → Option (Fin d))} {c₁ c₂ c₃ : CExpr S}
    {k₁ k₂ k₃ : List PlusVarKey} (h : PTSim Dt X ws A c₁ k₁ c₂ k₂) (h₃ : CodesTo Dt X ws c₃ k₃ c₂ k₂)
    (hc : plusVarCount c₃ = k₃.length) (hk : ∀ k ∈ k₃, k ∈ k₂) : PTSim Dt X ws A c₁ k₁ c₃ k₃ :=
  h.trans_denTo Dt X ws (denTo_of_codesTo hc h₃) hk

end SymPlGH.Paper.Section14Record
