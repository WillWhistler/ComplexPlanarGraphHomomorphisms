module

public import SymPlGH.Paper.Section14PlusLightNodeSim

/-!
# The laws of the simulation (Lemma 14.36, with Lemma 14.43)

The simulation of compressed expressions with keys (`PTSim`) is reflexive on free keys (`ptSim_refl`), a congruence
for composites and tensor products where the keys of the first arms count their variables and the valuations are
joined (`ptSim_comp`, `ptSim_tensor`), holds between expressions without variables that agree as maps
(`ptSim_of_freeOK`), and passes along a rewriting of the second expression with the same summed terms
(`PTSim.trans_denTo`). Boxes of valuations are joined (`joinClosed_keyBox`), and keys unconstrained by a nonempty box
are free (`keysFree_keyBox`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

/-! ## Boxes of valuations -/

section Box

variable {d : ℕ}

/-- **A box of valuations is joined.** -/
theorem joinClosed_keyBox (B : PlusVarKey → Set (Option (Fin d))) : JoinClosed (KeyBox B) := by
  intro α K₁ K₂ ⟨α₁, h₁, e₁⟩ ⟨α₂, h₂, e₂⟩
  refine ⟨fun k => if k ∈ K₁ then α₁ k else α₂ k, fun k => ?_, fun k hk => ?_⟩
  · show (if k ∈ K₁ then α₁ k else α₂ k) ∈ B k
    split_ifs
    · exact h₁ k
    · exact h₂ k
  · show (if k ∈ K₁ then α₁ k else α₂ k) = α k
    split_ifs with h
    · exact e₁ k h
    · exact e₂ k ((List.mem_append.mp hk).resolve_left h)

/-- **The intersection of two boxes is a box.** -/
theorem keyBox_inter (B B' : PlusVarKey → Set (Option (Fin d))) :
    KeyBox B ∩ KeyBox B' = KeyBox (fun k => B k ∩ B' k) := by
  ext α
  exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

/-- **Keys left unconstrained by a box with nonempty sides are free in it.** -/
theorem keysFree_keyBox {B : PlusVarKey → Set (Option (Fin d))} (hne : ∀ k, (B k).Nonempty)
    {ks : List PlusVarKey} (hks : ∀ k ∈ ks, B k = Set.univ) : KeysFree (KeyBox B) ks := by
  intro α
  refine ⟨fun k => if k ∈ ks then α k else (hne k).some, fun k => ?_, fun k hk => ?_⟩
  · show (if k ∈ ks then α k else (hne k).some) ∈ B k
    split_ifs with h
    · rw [hks k h]; trivial
    · exact (hne k).some_mem
  · show (if k ∈ ks then α k else (hne k).some) = α k
    exact if_pos hk

/-- **A box unconstrained off the keys of the maps of rotated forms and of their transports** leaves free every list
of keys without such keys. -/
theorem keysFree_keyBox_of_rotTrans {B : PlusVarKey → Set (Option (Fin d))} (hne : ∀ k, (B k).Nonempty)
    (hB : ∀ k, ¬ k.IsRotTrans → B k = Set.univ) {ks : List PlusVarKey} (hks : ∀ k ∈ ks, ¬ k.IsRotTrans) :
    KeysFree (KeyBox B) ks :=
  keysFree_keyBox hne fun k hk => hB k (hks k hk)

/-- The empty list of keys is free in a nonempty set. -/
theorem keysFree_nil {A : Set (PlusVarKey → Option (Fin d))} (hA : A.Nonempty) : KeysFree A [] := by
  intro α
  obtain ⟨α₀, h₀⟩ := hA
  exact ⟨α₀, h₀, fun k hk => absurd hk List.not_mem_nil⟩

/-- **The box of the local tensors of the maps of rotated forms**: the list `1` (its code `c₁`) or nothing at every
key `.rot i j none`, every other key unconstrained. -/
def rotOneBox (c₁ : Fin d) : PlusVarKey → Set (Option (Fin d))
  | .rot _ _ none => {none, some c₁}
  | _ => Set.univ

theorem rotOneBox_nonempty (c₁ : Fin d) (k : PlusVarKey) : (rotOneBox c₁ k).Nonempty := by
  cases k with
  | rot i j o => cases o <;> simp [rotOneBox]
  | _ => exact Set.univ_nonempty

theorem rotOneBox_of_not (c₁ : Fin d) (k : PlusVarKey) (hk : ¬ k.IsRotTrans) : rotOneBox c₁ k = Set.univ := by
  cases k with
  | rot i j o => exact absurd trivial hk
  | _ => rfl

end Box

/-! ## The laws of the simulation -/

section Laws

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

/-- **An expression simulates itself** on keys free in `A`. -/
theorem ptSim_refl (A : Set (PlusVarKey → Option (Fin d))) (c : CExpr S) (ks : List PlusVarKey)
    (h : KeysFree A ks) : PTSim Dt X ws A c ks c ks := by
  intro uT vT uD vD eT eD psT psD hT hD
  rw [hT, Option.some.injEq, Prod.mk.injEq] at hD
  obtain ⟨hE, rfl⟩ := hD
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
  obtain rfl := eq_of_heq hE
  exact ⟨rfl, rfl, fun _ _ _ => HEq.rfl, fun _ α _ => h α⟩

/-- **The summed term of a tensor product of expansions with keys**, arm by arm. -/
theorem den_tensor_of_expand {f g : CExpr S} {u v u' v' : List (Fin n)} {ef : Expr S u v} {eg : Expr S u' v'}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨u', v', eg⟩, pg)) (kf kg : List PlusVarKey)
    (hk : plusVarCount f = kf.length) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.den ρ (Expr.tensor ef eg) (Dt.keyCodesL ρ (Expr.tensor ef eg) α (kf ++ kg) (armCoords (Expr.arity ef) pf pg)) =
      (denTensor (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ u' ρ)))
          (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ v' ρ)))
          (Dt.den (leftLift Dt.σ v' ρ) ef (Dt.keyCodesL (leftLift Dt.σ v' ρ) ef α kf pf))
          (Dt.den ρ eg (Dt.keyCodesL ρ eg α kg pg))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim u u')) := by
  have hlen : kf.length = pf.length := by rw [← hk, plusVarCount_expandVars X ws f hf]
  obtain ⟨nf, bf⟩ := expandVars_nodup_bound X ws hf
  obtain ⟨ng, -⟩ := expandVars_nodup_bound X ws hg
  rw [Dt.den_tensor ρ ef eg _ (keyCodesL_tensor_zero Dt ρ ef eg α _ pf pg),
    keyCodesL_tensor_armL Dt ρ ef eg α hlen nf ng bf, keyCodesL_tensor_armR Dt ρ ef eg α hlen nf ng bf]

/-- **The simulation is a congruence for composites**, where the keys of the first arms count their variables and
the valuations are joined. -/
theorem ptSim_comp {A : Set (PlusVarKey → Option (Fin d))} (hA : JoinClosed A) {f g f' g' : CExpr S}
    {kf kg kf' kg' : List PlusVarKey} (hf : PTSim Dt X ws A f kf f' kf') (hg : PTSim Dt X ws A g kg g' kg')
    (cf : plusVarCount f = kf.length) (cf' : plusVarCount f' = kf'.length) :
    PTSim Dt X ws A (.comp f g) (kf ++ kg) (.comp f' g') (kf' ++ kg') := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨v, ef, eg, pf, pg, hef, heg, rfl, rfl, hden⟩ := den_comp_keys Dt hT kf kg cf
  obtain ⟨v', ef', eg', pf', pg', hef', heg', rfl, rfl, hden'⟩ := den_comp_keys Dt hD kf' kg' cf'
  obtain ⟨rfl, rfl, haf, hbf⟩ := hf _ _ _ _ ef ef' pf pf' hef hef'
  obtain ⟨-, rfl, hag, hbg⟩ := hg _ _ _ _ eg eg' pg pg' heg heg'
  refine ⟨rfl, rfl, fun ρ α hα => heq_of_eq ?_, fun ρ α hne => ?_⟩
  · rw [hden, hden', eq_of_heq (haf ρ α hα), eq_of_heq (hag ρ α hα)]
  · rw [hden'] at hne
    have h1 : Dt.den ρ ef' (Dt.keyCodesL ρ ef' α kf' pf') ≠ 0 := fun h0 => hne (by rw [h0, Matrix.mul_zero])
    have h2 : Dt.den ρ eg' (Dt.keyCodesL ρ eg' α kg' pg') ≠ 0 := fun h0 => hne (by rw [h0, Matrix.zero_mul])
    exact hA α kf' kg' (hbf ρ α h1) (hbg ρ α h2)

/-- **The simulation is a congruence for tensor products**, where the keys of the first arms count their variables
and the valuations are joined. -/
theorem ptSim_tensor {A : Set (PlusVarKey → Option (Fin d))} (hA : JoinClosed A) {f g f' g' : CExpr S}
    {kf kg kf' kg' : List PlusVarKey} (hf : PTSim Dt X ws A f kf f' kf') (hg : PTSim Dt X ws A g kg g' kg')
    (cf : plusVarCount f = kf.length) (cf' : plusVarCount f' = kf'.length) :
    PTSim Dt X ws A (.tensor f g) (kf ++ kg) (.tensor f' g') (kf' ++ kg') := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hef, heg, hE, rfl⟩ := cexpand_tensor_inv hT
  obtain rfl := eq_of_heq hE
  obtain ⟨u₁', v₁', u₂', v₂', ef', eg', pf', pg', rfl, rfl, hef', heg', hE', rfl⟩ := cexpand_tensor_inv hD
  obtain rfl := eq_of_heq hE'
  obtain ⟨rfl, rfl, haf, hbf⟩ := hf _ _ _ _ ef ef' pf pf' hef hef'
  obtain ⟨rfl, rfl, hag, hbg⟩ := hg _ _ _ _ eg eg' pg pg' heg heg'
  refine ⟨rfl, rfl, fun ρ α hα => heq_of_eq ?_, fun ρ α hne => ?_⟩
  · rw [den_tensor_of_expand Dt X ws hef heg kf kg cf, den_tensor_of_expand Dt X ws hef' heg' kf' kg' cf',
      eq_of_heq (haf _ α hα), eq_of_heq (hag ρ α hα)]
  · rw [den_tensor_of_expand Dt X ws hef' heg' kf' kg' cf'] at hne
    have h1 : Dt.den (leftLift Dt.σ v₂ ρ) ef' (Dt.keyCodesL (leftLift Dt.σ v₂ ρ) ef' α kf' pf') ≠ 0 := fun h0 =>
      hne (by rw [h0]; ext p q; simp [denTensor])
    have h2 : Dt.den ρ eg' (Dt.keyCodesL ρ eg' α kg' pg') ≠ 0 := fun h0 =>
      hne (by rw [h0]; ext p q; simp [denTensor])
    exact hA α kf' kg' (hbf _ α h1) (hbg ρ α h2)

/-- **Two expressions without variables that agree as maps simulate each other** on a nonempty set. -/
theorem ptSim_of_freeOK {A : Set (PlusVarKey → Option (Fin d))} (hA : A.Nonempty) {c c' : CExpr S}
    (h : FreeOK Dt X ws c c') : PTSim Dt X ws A c [] c' [] := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨rfl, rfl, hv⟩ := h.2.2 _ _ _ _ eT eD psT psD hT hD
  refine ⟨rfl, rfl, fun ρ α _ => heq_of_eq ?_, fun _ α _ => keysFree_nil hA α⟩
  rw [keyCodesL_nil, keyCodesL_nil, Dt.den_free, Dt.den_free, eq_of_heq hv]

/-- **The summed terms of `c₃` with the keys `k₃` are those of `c₂` with `k₂`**: wherever `c₃` expands, so does `c₂`,
between the same words, with the same summed terms at every lift and valuation. -/
def DenTo (c₃ : CExpr S) (k₃ : List PlusVarKey) (c₂ : CExpr S) (k₂ : List PlusVarKey) : Prop :=
  ∀ (u v : List (Fin n)) (e : Expr S u v) (ps : List ℕ), CExpr.expandVars X ws c₃ = some (⟨u, v, e⟩, ps) →
    ∃ (u' v' : List (Fin n)) (e' : Expr S u' v') (ps' : List ℕ), CExpr.expandVars X ws c₂ = some (⟨u', v', e'⟩, ps') ∧
      u = u' ∧ v = v' ∧ ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
        HEq (Dt.den ρ e (Dt.keyCodesL ρ e α k₃ ps)) (Dt.den ρ e' (Dt.keyCodesL ρ e' α k₂ ps'))

/-- **A simulation passes to a rewriting of the second expression** with the same summed terms and keys among its
keys. -/
theorem PTSim.trans_denTo {A : Set (PlusVarKey → Option (Fin d))} {c₁ c₂ c₃ : CExpr S}
    {k₁ k₂ k₃ : List PlusVarKey} (h : PTSim Dt X ws A c₁ k₁ c₂ k₂) (h₃ : DenTo Dt X ws c₃ k₃ c₂ k₂)
    (hk : ∀ k ∈ k₃, k ∈ k₂) : PTSim Dt X ws A c₁ k₁ c₃ k₃ := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨u', v', e', ps', h₂, rfl, rfl, hd⟩ := h₃ _ _ eD psD hD
  obtain ⟨rfl, rfl, ha, hb⟩ := h _ _ _ _ eT e' psT ps' hT h₂
  refine ⟨rfl, rfl, fun ρ α hα => (ha ρ α hα).trans (hd ρ α).symm, fun ρ α hne => ?_⟩
  obtain ⟨α', hα', hag⟩ := hb ρ α (by rw [← eq_of_heq (hd ρ α)]; exact hne)
  exact ⟨α', hα', fun k hk' => hag k (hk k hk')⟩

end Laws

end SymPlGH.Paper.Section14Record
