module

public import SymPlGH.Decision.Even.Open.PassStep

/-!
# The vacuum of a disk leaves it across a stem of the other strand

Section 14 (the old disk is read at the R gate; the L vacuum exits through that gate, next to the strip on the
deleted Q stem, and its passage is included in that strip; `omega_A` is moved across the gate of `A_R` by its
transparency), on the open state.

The old content of a disk is a finite sum of terms `J(ω_B ⊗ ω_A)` (Lemma 14.20, `OldNF`), so the value of a state is
the sum of the values of the states with one term in place of the map of the disk (`Frame.value_split`). In a term,
the vacuum `ω_M` of a current of one strand leaves the disk across a stem of the other strand: the leaf `k` of the
stem gets the strip of the word `[M]` (its first side `a₁`, read by the disk at the gate, its second side `a₂`, read
by the face beyond the stem, where the vacuum now sits), above a leaf with the same name. The vacuum is transparent
for the passage of the other strand, so the strip reads the colour of the leaf unchanged (`VacStep.value_eq`).

* `sumVars_listSum`, `Frame.value_split`: the value is additive in the regions.
* `VacStep`, `VacStep.value_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-! ### The value is additive in the regions -/

/-! ### The vacuum crosses a stem -/

/-- **The vacuum leaves a disk across a stem** (for Theorem 14.10): the leaf `k` of the root tree `T₀` of the
vertex `⟨v₀, ds, T₀⟩` (of the shore `s`) gets the strip of the word `[M]`, first side `[a₁]`, second side `[a₂]`, above
a leaf with the same name; the regions (the disk with the leg `a₁` at the gate, the face beyond the stem with the
vacuum `ω_M` on `a₂`) are `Φ κ ℓ (ℓ a₁) · ω_M(ℓ a₂)`, and before the step they were `Σ_a Φ κ ℓ a · ω_M(a)`; `Φ` reads the
colours `κ` through the trees of the outer pieces. Nothing else changes. -/
structure VacStep (Kt : OpenKit) (s : Bool) (vac : Letter → ℕ → ℂ) (fr fr' : Frame D) where
  pre : List (VRec D)
  post : List (VRec D)
  v₀ : D
  ds : List D
  T₀ : CTree
  k : ℕ
  M : Letter
  a₁ : ℕ
  a₂ : ℕ
  Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℂ
  verts : fr.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post
  verts' : fr'.verts = pre ++ ⟨v₀, ds, T₀.substAt k (.strip [M] [a₁] [a₂] (.leaf k))⟩ :: post
  blacks' : fr'.blacks = fr.blacks
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes' : fr'.dc.fringes = fr.dc.fringes
  corners' : fr'.corners = fr.corners
  legs' : fr'.legs = fr.legs ++ [a₁, a₂]
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  dim₁ : (fr'.ltr a₁).1 = M.1
  dim₂ : (fr'.ltr a₂).1 = M.1
  shore_v : fr.dc.shore v₀ = s
  leaf_k : k ∈ T₀.leaves
  leaves_nodup : T₀.leaves.Nodup
  root_k : fr.dc.cname v₀ ≠ k
  root_corner : fr.dc.cname v₀ ∈ fr.corners
  k_corner : k ∈ fr.corners
  a₁_ne_a₂ : a₁ ≠ a₂
  fresh_T : a₁ ∉ T₀.legs ∧ a₂ ∉ T₀.legs
  fresh_verts : ∀ v ∈ pre ++ post, a₁ ∉ v.tree.legs ∧ a₂ ∉ v.tree.legs
  fresh_fringes : ∀ e, a₁ ∉ intervalLegs (fr.dc.fringes e) ∧ a₂ ∉ intervalLegs (fr.dc.fringes e)
  region : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ n, n ≠ a₁ → n ≠ a₂ → ℓ' n = ℓ n) →
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' = Φ κ ℓ (ℓ' a₁) * vac M (ℓ' a₂)
  region_old : ∀ κ ℓ : ℕ → ℕ,
    fr.regionProd ℓ * fr.outerVal Kt κ ℓ = ∑ a : Fin (Kt.dim M.1), Φ κ ℓ a.val * vac M a.val

namespace VacStep

variable {s : Bool} {vac : Letter → ℕ → ℂ} {fr fr' : Frame D} (st : VacStep Kt s vac fr fr')

/-- **The value is kept when a vacuum leaves a disk across a stem of the other strand** (Section 14): the strip of
`[M]` on the stem reads the vacuum transparently (`IsNaturalState` of the passage of the strand of the stem). -/
theorem value_eq (htr : IsNaturalState Kt.dim Kt.q (Kt.pass s) [st.M] (fun l => vac st.M (l.headD 0)))
    (m₁ m₂ : ℕ) : fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  unfold Frame.value
  rw [st.corners', st.legs']
  refine sumVars_congr_on _ fr.corners _ _ _ fun κ hκ => ?_
  rw [sumVars_append, sumVars_congr_range (fr.ldim Kt) (fr'.ldim Kt) fr.legs
    (fun n hn => by simp only [Frame.ldim, st.ltr_old n hn])]
  refine sumVars_congr _ fr.legs _ _ _ fun ℓ => ?_
  have hkq : κ st.k < Kt.q := hκ.1 _ st.k_corner
  have hpq : κ (fr.dc.cname st.v₀) < Kt.q := hκ.1 _ st.root_corner
  set p := κ (fr.dc.cname st.v₀) with hp
  -- the parts that do not change
  set Rest := (st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
    (st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod * fr.hostProd Kt κ ℓ with hRest
  have old : fr.integrand Kt κ ℓ = Rest * (st.T₀.val (Kt.strand s) p κ ℓ *
      ∑ a : Fin (Kt.dim st.M.1), st.Φ κ ℓ a.val * vac st.M a.val) := by
    simp only [Frame.integrand, Frame.vertexProd, st.verts, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons]
    rw [mul_assoc _ (fr.regionProd ℓ), st.region_old κ ℓ]
    simp only [Deco.vertexVal, st.shore_v, hRest, hp]
    ring
  have new : ∀ ℓ' : ℕ → ℕ, (∀ n, n ≠ st.a₁ → n ≠ st.a₂ → ℓ' n = ℓ n) →
      fr'.integrand Kt κ ℓ' = Rest *
        ((∑ c : Fin Kt.q, st.T₀.val (Kt.strand s) p (Function.update κ st.k c.val) ℓ *
          wordBlock Kt.q (Kt.pass s) [st.M] c.val (κ st.k) [ℓ' st.a₁] [ℓ' st.a₂]) *
            (st.Φ κ ℓ (ℓ' st.a₁) * vac st.M (ℓ' st.a₂))) := by
    intro ℓ' h'
    have hvv : ∀ v ∈ st.pre ++ st.post, fr'.dc.vertexVal Kt v κ ℓ' = fr.dc.vertexVal Kt v κ ℓ := by
      intro v hv
      simp only [Deco.vertexVal, st.shore', st.cname']
      exact CTree.val_congr_legs _ _ _ fun n hn =>
        h' n (fun e => (st.fresh_verts v hv).1 (e ▸ hn)) (fun e => (st.fresh_verts v hv).2 (e ▸ hn))
    have hpre : (st.pre.map fun v => fr'.dc.vertexVal Kt v κ ℓ') = st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ :=
      List.map_congr_left fun v hv => hvv v (List.mem_append_left _ hv)
    have hpost : (st.post.map fun v => fr'.dc.vertexVal Kt v κ ℓ') =
        st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ :=
      List.map_congr_left fun v hv => hvv v (List.mem_append_right _ hv)
    have hhost : fr'.hostProd Kt κ ℓ' = fr.hostProd Kt κ ℓ := by
      simp only [Frame.hostProd, st.blacks']
      congr 1
      refine List.map_congr_left fun L _ => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e _ => ⟨?_, by rw [st.shore', st.right'],
        by rw [st.cname', st.right']⟩
      rw [st.fringes']
      exact fringeMat_congr_legs _ _ fun n hn =>
        h' n (fun e' => (st.fresh_fringes e).1 (e' ▸ hn)) (fun e' => (st.fresh_fringes e).2 (e' ▸ hn))
    have hT : (st.T₀.substAt st.k (.strip [st.M] [st.a₁] [st.a₂] (.leaf st.k))).val (Kt.strand s) p κ ℓ' =
        ∑ c : Fin Kt.q, st.T₀.val (Kt.strand s) p (Function.update κ st.k c.val) ℓ *
          wordBlock Kt.q (Kt.pass s) [st.M] c.val (κ st.k) [ℓ' st.a₁] [ℓ' st.a₂] := by
      rw [CTree.val_substAt' st.k _ st.T₀ st.leaf_k st.leaves_nodup p hpq]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [CTree.val_congr_legs st.T₀ p _ fun n hn =>
        h' n (fun e => st.fresh_T.1 (e ▸ hn)) (fun e => st.fresh_T.2 (e ▸ hn))]
      congr 1
      simp only [CTree.val, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
      rw [Finset.sum_eq_single (⟨κ st.k, hkq⟩ : Fin (Kt.strand s).q) (fun j _ hj => by
        have : ¬ j.val = κ st.k := fun e => hj (Fin.ext e)
        simp [this]) (by simp)]
      simp only [↓reduceIte, mul_one]
      rfl
    simp only [Frame.integrand, Frame.vertexProd, st.verts', List.map_append, List.map_cons, List.prod_append,
      List.prod_cons]
    rw [hpre, hpost, hhost, mul_assoc _ (fr'.regionProd ℓ'), st.region κ ℓ ℓ' h']
    simp only [Deco.vertexVal, st.shore', st.cname', st.shore_v]
    rw [← hp, hT]
    simp only [hRest, Deco.vertexVal]
    ring
  -- the sum over the indices of the two new legs
  have hr₁ : fr'.ldim Kt st.a₁ = Kt.dim st.M.1 := by simp only [Frame.ldim, st.dim₁]
  have hr₂ : fr'.ldim Kt st.a₂ = Kt.dim st.M.1 := by simp only [Frame.ldim, st.dim₂]
  have htr' : ∀ (x : ℕ), x < Kt.dim st.M.1 → ∀ c : Fin Kt.q, (∑ y : Fin (Kt.dim st.M.1),
      wordBlock Kt.q (Kt.pass s) [st.M] c.val (κ st.k) [x] [y.val] * vac st.M y.val) =
      if c.val = κ st.k then vac st.M x else 0 := by
    intro x hx c
    have h := htr (κ st.k) c.val hkq c.isLt [x] (List.Forall₂.cons hx List.Forall₂.nil)
    simp only [sumOver, List.headD_cons] at h
    exact h
  have inner : ∀ x : Fin (Kt.dim st.M.1),
      (∑ y : Fin (Kt.dim st.M.1), fr'.integrand Kt κ (Function.update (Function.update ℓ st.a₁ x.val) st.a₂ y.val)) =
        Rest * (st.T₀.val (Kt.strand s) p κ ℓ * (st.Φ κ ℓ x.val * vac st.M x.val)) := by
    intro x
    have hupd : ∀ y : ℕ, ∀ n, n ≠ st.a₁ → n ≠ st.a₂ →
        Function.update (Function.update ℓ st.a₁ x.val) st.a₂ y n = ℓ n := fun y n h₁ h₂ => by
      rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
    have ha₁ : ∀ y : ℕ, Function.update (Function.update ℓ st.a₁ x.val) st.a₂ y st.a₁ = x.val := fun y => by
      rw [Function.update_of_ne st.a₁_ne_a₂, Function.update_self]
    have ha₂ : ∀ y : ℕ, Function.update (Function.update ℓ st.a₁ x.val) st.a₂ y st.a₂ = y := fun y =>
      Function.update_self _ _ _
    rw [Finset.sum_congr rfl fun y _ => new _ (hupd y.val)]
    simp only [ha₁, ha₂]
    have e : ∀ y : Fin (Kt.dim st.M.1), Rest *
        ((∑ c : Fin Kt.q, st.T₀.val (Kt.strand s) p (Function.update κ st.k c.val) ℓ *
          wordBlock Kt.q (Kt.pass s) [st.M] c.val (κ st.k) [x.val] [y.val]) * (st.Φ κ ℓ x.val * vac st.M y.val)) =
        ∑ c : Fin Kt.q, (Rest * st.Φ κ ℓ x.val * st.T₀.val (Kt.strand s) p (Function.update κ st.k c.val) ℓ) *
          (wordBlock Kt.q (Kt.pass s) [st.M] c.val (κ st.k) [x.val] [y.val] * vac st.M y.val) := by
      intro y
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_comm]
    simp only [← Finset.mul_sum, htr' x.val x.isLt, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (⟨κ st.k, hkq⟩ : Fin Kt.q) (fun c _ hc => by
        have : ¬ c.val = κ st.k := fun e => hc (Fin.ext e)
        simp [this]) (by simp)]
    simp only [↓reduceIte, Function.update_eq_self]
    ring
  rw [old]
  simp only [sumVars]
  rw [show (∑ x : Fin (fr'.ldim Kt st.a₁), ∑ y : Fin (fr'.ldim Kt st.a₂),
      fr'.integrand Kt κ (Function.update (Function.update ℓ st.a₁ x.val) st.a₂ y.val)) =
      ∑ x : Fin (Kt.dim st.M.1), ∑ y : Fin (Kt.dim st.M.1),
        fr'.integrand Kt κ (Function.update (Function.update ℓ st.a₁ x.val) st.a₂ y.val) by
    rw [hr₁, hr₂]]
  rw [Finset.sum_congr rfl fun x _ => inner x, ← Finset.mul_sum, ← Finset.mul_sum]

end VacStep

end SymPlGH.Decision.Even.Open
