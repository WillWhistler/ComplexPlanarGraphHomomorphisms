module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRail
public import SymPlGH.Paper.Section14RecordPlusEntryIslandValues

/-!
# The values of the pieces of the island comparison on indices (Lemma 14.37, Section 14.10)

The entries of the unit and of the split of the enlarged COPY are given on index lists: the unit passes the
two rails and starts the strand on the leg, the split passes the left rail to the first leg and the right rail to the
second, joins the two legs by a coevaluation and duplicates the strand. Read on the indices of the words they are the
forms of the root and product steps (`unitValue_of_law`, `splitValue_of_law`). COPY of three legs against the
identification of the dual colour wire with the colour wire is the equality tensor of three legs
(`copyValue_of_law`), which is coassociative (`dupCoassoc_of_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} {N : ℕ} {aV a : Fin n}

/-- **The split of the enlarged COPY on indices** (the form of the product step). -/
theorem splitValue_of_law (hV : dim aV = N) (hA : dim a = N)
    (E : OExpr S [aV, aV, a] ([aV, aV, a] ++ [aV, aV, a])) {F : List ℕ → List ℕ → 𝕜} (hE : ExpValue dim mat E F)
    (cop : ℕ → ℕ → ℕ → 𝕜)
    (hlaw : ∀ z c x z₁ c₁ x₁ z₂ c₂ x₂ : ℕ, F [z₁, c₁, x₁, z₂, c₂, x₂] [z, c, x] =
      (if z₁ = z ∧ x₁ = z₂ ∧ x₂ = x then 1 else 0) * cop c c₁ c₂) :
    ∀ (m : WordIdx dim ([aV, aV, a] ++ [aV, aV, a])) (z : WordIdx dim [aV, aV, a]),
      Expr.value dim mat E m z =
        (if railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1 = railLegV aV a z ∧
            railE (hA.trans hV.symm) (railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1) =
              railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 ∧
            railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 = railLegA aV a z then 1 else 0) *
          (fun c c₁ c₂ : WordIdx dim [aV] => cop c.1.val c₁.1.val c₂.1.val) (railLegC aV a z)
            (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
            (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2) := by
  intro m z
  obtain ⟨z₁, c₁, x₁, z₂, c₂, x₂, ⟨⟩⟩ := m
  obtain ⟨zz, cc, xx, ⟨⟩⟩ := z
  rw [hE]
  show F [z₁.val, c₁.val, x₁.val, z₂.val, c₂.val, x₂.val] [zz.val, cc.val, xx.val] = _
  rw [hlaw]
  congr 1
  have e1 : appendEquiv dim [aV, aV, a] [aV, aV, a] (z₁, c₁, x₁, z₂, c₂, x₂, ()) =
      ((z₁, c₁, x₁, ()), (z₂, c₂, x₂, ())) := rfl
  have e2 : ∀ (p : Fin (dim aV)) (q : Fin (dim aV)) (r : Fin (dim a)),
      appendEquiv dim [aV] ([aV] ++ [a]) (p, q, r, ()) = ((p, ()), (q, r, ())) := fun _ _ _ => rfl
  have e3 : ∀ (q : Fin (dim aV)) (r : Fin (dim a)), appendEquiv dim [aV] [a] (q, r, ()) = ((q, ()), (r, ())) :=
    fun _ _ => rfl
  simp only [railLegV, railLegA, railE, e1, e2, e3, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq, and_true,
    Fin.ext_iff, finCongr_apply, Fin.val_cast, Equiv.coe_refl, id]

/-- **The unit of the enlarged COPY on indices** (the form of the root step). -/
theorem unitValue_of_law (E : OExpr S [aV, a] [aV, aV, a]) {F : List ℕ → List ℕ → 𝕜} (hE : ExpValue dim mat E F)
    (u : ℕ → 𝕜) (hlaw : ∀ z x z' c x' : ℕ, F [z', c, x'] [z, x] = (if z' = z ∧ x' = x then 1 else 0) * u c) :
    ∀ m z, Expr.value dim mat E m z =
      (if railLegV aV a m = (appendEquiv dim [aV] [a] z).1 ∧ railLegA aV a m = (appendEquiv dim [aV] [a] z).2
        then 1 else 0) * (fun c : WordIdx dim [aV] => u c.1.val) (railLegC aV a m) := by
  intro m z
  obtain ⟨z', c, x', ⟨⟩⟩ := m
  obtain ⟨zz, xx, ⟨⟩⟩ := z
  rw [hE]
  show F [z'.val, c.val, x'.val] [zz.val, xx.val] = _
  rw [hlaw]
  congr 1
  have e2 : appendEquiv dim [aV] ([aV] ++ [a]) (z', c, x', ()) = ((z', ()), (c, x', ())) := rfl
  have e3 : ∀ (q : Fin (dim aV)) (r : Fin (dim a)), appendEquiv dim [aV] [a] (q, r, ()) = ((q, ()), (r, ())) :=
    fun _ _ => rfl
  simp only [railLegV, railLegA, e2, e3, Prod.mk.injEq, and_true, Fin.ext_iff]

/-- **COPY of three legs against the identification is the equality tensor of three legs** (the copy premise of
the product step), when the identification is the identity pairing. -/
theorem copyValue_of_law (hV : dim aV = N) (hA : dim a = N) (cp : Expr S [aV] [a])
    (hcp : ∀ o i, Expr.value dim mat cp o i = if o.1.val = i.1.val then 1 else 0)
    (Edup : OExpr S [a] [a, a]) (hdup : ExpValue dim mat Edup fun o i => if o = i ++ i then 1 else 0)
    (cop : ℕ → ℕ → ℕ → 𝕜) (hcop : ∀ c c₁ c₂, cop c c₁ c₂ = if c₁ = c ∧ c₂ = c then 1 else 0) :
    ∀ (b : WordIdx dim ([a] ++ [a])) (c : WordIdx dim [aV]),
      ∑ m₁, ∑ m₂, Expr.value dim mat cp (appendEquiv dim [a] [a] b).1 m₁ *
          Expr.value dim mat cp (appendEquiv dim [a] [a] b).2 m₂ *
          (fun c c₁ c₂ : WordIdx dim [aV] => cop c.1.val c₁.1.val c₂.1.val) c m₁ m₂ =
        ∑ c', Expr.value dim mat Edup b c' * Expr.value dim mat cp c' c := by
  intro b c
  obtain ⟨b₁, b₂, ⟨⟩⟩ := b
  have e0 : appendEquiv dim [a] [a] (b₁, b₂, ()) = ((b₁, ()), (b₂, ())) := rfl
  simp only [hcp, hcop, e0]
  have hb : ∀ x : WordIdx dim [a], ∃ y : WordIdx dim [aV], y.1.val = x.1.val := fun x =>
    ⟨railE (hA.trans hV.symm) x, rfl⟩
  obtain ⟨y₁, hy₁⟩ := hb (b₁, ())
  obtain ⟨y₂, hy₂⟩ := hb (b₂, ())
  rw [Fintype.sum_eq_single y₁ (fun m hm => by
    have : ¬ (b₁.val = m.1.val) := fun h => hm (Prod.ext (Fin.ext (by simp only at hy₁; omega)) rfl)
    simp [this])]
  rw [Fintype.sum_eq_single y₂ (fun m hm => by
    have : ¬ (b₂.val = m.1.val) := fun h => hm (Prod.ext (Fin.ext (by simp only at hy₂; omega)) rfl)
    simp [this])]
  have hc : ∃ x : WordIdx dim [a], x.1.val = c.1.val :=
    ⟨railE (hV.trans hA.symm) c, rfl⟩
  obtain ⟨x, hx⟩ := hc
  rw [Fintype.sum_eq_single x (fun m hm => by
    have : ¬ (m.1.val = c.1.val) := fun h => hm (Prod.ext (Fin.ext (by omega)) rfl)
    simp [this])]
  rw [hdup]
  simp only [hy₁, hy₂, hx]
  show _ = (if [b₁.val, b₂.val] = [x.1.val] ++ [x.1.val] then 1 else 0) * _
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, hx]
  by_cases h₁ : b₁.val = c.1.val <;> by_cases h₂ : b₂.val = c.1.val <;> simp [h₁, h₂]


/-- **The equality tensor of three legs is coassociative.** -/
theorem dupCoassoc_of_value (Edup : OExpr S [a] [a, a])
    (hdup : ExpValue dim mat Edup fun o i => if o = i ++ i then 1 else 0) :
    ∀ (x₁ x₂ x₃ : WordIdx dim [a]) (c : WordIdx dim [a]),
      ∑ c₁, Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (x₁, x₂)) c₁ *
          Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (c₁, x₃)) c =
        ∑ c₂, Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (x₂, x₃)) c₂ *
          Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (x₁, c₂)) c := by
  intro x₁ x₂ x₃ c
  obtain ⟨y₁, ⟨⟩⟩ := x₁
  obtain ⟨y₂, ⟨⟩⟩ := x₂
  obtain ⟨y₃, ⟨⟩⟩ := x₃
  obtain ⟨z, ⟨⟩⟩ := c
  have e : ∀ (p q : Fin (dim a)), (appendEquiv dim [a] [a]).symm ((p, ()), (q, ())) = (p, q, ()) := fun _ _ => rfl
  have hd : ∀ o i, Expr.value dim mat Edup o i =
      if idxList dim [a, a] o = idxList dim [a] i ++ idxList dim [a] i then 1 else 0 := hdup
  have i2 : ∀ p q : Fin (dim a), idxList dim [a, a] ((p, q, ()) : WordIdx dim [a, a]) = [p.val, q.val] :=
    fun _ _ => rfl
  have i1 : ∀ p : Fin (dim a), idxList dim [a] ((p, ()) : WordIdx dim [a]) = [p.val] := fun _ => rfl
  simp only [e, hd, i2, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [PUnit.default_eq_unit, i1, List.cons_append, List.nil_append, List.cons.injEq, and_true, mul_ite,
    mul_one, mul_zero, ← Fin.ext_iff]
  by_cases h₁ : y₁ = y₂ <;> by_cases h₂ : y₂ = y₃ <;> by_cases h₃ : y₃ = z <;> subst_vars <;>
    simp_all [ite_and, Finset.sum_ite_eq, eq_comm]

section Bond

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H] {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}

/-- **The coevaluation of the colour wire is plain** (the bond premise of the product step): the passages of `A` and of
`Aᵛ` at the same lift, joined by the identity pairing, are the identity. -/
theorem bond_of_plain (hσa : σ a = 1) (hσv : σ aV = 1) (hd : dim a = dim aV)
    (dc : Matrix (WordIdx dim [a, aV]) (WordIdx dim []) 𝕜)
    (hdv : ∀ (x : Fin (dim a)) (y : Fin (dim aV)), dc (x, y, ()) () = if x.val = y.val then 1 else 0)
    (hplain : ∀ ρ : H, Plain (wordPassageAt σ P [] (leftLift σ [] ρ)) (wordPassageAt σ P [a, aV]
      (leftLift σ [a, aV] ρ)) dc) :
    ∀ (l : H) (t s₂ : Λ) (k : WordIdx dim [a]) (k' : WordIdx dim [aV]),
      ∑ m, ∑ s, (wordPassageAt σ P [a] l).cinv (t, k) (m, s) *
          (wordPassageAt σ P [aV] l).cinv (s, k') (railE hd m, s₂) =
        if t = s₂ ∧ railE hd k = k' then 1 else 0 := by
  intro l t s₂ k k'
  have hl : leftLift σ [a, aV] l = l := by simp [leftLift, wordPerm, hσa, hσv]
  have hP := (hplain l).cinv
  rw [hl] at hP
  have h := congrFun (congrFun hP (t, (k.1, k'.1, ()))) ((), s₂)
  obtain ⟨k, ⟨⟩⟩ := k
  obtain ⟨k', ⟨⟩⟩ := k'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    wordPassageAt, RefPassage.cable_cinv_apply, RefPassage.trivial, Matrix.of_apply, hdv,
    hσa, one_mul] at h ⊢
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at h ⊢
  have er : ∀ x : Fin (dim a), railE hd (x, ()) = (finCongr hd x, ()) := fun _ => rfl
  simp only [er, RefPassage.cable_cinv_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, and_true] at h ⊢
  have key : ∀ x : Fin (dim a), (∑ x₁ : Fin (dim aV), if (x : ℕ) = x₁ then
      ∑ x₂, (P l a).cinv (t, k) (x, x₂) * (P l aV).cinv (x₂, k') (x₁, s₂) else 0) =
      ∑ x₂, (P l a).cinv (t, k) (x, x₂) * (P l aV).cinv (x₂, k') (finCongr hd x, s₂) := fun x => by
    rw [Fintype.sum_eq_single (finCongr hd x) (fun y hy =>
      ite_eq_right_iff.mpr fun h' => absurd (Fin.ext h'.symm) hy)]
    simp
  rw [show (∑ x : Fin (dim a), ∑ x₂, (P l a).cinv (t, k) (x, x₂) * (P l aV).cinv (x₂, k') (finCongr hd x, s₂)) =
      ∑ x : Fin (dim a), ∑ x₁ : Fin (dim aV), if (x : ℕ) = x₁ then
        ∑ x₂, (P l a).cinv (t, k) (x, x₂) * (P l aV).cinv (x₂, k') (x₁, s₂) else 0 from
    Finset.sum_congr rfl fun x _ => (key x).symm]
  refine h.trans ?_
  have hk : ((k : ℕ) = k') ↔ finCongr hd k = k' := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases h₁ : t = s₂ <;> by_cases h₂ : finCongr hd k = k' <;> simp [h₁, h₂, hk]

end Bond

end SymPlGH.Paper.Section14Record
